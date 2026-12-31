// Local HTTP integration tests for the optional prover. Uses only Node built-ins.
import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

const root = fileURLToPath(new URL('../', import.meta.url));
const cli = join(root, 'build/c2prop');
const tmp = mkdtempSync(join(tmpdir(), 'c2prop-prove-'));
const read = (name) => readFileSync(name, 'utf8');
const benchmark = (name) => join(root, 'benchmarks', name);
const add = benchmark('add_u32/add_ok.c');
const spec = benchmark('add_u32/Spec.lean');
const proof = read(benchmark('add_u32/Proof_ok.lean'));
const key = 'local-test-only';
const model = 'mock-"lean"';
const calls = [];
let respond;
const server = createServer(async (req, res) => {
  let data = '';
  req.setEncoding('utf8');
  for await (const chunk of req) data += chunk;
  calls.push({ url: req.url, method: req.method, auth: req.headers.authorization, data });
  respond(res);
});
await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
const base = 'http://127.0.0.1:' + server.address().port + '/v1/';
const chat = content => res => res.end(JSON.stringify({ choices: [{ message: { content } }] }));
const edit = (first, last, text) => `<<<REPLACE ${first} ${last}>>>\n${text}\n<<<END>>>`;

let count = 0;
async function run(name, reply, expected, options = {}) {
  const out = join(tmp, options.out || name);
  const args = [options.cmd || 'prove', options.src || add, '--spec', options.spec || spec, '--out', out,
                ...(options.args || [])];
  const env = { ...process.env, C2PROP_API_KEY: key, C2PROP_BASE_URL: base, C2PROP_MODEL: model,
    C2PROP_API_FORMAT: 'chat', C2PROP_TIMEOUT_SECONDS: '5', NO_PROXY: '127.0.0.1',
    C2PROP_MAX_REPAIRS: undefined, ...options.env };
  const replies = reply ? [reply].flat() : [];
  const start = calls.length;
  respond = res => {
    const next = replies[calls.length - start - 1];
    if (next) next(res, out);
    else res.writeHead(500).end();
  };
  const timeout = 330000 * Math.max(1, replies.length);
  const result = await promisify(execFile)(cli, args, { cwd: root, env, timeout })
    .catch(err => err);
  const output = result.stdout + result.stderr;
  const code = { VERIFIED: 0, REFUTED: 0, UNKNOWN: 1, USAGE: 2, UNSUPPORTED: 3 }[expected];
  assert.equal(result.code ?? 0, code, name + '\n' + output);
  assert.ok(!output.includes(key));
  const statuses = result.stdout.match(/^STATUS: .*$/gm) || [];
  assert.deepEqual(statuses, code === 2 ? [] : ['STATUS: ' + expected], name);
  assert.equal(calls.length - start, replies.length, name);
  const repairs = result.stdout.match(/^REPAIR: .*$/gm) || [];
  assert.equal(repairs.length, Math.max(0, replies.length - 1), name);
  for (const [i, call] of calls.slice(start).entries()) {
    const responses = env.C2PROP_API_FORMAT === 'responses';
    assert.equal(call.method, 'POST');
    assert.equal(call.url, responses ? '/v1/responses' : '/v1/chat/completions');
    assert.equal(call.auth, 'Bearer ' + key);
    assert.ok(!call.data.includes(key));
    const payload = JSON.parse(call.data);
    assert.equal(payload.model, model);
    assert.equal(payload.stream, responses);
    if (responses) assert.equal(payload.store, false);
    const instructions = responses ? payload.instructions : payload.messages[0].content;
    const input = responses ? payload.input[0].content : payload.messages[1].content;
    assert.match(instructions, /theorem verified/);
    assert.match(instructions, /theorem refuted/);
    for (const file of ['Generated.lean', 'Spec.lean']) {
      assert.ok(input.includes(read(join(out, file))));
    }
    assert.ok(input.includes('inductive ExecStmt') && input.includes('theorem u32Add_toNat'));
    if (options.src?.endsWith('.cpp')) assert.ok(input.includes('ExecProgCall'));
    assert.ok(!input.includes('PRIVATE_SOURCE_COMMENT'));
    if (i === 0) {
      assert.doesNotMatch(input, /Current Proof\.lean|Independent checker diagnostics/);
    } else {
      const previous = join(out, 'attempts', String(i - 1));
      const before = read(join(previous, 'Proof.lean'));
      const log = read(join(previous, 'diagnostics.txt'));
      assert.ok(!before.includes(key) && !log.includes(key));
      assert.match(log, /STATUS: UNKNOWN/);
      const numbered = before.trimEnd().split('\n').map((s, n) => `${n + 1}|${s}`).join('\n');
      assert.ok(input.includes(numbered), name);
      assert.ok(input.endsWith(log), name);
      assert.match(instructions, /<<<REPLACE FIRST LAST>>>/);
      if (options.history) assert.equal(before.trim(), options.history[i - 1].trim());
      if (options.feedback) assert.match(log, options.feedback[i - 1]);
    }
  }
  if (replies.length) {
    assert.ok(!existsSync(join(out, 'attempts', String(replies.length - 1))));
    const log = read(join(out, 'diagnostics.txt'));
    assert.ok(!log.includes(key));
    if (options.error) assert.match(log, options.error);
    const candidate = join(out, 'Proof.lean');
    if (options.candidate) assert.equal(read(candidate).trim(), options.candidate.trim());
    else assert.ok(!existsSync(candidate));
  }
  console.log('[PASS]', name);
  count++;
}

try {
  const custom = join(tmp, 'source with space.c');
  writeFileSync(custom, '// PRIVATE_SOURCE_COMMENT\n' + read(add));
  await run('chat proof', chat('```lean\n' + proof + '```'), 'VERIFIED',
            { src: custom, candidate: proof, env: { C2PROP_API_FORMAT: undefined } });
  await run('preserve existing proof', null, 'USAGE', { out: 'chat proof' });
  assert.equal(read(join(tmp, 'chat proof/Proof.lean')).trim(), proof.trim());

  const refute = read(benchmark('add_u32/Proof_refute.lean'));
  await run('counterexample', res => res.end(JSON.stringify({ choices: [
    { message: { content: refute } }] }).replace('¬', '\\u00ac')), 'REFUTED',
            { src: benchmark('add_u32/add_buggy.c'), candidate: refute });

  const cpp = read(benchmark('cpp_mutual_rec/Proof_ok.lean'));
  const missing = 'import Generated\n-- missing declaration';
  const response = text => res => res.end(JSON.stringify({ status: 'completed', output: [
    { type: 'reasoning' }, { type: 'message', role: 'assistant',
      content: [{ type: 'output_text', text }] }] }));
  await run('responses C++ entry repair', [response(missing), response(cpp)], 'VERIFIED',
    { src: benchmark('cpp_mutual_rec/mutual.cpp'), spec: benchmark('cpp_mutual_rec/Spec.lean'),
      args: ['--entry', 'is_even'], env: { C2PROP_API_FORMAT: 'responses' }, candidate: cpp });

  const event = data => 'event: ' + data.type + '\r\ndata: ' + JSON.stringify(data) + '\r\n\r\n';
  const delta = event({ type: 'response.output_text.delta', delta: proof });
  const responses = { C2PROP_API_FORMAT: 'responses' };
  await run('stream', res => {
    res.writeHead(200, { 'Content-Type': 'text/event-stream' });
    res.write(delta.slice(0, 27));
    res.write(delta.slice(27));
    res.end(event({ type: 'response.completed', response: { status: 'completed', output: [
      { type: 'message', role: 'assistant', content: [{ type: 'output_text', text: proof }] }
    ] } }));
  }, 'VERIFIED', { env: responses, candidate: proof });
  await run('incomplete stream', res => res.end(delta), 'UNKNOWN',
            { env: responses, error: /complete/ });

  const invalid = 'import Generated\ntheorem verified : True := by trivial\n';
  const forbidden = 'import Generated\ntheorem verified : C2Prop.Generated.obligation := by sorry';
  const both = 'import Generated\ntheorem verified : True := trivial\ntheorem refuted : True := trivial';
  await run('wrong claim with zero repairs', chat(invalid), 'UNKNOWN',
            { candidate: invalid, error: /Lean kernel/, args: ['--max-repairs', '0'] });
  await run('forbidden proof', chat(forbidden), 'UNKNOWN',
            { candidate: forbidden, error: /disallowed keyword/, env: { C2PROP_MAX_REPAIRS: '0' } });

  // Replay the same edit protocol used for long streamed proofs. The replacement
  // at line 1 inserts a line, so both ranges must address the original file.
  const lines = proof.trimEnd().split('\n');
  const broken = [lines[0], ...lines.slice(2, -1), '  · exact missing_lemma'];
  const patch = [edit(broken.length, broken.length, lines.at(-1)),
                 edit(1, 1, lines.slice(0, 2).join('\n'))].join('\n');
  const stream = text => res => res.end(event({ type: 'response.output_text.delta', delta: text }) +
    event({ type: 'response.completed', response: { status: 'completed' } }));
  await run('streamed repair stops after success', [
    res => {
      res.write((': heartbeat\n\n').repeat(180000));
      stream(broken.join('\n'))(res);
    },
    stream(patch.replaceAll('\n', '\r\n'))
  ], 'VERIFIED', { src: custom, candidate: proof, env: responses, history: [broken.join('\n')],
                   feedback: [/error: Proof\.lean:.*missing_lemma/] });
  await run('reject oversized streamed text', stream('x'.repeat(2 * 1024 * 1024 + 1)), 'UNKNOWN',
            { env: responses, error: /exceeds 2 MiB/ });
  await run('wrong claim repaired from checker error', [chat(invalid), chat(proof)], 'VERIFIED',
            { candidate: proof, history: [invalid], feedback: [/error: Checker\.lean:/] });

  await run('default two repairs exhausted', [chat(forbidden), chat(missing), chat(both)], 'UNKNOWN',
            { candidate: both, history: [forbidden, missing], error: /declares both/,
              feedback: [/disallowed keyword/, /must declare/] });
  await run('counterexample stops repairs', [chat(missing), chat(refute)], 'REFUTED',
            { src: benchmark('add_u32/add_buggy.c'), candidate: refute, history: [missing] });
  await run('full file on final repair', [chat(missing), chat(forbidden), chat('```lean4\n' + proof + '```')],
            'VERIFIED', { candidate: proof, history: [missing, forbidden] });
  const amended = 'import Generated\n-- new comment\n-- new last line';
  await run('second patch uses updated line numbers', [
    chat(missing), chat(edit(2, 2, '-- new comment\n-- new last line')),
    chat(edit(3, 3, forbidden.split('\n')[1]))
  ], 'UNKNOWN', { candidate: amended.replace('-- new last line', forbidden.split('\n')[1]),
                  history: [missing, amended], error: /disallowed keyword/ });
  await run('command line overrides environment', [chat(missing), chat(forbidden)], 'UNKNOWN',
            { args: ['--max-repairs', '1'], env: { C2PROP_MAX_REPAIRS: '4' }, candidate: forbidden });
  await run('environment raises budget', [chat(missing), chat(both), chat(missing), chat(forbidden)],
            'UNKNOWN', { env: { C2PROP_MAX_REPAIRS: '3' }, candidate: forbidden });
  await run('zero overrides environment', chat(missing), 'UNKNOWN',
            { args: ['--max-repairs', '0'], env: { C2PROP_MAX_REPAIRS: '3' }, candidate: missing });

  for (const [name, bad, error] of [
    ['overlap', edit(1, 2, 'x') + '\n' + edit(2, 2, 'y'), /Overlapping/],
    ['reversed', edit(2, 1, 'x'), /reversed/],
    ['out of bounds', edit(1, 1, 'x') + '\n' + edit(3, 3, 'y'), /outside/],
    ['line zero', edit(0, 1, 'x'), /line number/],
    ['overflow', edit('9999999999999999999999', 1, 'x'), /line number/],
    ['unfinished', '<<<REPLACE 1 1>>>\nimport Spec', /Incomplete/],
    ['nested', edit(1, 1, edit(2, 2, 'y')), /Nested/],
    ['extra text', edit(1, 1, 'x') + '\ntrailing text', /Expected/],
    ['empty proof', edit(1, 2, ''), /Empty proof/]
  ]) {
    await run('reject ' + name, [chat(missing), chat(bad)], 'UNKNOWN',
              { candidate: missing, history: [missing], error });
  }
  await run('repair HTTP error', [chat(missing), res => res.writeHead(503).end(key)], 'UNKNOWN',
            { candidate: missing, history: [missing], error: /503/ });
  await run('incomplete repair stream', [stream(missing), res => res.end(delta)], 'UNKNOWN',
            { env: responses, candidate: missing, error: /complete/ });
  await run('credential in repair', [chat(missing), chat(edit(1, 1, key))], 'UNKNOWN',
            { candidate: missing, error: /credential/ });
  await run('integrity failure stops repairs', (res, out) => {
    writeFileSync(join(out, 'source.c'), '// changed');
    chat(missing)(res);
  }, 'UNKNOWN', { candidate: missing, error: /Integrity violation/ });

  for (const value of ['-1', '1.5', '1x', '999999999999999999999', '']) {
    await run('bad repair budget ' + value, null, 'USAGE', { args: ['--max-repairs', value] });
  }
  await run('missing repair budget', null, 'USAGE', { args: ['--max-repairs'] });
  await run('duplicate repair budget', null, 'USAGE',
            { args: ['--max-repairs', '1', '--max-repairs', '2'] });
  await run('invalid environment budget', null, 'USAGE', { env: { C2PROP_MAX_REPAIRS: 'x' } });
  await run('prepare rejects repair option', null, 'USAGE', { cmd: 'prepare', args: ['--max-repairs', '1'] });
  await run('HTTP error', res => { res.writeHead(401); res.end(key); }, 'UNKNOWN', { error: /401/ });
  await run('redirect', res => { res.writeHead(307, { Location: base + 'other' }); res.end(); },
            'UNKNOWN', { error: /307/ });
  await run('invalid JSON', res => res.end('oops'), 'UNKNOWN', { error: /Invalid API response/ });
  await run('empty content', chat(' '), 'UNKNOWN', { error: /invalid proof/ });
  await run('truncated', res => res.end(JSON.stringify({ choices: [
    { finish_reason: 'length', message: { content: proof } }] })), 'UNKNOWN', { error: /complete/ });
  await run('key echo', chat(key), 'UNKNOWN', { error: /credential/ });
  await run('timeout', () => {}, 'UNKNOWN',
            { env: { C2PROP_TIMEOUT_SECONDS: '1' }, error: /time/i });
  await run('missing key', null, 'USAGE', { env: { C2PROP_API_KEY: '' } });
  await run('insecure URL', null, 'USAGE', { env: { C2PROP_BASE_URL: 'http://example.org/v1' } });
  await run('unsupported', null, 'UNSUPPORTED', { src: benchmark('unsupported_ptr.c') });
  console.log(count + ' prover checks passed');
} finally {
  server.close();
  rmSync(tmp, { recursive: true, force: true });
}
