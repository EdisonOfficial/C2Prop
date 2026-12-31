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

let count = 0;
async function run(name, reply, expected, options = {}) {
  const out = join(tmp, options.out || name);
  const args = ['prove', options.src || add, '--spec', options.spec || spec, '--out', out,
                ...(options.args || [])];
  const env = { ...process.env, C2PROP_API_KEY: key, C2PROP_BASE_URL: base, C2PROP_MODEL: model,
    C2PROP_API_FORMAT: 'chat', C2PROP_TIMEOUT_SECONDS: '5', NO_PROXY: '127.0.0.1',
    ...options.env };
  respond = reply;
  const start = calls.length;
  const result = await promisify(execFile)(cli, args, { cwd: root, env, timeout: 330000 })
    .catch(err => err);
  const output = result.stdout + result.stderr;
  const code = { VERIFIED: 0, REFUTED: 0, UNKNOWN: 1, USAGE: 2, UNSUPPORTED: 3 }[expected];
  assert.equal(result.code ?? 0, code, name + '\n' + output);
  assert.ok(!output.includes(key));
  const statuses = result.stdout.match(/^STATUS: .*$/gm) || [];
  assert.deepEqual(statuses, code === 2 ? [] : ['STATUS: ' + expected], name);
  assert.equal(calls.length - start, reply ? 1 : 0, name);
  if (reply) {
    const call = calls[start];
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
  await run('responses C++ entry', res => res.end(JSON.stringify({ status: 'completed', output: [
    { type: 'reasoning' }, { type: 'message', role: 'assistant',
      content: [{ type: 'output_text', text: cpp }] }] })), 'VERIFIED',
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
  await run('wrong claim', chat(invalid), 'UNKNOWN', { candidate: invalid, error: /Lean kernel/ });
  const forbidden = 'import Generated\ntheorem verified : C2Prop.Generated.obligation := by sorry';
  await run('forbidden proof', chat(forbidden), 'UNKNOWN',
            { candidate: forbidden, error: /disallowed keyword/ });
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
