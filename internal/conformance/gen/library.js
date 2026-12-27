// Reads and checks many files with the library of Quint in one process: node library.js DIST parse|typecheck FILE...
// It prints one line of JSON for each file: whether Quint accepts it, and the modules for parse.
const fs = require('fs')
const [dist, what, ...files] = process.argv.slice(2)
const commands = require(dist + '/src/cliCommands.js')
const { parsePhase1fromText } = require(dist + '/src/parsing/quintParserFrontend.js')
const { newIdGenerator } = require(dist + '/src/idGenerator.js')

async function look(file) {
  if (what === 'parse') {
    const r = parsePhase1fromText(newIdGenerator(), fs.readFileSync(file, 'utf8'), file)
    return r.errors.length > 0 ? { ok: false } : { ok: true, modules: r.modules }
  }
  let r = await commands.load({ input: file })
  for (const step of [commands.parse, commands.typecheck]) {
    if (r.isRight()) r = await step(r.value)
  }
  return { ok: r.isRight() }
}

const number = (_, v) => (typeof v !== 'bigint' ? v : v <= Number.MAX_SAFE_INTEGER ? Number(v) : JSON.rawJSON(v.toString()))

;(async () => {
  for (const file of files) {
    let out
    try {
      out = await look(file)
    } catch {
      // Quint stops with an internal error after some mistakes in the syntax.
      out = { ok: false }
    }
    process.stdout.write(JSON.stringify(out, number) + '\n')
  }
})()
