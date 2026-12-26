/// Cases for the parser. Nothing here has to make sense: only the tree counts.
module syntax {
  const N: int
  var x: int
  var m: int -> Set[str]
  assume big = N > 1_000
  assume _ = true

  type Abstract
  type Alias = Set[int]
  type Other = Alias
  type Sum = A(int) | B | C({ a: int, b: (int, str) })
  type Unit = | D
  type Units = E | F(()) | G((int, str)) | H((int)) | I(Set[()])
  type OneUnit = J(())
  type OneBare = | K
  type Pair[a, b] = (a, List[b])
  type Tree[t] = Leaf(t) | Node(Set[t])
  type Row = { a: int -> str -> bool, b: (int, str) => bool, }
  type Open[r] = { a: int | r }
  type Ops = int => str -> bool

  // x' = a is above and, and the comparisons are above x' = a.
  action assign = x' = 1 and m' = m
  action compare = x' = N == 1
  val levels = 1 + 2 * 3 ^ 2 ^ -1 - -4 % 5 > 6 and true or false iff true implies false
  val minus = -x.f(1)[2]._1
  val pairs = 1 -> 2 -> 3
  val numbers = (0x1F, 1_000, 0, 9223372036854775808)
  val texts = "a // b" /* a comment */

  /// Without a semicolon, the next expression can look like the rest of the definition.
  val next_list = { val a = N [1, 2] }
  val next_call = { val a = N (N, 1).f }
  val next_unit = { val a = N (N, 1).f() }
  val next_minus = { val a = N -a }
  val next_and = { val a = N and { a, a } }
  val next_or = { def f(a) = a or { f(1), f(2) } }
  val not_next = { val a = m[1] and(a, a) }
  val two = { val a = N val b = a (b, a) }

  def old(a, _) = a
  def typed(a: int, f: (int, str) => bool,): bool = f(a, "")
  def header(a: int): bool
  pure val (one, _, three) = (1, 2, 3)
  val { a, b } = { a: 1, b: 2 }
  val lets = { val (p, q) = one; val { r } = q { p + r } }
  val lambdas = (y => y, (y) => y, (y, z) => y, ((y, z)) => y, _ => 1)
  val records = ({ a: 1 }, { ...a, b: 2, c: 3 }, { a: 1, ...b }, { x })
  val matches = match one { A(y) => y | B => 1 | C(_) => 2 | _ => 3 }
  val if_else = if (true) 1 else 2 + 3
  val words = (and(true, false), true.and(false), iff(true, true), and { true, }, Set(from, as), [,], Set(1,))
  val debugged = q::debug( 1 + 1 )
  val tuple = one._1 + one._10 + one.fst
  val invariant = 1
  val uses = invariant + from
  temporal t = always(x > 0) leadsTo eventually(x == 0)
  invariant inv = true
  observation seen = x == 1
  run test = init.then(5.reps(i => step)).expect(true)
}

module imports {
  import syntax(N = 3, M = 4).*
  import syntax(N = 3) as s
  import syntax as t from "./file"
  import a::b.*
  import a.b from "../c"
  import a
  export a
  export a.*
  export a as c
}

/// Every way to go on after a definition without a semicolon.
module separators {
  const N: int
  var observation: str
  var invariant: int
  val s_0 = { val a = N (N) + { N } }
  val s_1 = { val a = N (N) + (N) }
  val s_2 = { val a = N (N) + [N] }
  val s_3 = { val a = N (N) + -N }
  val s_4 = { val a = N (N) + N }
  val s_5 = { val a = N (N) - { N } }
  val s_6 = { val a = N (N) - (N) }
  val s_7 = { val a = N (N) - [N] }
  val s_8 = { val a = N (N) - -N }
  val s_9 = { val a = N (N) - N }
  val s_10 = { val a = N (N) * { N } }
  val s_11 = { val a = N (N) * (N) }
  val s_12 = { val a = N (N) * [N] }
  val s_13 = { val a = N (N) * -N }
  val s_14 = { val a = N (N) * N }
  val s_15 = { val a = N (N) ^ { N } }
  val s_16 = { val a = N (N) ^ (N) }
  val s_17 = { val a = N (N) ^ [N] }
  val s_18 = { val a = N (N) ^ -N }
  val s_19 = { val a = N (N) ^ N }
  val s_20 = { val a = N (N) == { N } }
  val s_21 = { val a = N (N) == (N) }
  val s_22 = { val a = N (N) == [N] }
  val s_23 = { val a = N (N) == -N }
  val s_24 = { val a = N (N) == N }
  val s_25 = { val a = N (N) < { N } }
  val s_26 = { val a = N (N) < (N) }
  val s_27 = { val a = N (N) < [N] }
  val s_28 = { val a = N (N) < -N }
  val s_29 = { val a = N (N) < N }
  val s_30 = { val a = N (N) and { N } }
  val s_31 = { val a = N (N) and (N) }
  val s_34 = { val a = N (N) and N }
  val s_35 = { val a = N (N) or { N } }
  val s_36 = { val a = N (N) or (N) }
  val s_39 = { val a = N (N) or N }
  val s_40 = { val a = N (N) iff { N } }
  val s_41 = { val a = N (N) iff (N) }
  val s_44 = { val a = N (N) iff N }
  val s_45 = { val a = N (N) implies { N } }
  val s_46 = { val a = N (N) implies (N) }
  val s_49 = { val a = N (N) implies N }
  val s_50 = { val a = N (N) leadsTo { N } }
  val s_51 = { val a = N (N) leadsTo (N) }
  val s_54 = { val a = N (N) leadsTo N }
  val s_55 = { val a = N (N) -> { N } }
  val s_56 = { val a = N (N) -> (N) }
  val s_57 = { val a = N (N) -> [N] }
  val s_58 = { val a = N (N) -> -N }
  val s_59 = { val a = N (N) -> N }
  val s_60 = { val a = N [N] + { N } }
  val s_61 = { val a = N [N] + (N) }
  val s_62 = { val a = N [N] + [N] }
  val s_63 = { val a = N [N] + -N }
  val s_64 = { val a = N [N] + N }
  val s_65 = { val a = N [N] - { N } }
  val s_66 = { val a = N [N] - (N) }
  val s_67 = { val a = N [N] - [N] }
  val s_68 = { val a = N [N] - -N }
  val s_69 = { val a = N [N] - N }
  val s_70 = { val a = N [N] * { N } }
  val s_71 = { val a = N [N] * (N) }
  val s_72 = { val a = N [N] * [N] }
  val s_73 = { val a = N [N] * -N }
  val s_74 = { val a = N [N] * N }
  val s_75 = { val a = N [N] ^ { N } }
  val s_76 = { val a = N [N] ^ (N) }
  val s_77 = { val a = N [N] ^ [N] }
  val s_78 = { val a = N [N] ^ -N }
  val s_79 = { val a = N [N] ^ N }
  val s_80 = { val a = N [N] == { N } }
  val s_81 = { val a = N [N] == (N) }
  val s_82 = { val a = N [N] == [N] }
  val s_83 = { val a = N [N] == -N }
  val s_84 = { val a = N [N] == N }
  val s_85 = { val a = N [N] < { N } }
  val s_86 = { val a = N [N] < (N) }
  val s_87 = { val a = N [N] < [N] }
  val s_88 = { val a = N [N] < -N }
  val s_89 = { val a = N [N] < N }
  val s_90 = { val a = N [N] and { N } }
  val s_91 = { val a = N [N] and (N) }
  val s_94 = { val a = N [N] and N }
  val s_95 = { val a = N [N] or { N } }
  val s_96 = { val a = N [N] or (N) }
  val s_99 = { val a = N [N] or N }
  val s_100 = { val a = N [N] iff { N } }
  val s_101 = { val a = N [N] iff (N) }
  val s_104 = { val a = N [N] iff N }
  val s_105 = { val a = N [N] implies { N } }
  val s_106 = { val a = N [N] implies (N) }
  val s_109 = { val a = N [N] implies N }
  val s_110 = { val a = N [N] leadsTo { N } }
  val s_111 = { val a = N [N] leadsTo (N) }
  val s_114 = { val a = N [N] leadsTo N }
  val s_115 = { val a = N [N] -> { N } }
  val s_116 = { val a = N [N] -> (N) }
  val s_117 = { val a = N [N] -> [N] }
  val s_118 = { val a = N [N] -> -N }
  val s_119 = { val a = N [N] -> N }
  val s_120 = { val a = N -N + { N } }
  val s_121 = { val a = N -N + (N) }
  val s_122 = { val a = N -N + [N] }
  val s_123 = { val a = N -N + -N }
  val s_124 = { val a = N -N + N }
  val s_125 = { val a = N -N - { N } }
  val s_126 = { val a = N -N - (N) }
  val s_127 = { val a = N -N - [N] }
  val s_128 = { val a = N -N - -N }
  val s_129 = { val a = N -N - N }
  val s_130 = { val a = N -N * { N } }
  val s_131 = { val a = N -N * (N) }
  val s_132 = { val a = N -N * [N] }
  val s_133 = { val a = N -N * -N }
  val s_134 = { val a = N -N * N }
  val s_135 = { val a = N -N ^ { N } }
  val s_136 = { val a = N -N ^ (N) }
  val s_137 = { val a = N -N ^ [N] }
  val s_138 = { val a = N -N ^ -N }
  val s_139 = { val a = N -N ^ N }
  val s_140 = { val a = N -N == { N } }
  val s_141 = { val a = N -N == (N) }
  val s_142 = { val a = N -N == [N] }
  val s_143 = { val a = N -N == -N }
  val s_144 = { val a = N -N == N }
  val s_145 = { val a = N -N < { N } }
  val s_146 = { val a = N -N < (N) }
  val s_147 = { val a = N -N < [N] }
  val s_148 = { val a = N -N < -N }
  val s_149 = { val a = N -N < N }
  val s_150 = { val a = N -N and { N } }
  val s_151 = { val a = N -N and (N) }
  val s_154 = { val a = N -N and N }
  val s_155 = { val a = N -N or { N } }
  val s_156 = { val a = N -N or (N) }
  val s_159 = { val a = N -N or N }
  val s_160 = { val a = N -N iff { N } }
  val s_161 = { val a = N -N iff (N) }
  val s_164 = { val a = N -N iff N }
  val s_165 = { val a = N -N implies { N } }
  val s_166 = { val a = N -N implies (N) }
  val s_169 = { val a = N -N implies N }
  val s_170 = { val a = N -N leadsTo { N } }
  val s_171 = { val a = N -N leadsTo (N) }
  val s_174 = { val a = N -N leadsTo N }
  val s_175 = { val a = N -N -> { N } }
  val s_176 = { val a = N -N -> (N) }
  val s_177 = { val a = N -N -> [N] }
  val s_178 = { val a = N -N -> -N }
  val s_179 = { val a = N -N -> N }
  val s_180 = { val a = N { N } + { N } }
  val s_181 = { val a = N { N } + (N) }
  val s_182 = { val a = N { N } + [N] }
  val s_183 = { val a = N { N } + -N }
  val s_184 = { val a = N { N } + N }
  val s_185 = { val a = N { N } - { N } }
  val s_186 = { val a = N { N } - (N) }
  val s_187 = { val a = N { N } - [N] }
  val s_188 = { val a = N { N } - -N }
  val s_189 = { val a = N { N } - N }
  val s_190 = { val a = N { N } * { N } }
  val s_191 = { val a = N { N } * (N) }
  val s_192 = { val a = N { N } * [N] }
  val s_193 = { val a = N { N } * -N }
  val s_194 = { val a = N { N } * N }
  val s_195 = { val a = N { N } ^ { N } }
  val s_196 = { val a = N { N } ^ (N) }
  val s_197 = { val a = N { N } ^ [N] }
  val s_198 = { val a = N { N } ^ -N }
  val s_199 = { val a = N { N } ^ N }
  val s_200 = { val a = N { N } == { N } }
  val s_201 = { val a = N { N } == (N) }
  val s_202 = { val a = N { N } == [N] }
  val s_203 = { val a = N { N } == -N }
  val s_204 = { val a = N { N } == N }
  val s_205 = { val a = N { N } < { N } }
  val s_206 = { val a = N { N } < (N) }
  val s_207 = { val a = N { N } < [N] }
  val s_208 = { val a = N { N } < -N }
  val s_209 = { val a = N { N } < N }
  val s_210 = { val a = N { N } and { N } }
  val s_211 = { val a = N { N } and (N) }
  val s_212 = { val a = N { N } and [N] }
  val s_213 = { val a = N { N } and -N }
  val s_214 = { val a = N { N } and N }
  val s_215 = { val a = N { N } or { N } }
  val s_216 = { val a = N { N } or (N) }
  val s_217 = { val a = N { N } or [N] }
  val s_218 = { val a = N { N } or -N }
  val s_219 = { val a = N { N } or N }
  val s_220 = { val a = N { N } iff { N } }
  val s_221 = { val a = N { N } iff (N) }
  val s_222 = { val a = N { N } iff [N] }
  val s_223 = { val a = N { N } iff -N }
  val s_224 = { val a = N { N } iff N }
  val s_225 = { val a = N { N } implies { N } }
  val s_226 = { val a = N { N } implies (N) }
  val s_227 = { val a = N { N } implies [N] }
  val s_228 = { val a = N { N } implies -N }
  val s_229 = { val a = N { N } implies N }
  val s_230 = { val a = N { N } leadsTo { N } }
  val s_231 = { val a = N { N } leadsTo (N) }
  val s_232 = { val a = N { N } leadsTo [N] }
  val s_233 = { val a = N { N } leadsTo -N }
  val s_234 = { val a = N { N } leadsTo N }
  val s_235 = { val a = N { N } -> { N } }
  val s_236 = { val a = N { N } -> (N) }
  val s_237 = { val a = N { N } -> [N] }
  val s_238 = { val a = N { N } -> -N }
  val s_239 = { val a = N { N } -> N }
  val s_240 = { val a = N N + { N } }
  val s_241 = { val a = N N + (N) }
  val s_242 = { val a = N N + [N] }
  val s_243 = { val a = N N + -N }
  val s_244 = { val a = N N + N }
  val s_245 = { val a = N N - { N } }
  val s_246 = { val a = N N - (N) }
  val s_247 = { val a = N N - [N] }
  val s_248 = { val a = N N - -N }
  val s_249 = { val a = N N - N }
  val s_250 = { val a = N N * { N } }
  val s_251 = { val a = N N * (N) }
  val s_252 = { val a = N N * [N] }
  val s_253 = { val a = N N * -N }
  val s_254 = { val a = N N * N }
  val s_255 = { val a = N N ^ { N } }
  val s_256 = { val a = N N ^ (N) }
  val s_257 = { val a = N N ^ [N] }
  val s_258 = { val a = N N ^ -N }
  val s_259 = { val a = N N ^ N }
  val s_260 = { val a = N N == { N } }
  val s_261 = { val a = N N == (N) }
  val s_262 = { val a = N N == [N] }
  val s_263 = { val a = N N == -N }
  val s_264 = { val a = N N == N }
  val s_265 = { val a = N N < { N } }
  val s_266 = { val a = N N < (N) }
  val s_267 = { val a = N N < [N] }
  val s_268 = { val a = N N < -N }
  val s_269 = { val a = N N < N }
  val s_270 = { val a = N N and { N } }
  val s_271 = { val a = N N and (N) }
  val s_272 = { val a = N N and [N] }
  val s_273 = { val a = N N and -N }
  val s_274 = { val a = N N and N }
  val s_275 = { val a = N N or { N } }
  val s_276 = { val a = N N or (N) }
  val s_277 = { val a = N N or [N] }
  val s_278 = { val a = N N or -N }
  val s_279 = { val a = N N or N }
  val s_280 = { val a = N N iff { N } }
  val s_281 = { val a = N N iff (N) }
  val s_282 = { val a = N N iff [N] }
  val s_283 = { val a = N N iff -N }
  val s_284 = { val a = N N iff N }
  val s_285 = { val a = N N implies { N } }
  val s_286 = { val a = N N implies (N) }
  val s_287 = { val a = N N implies [N] }
  val s_288 = { val a = N N implies -N }
  val s_289 = { val a = N N implies N }
  val s_290 = { val a = N N leadsTo { N } }
  val s_291 = { val a = N N leadsTo (N) }
  val s_292 = { val a = N N leadsTo [N] }
  val s_293 = { val a = N N leadsTo -N }
  val s_294 = { val a = N N leadsTo N }
  val s_295 = { val a = N N -> { N } }
  val s_296 = { val a = N N -> (N) }
  val s_297 = { val a = N N -> [N] }
  val s_298 = { val a = N N -> -N }
  val s_299 = { val a = N N -> N }
  val s_300 = { val a = N a }
  val s_301 = { val a = N a.f }
  val s_302 = { val a = N a.f(N) }
  val s_303 = { val a = N a == N }
  val s_304 = { val a = N a(N) }
  val s_305 = { val a = N (a, N) }
  val s_306 = { val a = N (a).f }
  val s_307 = { val a = N ((x, y)) => a }
  val s_308 = { val a = N x => a }
  val s_309 = { val a = N (x) => a }
  val s_310 = { val a = N { x: a } }
  val s_311 = { val a = N { ...a, x: N } }
  val s_312 = { val a = N and { a, a } }
  val s_313 = { val a = N and(a, a) }
  val s_314 = { val a = N or { a, a } and a }
  val s_315 = { val a = N not(a) }
  val s_316 = { val a = N all { a } }
  val s_317 = { val a = N any { a, a } }
  val s_318 = { val a = N if (a) a else a }
  val s_319 = { val a = N match a { A => a | _ => a } }
  val s_320 = { val a = N val b = a b }
  val s_321 = { val a = N def f(x) = a f(a) }
  val s_322 = { val a = N pure val b = a (b) }
  val s_323 = { val a = N invariant + a }
  val s_324 = { val a = N observation.in(a) }
  val s_325 = { val a = N [N][N] }
  val s_326 = { val a = N -a }
  val s_327 = { val a = N "s" + a }
  val s_328 = { val a = N () }
  val s_329 = { val a = N Set(a) }
  val s_330 = { val a = N iff(a, a) }
  val s_331 = { val a = N x' = a }
  val s_332 = { def a(x) = x a }
  val s_333 = { def a(x) = x a.f }
  val s_334 = { def a(x) = x a.f(N) }
  val s_335 = { def a(x) = x a == N }
  val s_336 = { def a(x) = x a(N) }
  val s_337 = { def a(x) = x (a, N) }
  val s_338 = { def a(x) = x (a).f }
  val s_339 = { def a(x) = x ((x, y)) => a }
  val s_340 = { def a(x) = x x => a }
  val s_341 = { def a(x) = x (x) => a }
  val s_342 = { def a(x) = x { x: a } }
  val s_343 = { def a(x) = x { ...a, x: N } }
  val s_344 = { def a(x) = x and { a, a } }
  val s_345 = { def a(x) = x and(a, a) }
  val s_346 = { def a(x) = x or { a, a } and a }
  val s_347 = { def a(x) = x not(a) }
  val s_348 = { def a(x) = x all { a } }
  val s_349 = { def a(x) = x any { a, a } }
  val s_350 = { def a(x) = x if (a) a else a }
  val s_351 = { def a(x) = x match a { A => a | _ => a } }
  val s_352 = { def a(x) = x val b = a b }
  val s_353 = { def a(x) = x def f(x) = a f(a) }
  val s_354 = { def a(x) = x pure val b = a (b) }
  val s_355 = { def a(x) = x invariant + a }
  val s_356 = { def a(x) = x observation.in(a) }
  val s_357 = { def a(x) = x [N][N] }
  val s_358 = { def a(x) = x -a }
  val s_359 = { def a(x) = x "s" + a }
  val s_360 = { def a(x) = x () }
  val s_361 = { def a(x) = x Set(a) }
  val s_362 = { def a(x) = x iff(a, a) }
  val s_363 = { def a(x) = x x' = a }
  val s_364 = { val a = N.f a }
  val s_365 = { val a = N.f a.f }
  val s_366 = { val a = N.f a.f(N) }
  val s_367 = { val a = N.f a == N }
  val s_368 = { val a = N.f a(N) }
  val s_369 = { val a = N.f (a, N) }
  val s_370 = { val a = N.f (a).f }
  val s_371 = { val a = N.f ((x, y)) => a }
  val s_372 = { val a = N.f x => a }
  val s_373 = { val a = N.f (x) => a }
  val s_374 = { val a = N.f { x: a } }
  val s_375 = { val a = N.f { ...a, x: N } }
  val s_376 = { val a = N.f and { a, a } }
  val s_377 = { val a = N.f and(a, a) }
  val s_378 = { val a = N.f or { a, a } and a }
  val s_379 = { val a = N.f not(a) }
  val s_380 = { val a = N.f all { a } }
  val s_381 = { val a = N.f any { a, a } }
  val s_382 = { val a = N.f if (a) a else a }
  val s_383 = { val a = N.f match a { A => a | _ => a } }
  val s_384 = { val a = N.f val b = a b }
  val s_385 = { val a = N.f def f(x) = a f(a) }
  val s_386 = { val a = N.f pure val b = a (b) }
  val s_387 = { val a = N.f invariant + a }
  val s_388 = { val a = N.f observation.in(a) }
  val s_389 = { val a = N.f [N][N] }
  val s_390 = { val a = N.f -a }
  val s_391 = { val a = N.f "s" + a }
  val s_392 = { val a = N.f () }
  val s_393 = { val a = N.f Set(a) }
  val s_394 = { val a = N.f iff(a, a) }
  val s_395 = { val a = N.f x' = a }
  val s_396 = { val a = N.f(N) a }
  val s_397 = { val a = N.f(N) a.f }
  val s_398 = { val a = N.f(N) a.f(N) }
  val s_399 = { val a = N.f(N) a == N }
  val s_400 = { val a = N.f(N) a(N) }
  val s_401 = { val a = N.f(N) (a, N) }
  val s_402 = { val a = N.f(N) (a).f }
  val s_403 = { val a = N.f(N) ((x, y)) => a }
  val s_404 = { val a = N.f(N) x => a }
  val s_405 = { val a = N.f(N) (x) => a }
  val s_406 = { val a = N.f(N) { x: a } }
  val s_407 = { val a = N.f(N) { ...a, x: N } }
  val s_408 = { val a = N.f(N) and { a, a } }
  val s_409 = { val a = N.f(N) and(a, a) }
  val s_410 = { val a = N.f(N) or { a, a } and a }
  val s_411 = { val a = N.f(N) not(a) }
  val s_412 = { val a = N.f(N) all { a } }
  val s_413 = { val a = N.f(N) any { a, a } }
  val s_414 = { val a = N.f(N) if (a) a else a }
  val s_415 = { val a = N.f(N) match a { A => a | _ => a } }
  val s_416 = { val a = N.f(N) val b = a b }
  val s_417 = { val a = N.f(N) def f(x) = a f(a) }
  val s_418 = { val a = N.f(N) pure val b = a (b) }
  val s_419 = { val a = N.f(N) invariant + a }
  val s_420 = { val a = N.f(N) observation.in(a) }
  val s_421 = { val a = N.f(N) [N][N] }
  val s_422 = { val a = N.f(N) -a }
  val s_423 = { val a = N.f(N) "s" + a }
  val s_424 = { val a = N.f(N) () }
  val s_425 = { val a = N.f(N) Set(a) }
  val s_426 = { val a = N.f(N) iff(a, a) }
  val s_427 = { val a = N.f(N) x' = a }
  val s_428 = { val a = f(N) a }
  val s_429 = { val a = f(N) a.f }
  val s_430 = { val a = f(N) a.f(N) }
  val s_431 = { val a = f(N) a == N }
  val s_432 = { val a = f(N) a(N) }
  val s_433 = { val a = f(N) (a, N) }
  val s_434 = { val a = f(N) (a).f }
  val s_435 = { val a = f(N) ((x, y)) => a }
  val s_436 = { val a = f(N) x => a }
  val s_437 = { val a = f(N) (x) => a }
  val s_438 = { val a = f(N) { x: a } }
  val s_439 = { val a = f(N) { ...a, x: N } }
  val s_440 = { val a = f(N) and { a, a } }
  val s_441 = { val a = f(N) and(a, a) }
  val s_442 = { val a = f(N) or { a, a } and a }
  val s_443 = { val a = f(N) not(a) }
  val s_444 = { val a = f(N) all { a } }
  val s_445 = { val a = f(N) any { a, a } }
  val s_446 = { val a = f(N) if (a) a else a }
  val s_447 = { val a = f(N) match a { A => a | _ => a } }
  val s_448 = { val a = f(N) val b = a b }
  val s_449 = { val a = f(N) def f(x) = a f(a) }
  val s_450 = { val a = f(N) pure val b = a (b) }
  val s_451 = { val a = f(N) invariant + a }
  val s_452 = { val a = f(N) observation.in(a) }
  val s_453 = { val a = f(N) [N][N] }
  val s_454 = { val a = f(N) -a }
  val s_455 = { val a = f(N) "s" + a }
  val s_456 = { val a = f(N) () }
  val s_457 = { val a = f(N) Set(a) }
  val s_458 = { val a = f(N) iff(a, a) }
  val s_459 = { val a = f(N) x' = a }
  val s_460 = { val a = [N] a }
  val s_461 = { val a = [N] a.f }
  val s_462 = { val a = [N] a.f(N) }
  val s_463 = { val a = [N] a == N }
  val s_464 = { val a = [N] a(N) }
  val s_465 = { val a = [N] (a, N) }
  val s_466 = { val a = [N] (a).f }
  val s_467 = { val a = [N] ((x, y)) => a }
  val s_468 = { val a = [N] x => a }
  val s_469 = { val a = [N] (x) => a }
  val s_470 = { val a = [N] { x: a } }
  val s_471 = { val a = [N] { ...a, x: N } }
  val s_472 = { val a = [N] and { a, a } }
  val s_473 = { val a = [N] and(a, a) }
  val s_474 = { val a = [N] or { a, a } and a }
  val s_475 = { val a = [N] not(a) }
  val s_476 = { val a = [N] all { a } }
  val s_477 = { val a = [N] any { a, a } }
  val s_478 = { val a = [N] if (a) a else a }
  val s_479 = { val a = [N] match a { A => a | _ => a } }
  val s_480 = { val a = [N] val b = a b }
  val s_481 = { val a = [N] def f(x) = a f(a) }
  val s_482 = { val a = [N] pure val b = a (b) }
  val s_483 = { val a = [N] invariant + a }
  val s_484 = { val a = [N] observation.in(a) }
  val s_485 = { val a = [N] [N][N] }
  val s_486 = { val a = [N] -a }
  val s_487 = { val a = [N] "s" + a }
  val s_488 = { val a = [N] () }
  val s_489 = { val a = [N] Set(a) }
  val s_490 = { val a = [N] iff(a, a) }
  val s_491 = { val a = [N] x' = a }
  val s_492 = { val a = x => x a }
  val s_493 = { val a = x => x a.f }
  val s_494 = { val a = x => x a.f(N) }
  val s_495 = { val a = x => x a == N }
  val s_496 = { val a = x => x a(N) }
  val s_497 = { val a = x => x (a, N) }
  val s_498 = { val a = x => x (a).f }
  val s_499 = { val a = x => x ((x, y)) => a }
  val s_500 = { val a = x => x x => a }
  val s_501 = { val a = x => x (x) => a }
  val s_502 = { val a = x => x { x: a } }
  val s_503 = { val a = x => x { ...a, x: N } }
  val s_504 = { val a = x => x and { a, a } }
  val s_505 = { val a = x => x and(a, a) }
  val s_506 = { val a = x => x or { a, a } and a }
  val s_507 = { val a = x => x not(a) }
  val s_508 = { val a = x => x all { a } }
  val s_509 = { val a = x => x any { a, a } }
  val s_510 = { val a = x => x if (a) a else a }
  val s_511 = { val a = x => x match a { A => a | _ => a } }
  val s_512 = { val a = x => x val b = a b }
  val s_513 = { val a = x => x def f(x) = a f(a) }
  val s_514 = { val a = x => x pure val b = a (b) }
  val s_515 = { val a = x => x invariant + a }
  val s_516 = { val a = x => x observation.in(a) }
  val s_517 = { val a = x => x [N][N] }
  val s_518 = { val a = x => x -a }
  val s_519 = { val a = x => x "s" + a }
  val s_520 = { val a = x => x () }
  val s_521 = { val a = x => x Set(a) }
  val s_522 = { val a = x => x iff(a, a) }
  val s_523 = { val a = x => x x' = a }
  val s_524 = { val a = if (true) N else N a }
  val s_525 = { val a = if (true) N else N a.f }
  val s_526 = { val a = if (true) N else N a.f(N) }
  val s_527 = { val a = if (true) N else N a == N }
  val s_528 = { val a = if (true) N else N a(N) }
  val s_529 = { val a = if (true) N else N (a, N) }
  val s_530 = { val a = if (true) N else N (a).f }
  val s_531 = { val a = if (true) N else N ((x, y)) => a }
  val s_532 = { val a = if (true) N else N x => a }
  val s_533 = { val a = if (true) N else N (x) => a }
  val s_534 = { val a = if (true) N else N { x: a } }
  val s_535 = { val a = if (true) N else N { ...a, x: N } }
  val s_536 = { val a = if (true) N else N and { a, a } }
  val s_537 = { val a = if (true) N else N and(a, a) }
  val s_538 = { val a = if (true) N else N or { a, a } and a }
  val s_539 = { val a = if (true) N else N not(a) }
  val s_540 = { val a = if (true) N else N all { a } }
  val s_541 = { val a = if (true) N else N any { a, a } }
  val s_542 = { val a = if (true) N else N if (a) a else a }
  val s_543 = { val a = if (true) N else N match a { A => a | _ => a } }
  val s_544 = { val a = if (true) N else N val b = a b }
  val s_545 = { val a = if (true) N else N def f(x) = a f(a) }
  val s_546 = { val a = if (true) N else N pure val b = a (b) }
  val s_547 = { val a = if (true) N else N invariant + a }
  val s_548 = { val a = if (true) N else N observation.in(a) }
  val s_549 = { val a = if (true) N else N [N][N] }
  val s_550 = { val a = if (true) N else N -a }
  val s_551 = { val a = if (true) N else N "s" + a }
  val s_552 = { val a = if (true) N else N () }
  val s_553 = { val a = if (true) N else N Set(a) }
  val s_554 = { val a = if (true) N else N iff(a, a) }
  val s_555 = { val a = if (true) N else N x' = a }
  val s_556 = { val a = { val b = N b } a }
  val s_557 = { val a = { val b = N b } a.f }
  val s_558 = { val a = { val b = N b } a.f(N) }
  val s_559 = { val a = { val b = N b } a == N }
  val s_560 = { val a = { val b = N b } a(N) }
  val s_561 = { val a = { val b = N b } (a, N) }
  val s_562 = { val a = { val b = N b } (a).f }
  val s_563 = { val a = { val b = N b } ((x, y)) => a }
  val s_564 = { val a = { val b = N b } x => a }
  val s_565 = { val a = { val b = N b } (x) => a }
  val s_566 = { val a = { val b = N b } { x: a } }
  val s_567 = { val a = { val b = N b } { ...a, x: N } }
  val s_568 = { val a = { val b = N b } and { a, a } }
  val s_569 = { val a = { val b = N b } and(a, a) }
  val s_570 = { val a = { val b = N b } or { a, a } and a }
  val s_571 = { val a = { val b = N b } not(a) }
  val s_572 = { val a = { val b = N b } all { a } }
  val s_573 = { val a = { val b = N b } any { a, a } }
  val s_574 = { val a = { val b = N b } if (a) a else a }
  val s_575 = { val a = { val b = N b } match a { A => a | _ => a } }
  val s_576 = { val a = { val b = N b } val b = a b }
  val s_577 = { val a = { val b = N b } def f(x) = a f(a) }
  val s_578 = { val a = { val b = N b } pure val b = a (b) }
  val s_579 = { val a = { val b = N b } invariant + a }
  val s_580 = { val a = { val b = N b } observation.in(a) }
  val s_581 = { val a = { val b = N b } [N][N] }
  val s_582 = { val a = { val b = N b } -a }
  val s_583 = { val a = { val b = N b } "s" + a }
  val s_584 = { val a = { val b = N b } () }
  val s_585 = { val a = { val b = N b } Set(a) }
  val s_586 = { val a = { val b = N b } iff(a, a) }
  val s_587 = { val a = { val b = N b } x' = a }
  val s_588 = { val a = invariant a }
  val s_589 = { val a = invariant a.f }
  val s_590 = { val a = invariant a.f(N) }
  val s_591 = { val a = invariant a == N }
  val s_592 = { val a = invariant a(N) }
  val s_593 = { val a = invariant (a, N) }
  val s_594 = { val a = invariant (a).f }
  val s_595 = { val a = invariant ((x, y)) => a }
  val s_596 = { val a = invariant x => a }
  val s_597 = { val a = invariant (x) => a }
  val s_598 = { val a = invariant { x: a } }
  val s_599 = { val a = invariant { ...a, x: N } }
  val s_600 = { val a = invariant and { a, a } }
  val s_601 = { val a = invariant and(a, a) }
  val s_602 = { val a = invariant or { a, a } and a }
  val s_603 = { val a = invariant not(a) }
  val s_604 = { val a = invariant all { a } }
  val s_605 = { val a = invariant any { a, a } }
  val s_606 = { val a = invariant if (a) a else a }
  val s_607 = { val a = invariant match a { A => a | _ => a } }
  val s_608 = { val a = invariant val b = a b }
  val s_609 = { val a = invariant def f(x) = a f(a) }
  val s_610 = { val a = invariant pure val b = a (b) }
  val s_611 = { val a = invariant invariant + a }
  val s_612 = { val a = invariant observation.in(a) }
  val s_613 = { val a = invariant [N][N] }
  val s_614 = { val a = invariant -a }
  val s_615 = { val a = invariant "s" + a }
  val s_616 = { val a = invariant () }
  val s_617 = { val a = invariant Set(a) }
  val s_618 = { val a = invariant iff(a, a) }
  val s_619 = { val a = invariant x' = a }
  val s_620 = { val a = observation a }
  val s_621 = { val a = observation a.f }
  val s_622 = { val a = observation a.f(N) }
  val s_623 = { val a = observation a == N }
  val s_624 = { val a = observation a(N) }
  val s_625 = { val a = observation (a, N) }
  val s_626 = { val a = observation (a).f }
  val s_627 = { val a = observation ((x, y)) => a }
  val s_628 = { val a = observation x => a }
  val s_629 = { val a = observation (x) => a }
  val s_630 = { val a = observation { x: a } }
  val s_631 = { val a = observation { ...a, x: N } }
  val s_632 = { val a = observation and { a, a } }
  val s_633 = { val a = observation and(a, a) }
  val s_634 = { val a = observation or { a, a } and a }
  val s_635 = { val a = observation not(a) }
  val s_636 = { val a = observation all { a } }
  val s_637 = { val a = observation any { a, a } }
  val s_638 = { val a = observation if (a) a else a }
  val s_639 = { val a = observation match a { A => a | _ => a } }
  val s_640 = { val a = observation val b = a b }
  val s_641 = { val a = observation def f(x) = a f(a) }
  val s_642 = { val a = observation pure val b = a (b) }
  val s_643 = { val a = observation invariant + a }
  val s_644 = { val a = observation observation.in(a) }
  val s_645 = { val a = observation [N][N] }
  val s_646 = { val a = observation -a }
  val s_647 = { val a = observation "s" + a }
  val s_648 = { val a = observation () }
  val s_649 = { val a = observation Set(a) }
  val s_650 = { val a = observation iff(a, a) }
  val s_651 = { val a = observation x' = a }
  val s_652 = { val (a, b) = N a }
  val s_653 = { val (a, b) = N a.f }
  val s_654 = { val (a, b) = N a.f(N) }
  val s_655 = { val (a, b) = N a == N }
  val s_656 = { val (a, b) = N a(N) }
  val s_657 = { val (a, b) = N (a, N) }
  val s_658 = { val (a, b) = N (a).f }
  val s_659 = { val (a, b) = N ((x, y)) => a }
  val s_660 = { val (a, b) = N x => a }
  val s_661 = { val (a, b) = N (x) => a }
  val s_662 = { val (a, b) = N { x: a } }
  val s_663 = { val (a, b) = N { ...a, x: N } }
  val s_664 = { val (a, b) = N and { a, a } }
  val s_665 = { val (a, b) = N and(a, a) }
  val s_666 = { val (a, b) = N or { a, a } and a }
  val s_667 = { val (a, b) = N not(a) }
  val s_668 = { val (a, b) = N all { a } }
  val s_669 = { val (a, b) = N any { a, a } }
  val s_670 = { val (a, b) = N if (a) a else a }
  val s_671 = { val (a, b) = N match a { A => a | _ => a } }
  val s_672 = { val (a, b) = N val b = a b }
  val s_673 = { val (a, b) = N def f(x) = a f(a) }
  val s_674 = { val (a, b) = N pure val b = a (b) }
  val s_675 = { val (a, b) = N invariant + a }
  val s_676 = { val (a, b) = N observation.in(a) }
  val s_677 = { val (a, b) = N [N][N] }
  val s_678 = { val (a, b) = N -a }
  val s_679 = { val (a, b) = N "s" + a }
  val s_680 = { val (a, b) = N () }
  val s_681 = { val (a, b) = N Set(a) }
  val s_682 = { val (a, b) = N iff(a, a) }
  val s_683 = { val (a, b) = N x' = a }
  val s_684 = { nondet a = N.oneOf() a }
  val s_685 = { nondet a = N.oneOf() a.f }
  val s_686 = { nondet a = N.oneOf() a.f(N) }
  val s_687 = { nondet a = N.oneOf() a == N }
  val s_688 = { nondet a = N.oneOf() a(N) }
  val s_689 = { nondet a = N.oneOf() (a, N) }
  val s_690 = { nondet a = N.oneOf() (a).f }
  val s_691 = { nondet a = N.oneOf() ((x, y)) => a }
  val s_692 = { nondet a = N.oneOf() x => a }
  val s_693 = { nondet a = N.oneOf() (x) => a }
  val s_694 = { nondet a = N.oneOf() { x: a } }
  val s_695 = { nondet a = N.oneOf() { ...a, x: N } }
  val s_696 = { nondet a = N.oneOf() and { a, a } }
  val s_697 = { nondet a = N.oneOf() and(a, a) }
  val s_698 = { nondet a = N.oneOf() or { a, a } and a }
  val s_699 = { nondet a = N.oneOf() not(a) }
  val s_700 = { nondet a = N.oneOf() all { a } }
  val s_701 = { nondet a = N.oneOf() any { a, a } }
  val s_702 = { nondet a = N.oneOf() if (a) a else a }
  val s_703 = { nondet a = N.oneOf() match a { A => a | _ => a } }
  val s_704 = { nondet a = N.oneOf() val b = a b }
  val s_705 = { nondet a = N.oneOf() def f(x) = a f(a) }
  val s_706 = { nondet a = N.oneOf() pure val b = a (b) }
  val s_707 = { nondet a = N.oneOf() invariant + a }
  val s_708 = { nondet a = N.oneOf() observation.in(a) }
  val s_709 = { nondet a = N.oneOf() [N][N] }
  val s_710 = { nondet a = N.oneOf() -a }
  val s_711 = { nondet a = N.oneOf() "s" + a }
  val s_712 = { nondet a = N.oneOf() () }
  val s_713 = { nondet a = N.oneOf() Set(a) }
  val s_714 = { nondet a = N.oneOf() iff(a, a) }
  val s_715 = { nondet a = N.oneOf() x' = a }
  val s_716 = { val a = { x: N } a }
  val s_717 = { val a = { x: N } a.f }
  val s_718 = { val a = { x: N } a.f(N) }
  val s_719 = { val a = { x: N } a == N }
  val s_720 = { val a = { x: N } a(N) }
  val s_721 = { val a = { x: N } (a, N) }
  val s_722 = { val a = { x: N } (a).f }
  val s_723 = { val a = { x: N } ((x, y)) => a }
  val s_724 = { val a = { x: N } x => a }
  val s_725 = { val a = { x: N } (x) => a }
  val s_726 = { val a = { x: N } { x: a } }
  val s_727 = { val a = { x: N } { ...a, x: N } }
  val s_728 = { val a = { x: N } and { a, a } }
  val s_729 = { val a = { x: N } and(a, a) }
  val s_730 = { val a = { x: N } or { a, a } and a }
  val s_731 = { val a = { x: N } not(a) }
  val s_732 = { val a = { x: N } all { a } }
  val s_733 = { val a = { x: N } any { a, a } }
  val s_734 = { val a = { x: N } if (a) a else a }
  val s_735 = { val a = { x: N } match a { A => a | _ => a } }
  val s_736 = { val a = { x: N } val b = a b }
  val s_737 = { val a = { x: N } def f(x) = a f(a) }
  val s_738 = { val a = { x: N } pure val b = a (b) }
  val s_739 = { val a = { x: N } invariant + a }
  val s_740 = { val a = { x: N } observation.in(a) }
  val s_741 = { val a = { x: N } [N][N] }
  val s_742 = { val a = { x: N } -a }
  val s_743 = { val a = { x: N } "s" + a }
  val s_744 = { val a = { x: N } () }
  val s_745 = { val a = { x: N } Set(a) }
  val s_746 = { val a = { x: N } iff(a, a) }
  val s_747 = { val a = { x: N } x' = a }
}

// Random expressions. They need no meaning.
module random {
  val r_0 = temporal a = ((), []); a;
  val r_1 = action c = 0x1F + a + "s t" == true + pure val { a, b } = if (from) 1_000 else from; -a 1;
  val r_2 = match true { | A(x) => _u | B => 1 | _ => 1 };
  val r_3 = x' = match (M::n) { | A(x) => Set(c, ()) | B => M::n iff 1_000 | _ => [] - 1 } iff _u != "s t" or ((x, y)) => ();
  val r_4 = { a: match x_1 { | A(x) => _u | B => true | _ => b } -> (x) => _u, b: (true.f(1_000)) };
  val r_5 = { a: 0x1F, b: () };
  val r_6 = { ...M::n, b: M::n };
  val r_7 = def f(a, b) = b; c;
  val r_8 = def f(a, b) = from M::n;
  val r_9 = x' = all { 1, () } and "s t" and Set / Set;
  val r_10 = (from + "s t");
  val r_11 = M::n;
  val r_12 = any { { ...x' = (), b: { ...a, b: "s t" } } and (1), -c >= -(Set) };
  val r_13 = b;
  val r_14 = _ => def h(): int = b 1_000;
  val r_15 = any { _u, [] };
  val r_16 = 1[[]];
  val r_17 = 1[a];
  val r_18 = (x, y) => 0x1F._12;
  val r_19 = if (1_000) [] else from * x_1 ^ M::n;
  val r_20 = 1_000 and 0x1F.f;
  val r_21 = { a: f(if (Foo) 0x1F else b, x_1[x_1]), b: { a: c[from], b: 1_000 >= Foo } };
  val r_22 = -a * nondet c = val (a, _, c) = { M::n }; true iff 1; b.f + -0x1F;
  val r_23 = 0x1F[{ _u }];
  val r_24 = c leadsTo c and 1[b] and def f(a, b) = c != from c * a + pure def g(a: Set[M::T], _: ({ a: str, b: str, }, R[bool, str]) => Set[t]): int = 0x1F * or { M::n, x_1 } or { () implies Set, if (()) a else "s t" };
  val r_25 = (true, 1_000 % Set < "s t");
  val r_26 = { ...(), b: from }._1 and (f(0x1F, Set), b * 1_000) ^ val v: t = Set(M::n.f(()), "s t" ^ x_1) pure val c = 1_000["s t"]; c < Foo;
  val r_27 = { a: c, b: () } != true["s t"] ^ { (_u, Foo) };
  val r_28 = (all { _u leadsTo a[from], _u < 1 < { M::n } });
  val r_29 = _ => action c = a a >= nondet b = 1_000; 0x1F.f(a);
  val r_30 = { 1_000 };
  val r_31 = any { "s t", if (a) Set else _u }._12;
  val r_32 = Set({ x' = x' = a }, _ => ((x, _, z)) => c._12);
  val r_33 = { ...true % "s t", b: c + 1_000 };
  val r_34 = (if ({ Set }) { b } else true * 1_000);
  val r_35 = M::n ^ c;
  val r_36 = c * 1_000 leadsTo match b { | A(x) => M::n | B => 1 | _ => Set } or M::n[[]] < from.and != { a: (from), b: c ^ () } % x_1 % () or from[Foo];
  val r_37 = -from;
  val r_38 = a == (match () { | A(x) => 0x1F | B => Set | _ => Foo }, Foo != "s t") != -() iff Set(0x1F, [])[a + [] and ((x, y)) => _u];
  val r_39 = pure val a = x_1 - { 1 } + b; nondet b = x_1 < () iff 0x1F; (x) => M::n or List(b, 1_000);
  val r_40 = List(and { match val a = Set b { | A(x) => (b) | B => c | _ => x' = [] }, x_1 - () % pure val { a, b } = a; Set }, 0x1F);
  val r_41 = b[Set];
  val r_42 = pure val c = -Foo 0x1F.M::g iff _ => ();
  val r_43 = -M::n;
  val r_44 = x' = (1_000);
  val r_45 = def h(): int = 0x1F 0x1F or match a { | A(x) => Foo | B => x_1 | _ => 0x1F };
  val r_46 = x => "s t".f(c) - x' = [];
  val r_47 = List(pure def g(a: { a: t, b: int }, _: Set[(t)]): int = "s t" M::n.f(match b { | A(x) => Foo | B => Set | _ => Foo }), x' = c * M::n implies a);
  val r_48 = (-[] != true, [] * Set.f("s t" -> c));
  val r_49 = x' = _ => ();
  val r_50 = -a;
  val r_51 = x' = 0x1F;
  val r_52 = if (x' = { ...1, b: () }) x' = M::n < a else match 1_000 implies "s t" { | A(x) => and { c, c } | B => Set[()] | _ => pure def g(a: (T, str), _: int => bool): t -> Set[bool] = [] 1 };
  val r_53 = (((true[c], _u), Set % [] / match M::n { | A(x) => a | B => c | _ => true }));
  val r_54 = if (true) 1_000 else b;
  val r_55 = any { Foo, Set };
  val r_56 = action c = and { () >= [], [] / x_1 } x' = match 1 { | A(x) => [] | B => _u | _ => 0x1F };
  val r_57 = 1_000;
  val r_58 = ();
  val r_59 = true % x_1 < if (b) x_1 else true < Set([] or [], M::n leadsTo x_1);
  val r_60 = x' = x_1;
  val r_61 = (x_1 % Set, { ...b, b: M::n });
  val r_62 = 1 implies 0x1F;
  val r_63 = -from;
  val r_64 = 0x1F < "s t";
  val r_65 = x_1.f(Foo);
  val r_66 = Foo >= 0x1F != 1_000 + c % { ...from, b: Foo }.f(a and Foo);
  val r_67 = action c = any { true, "s t" } >= { ...1, b: x_1 } from;
  val r_68 = Set < [] % 1_000 * 1_000;
  val r_69 = { x_1 };
  val r_70 = x_1;
  val r_71 = pure def g(a: (int, bool), _: Set[(t)]): M::T = -M::n match Foo { | A(x) => () | B => a | _ => true };
  val r_72 = { a: a - Foo % pure def g(a: (t, int), _: (int -> M::T, M::T -> bool) => (t)): bool => bool => (M::T, int) = Set; 0x1F, b: x' = { ...[], b: 0x1F } }.f("s t" ^ "s t" != 0x1F and pure val { a, b } = [].f(_u) [] < x_1);
  val r_73 = true;
  val r_74 = { ...c, b: M::n };
  val r_75 = all { () iff from iff if (from) true else M::n ^ M::n ^ _u implies from, x' = List({ ...c, b: from }, { Foo }) };
  val r_76 = if (Foo) [] else b;
  val r_77 = -() < x_1 and ();
  val r_78 = f(val v: t => int -> str = Set < M::n * x_1.and def h(): int = _u; from % _u[c], and { "s t", or { x_1, c } } != any { 1_000, M::n } != 1_000 -> 1);
  val r_79 = -_u;
  val r_80 = Foo;
  val r_81 = M::n._1 / true != x' = _u iff x_1;
  val r_82 = and(val (a, _, c) = if (from) Set else b; if (from) true else Set, ((Foo, x_1)));
  val r_83 = { (_u, "s t") };
  val r_84 = b implies { a: _u, b: "s t" } or c.f(0x1F);
  val r_85 = { a: M::n, b: x_1 };
  val r_86 = (x) => "s t";
  val r_87 = def h(): int = 1 1_000;
  val r_88 = (1, { a: Set, b: c }.M::g) or x' = (x) => a;
  val r_89 = 1_000.M::g;
  val r_90 = x => [];
  val r_91 = { 0x1F };
  val r_92 = 1_000._1;
  val r_93 = 0x1F[true] or 1_000 - c;
  val r_94 = 1[c] * true * x_1;
  val r_95 = { ...[] - -_u, b: 1.M::g % 1_000 };
  val r_96 = 0x1F;
  val r_97 = if (true) (x, y) => x' = Foo < nondet a = { 0x1F }; { ...a, b: a } else if (from) M::n - _u else -from -> { ...c, b: _u }.M::g;
  val r_98 = { a: _ => [], b: (a, Foo) };
  val r_99 = ((x, y)) => { ...List({ a: [], b: () }, Set >= "s t"), b: b leadsTo () or { _u } };
  val r_100 = iff((Foo), val a = if (-"s t") 0x1F else val b = _u; Foo; -{ a: 0x1F, b: from });
  val r_101 = iff(1_000, 1);
  val r_102 = x' = val c = (from); from iff "s t";
  val r_103 = match match 1_000 { | A(x) => a | B => 1 | _ => () } { | A(x) => or { a, 1_000 } | B => [].and | _ => 1 < true };
  val r_104 = action a = [] Set;
  val r_105 = M::n % and { true, a } * b and if (_u) [] else _u < if (Set) from else M::n;
  val r_106 = if (()) b else 0x1F and M::n * M::n;
  val r_107 = -b and x_1;
  val r_108 = from - 1;
  val r_109 = c;
  val r_110 = b / from >= x' = match Set { | A(x) => _u | B => 0x1F | _ => 1_000 } or any { "s t", c };
  val r_111 = (val (a, _, c) = Set; 0x1F or 1_000.f(0x1F) iff x' = x_1, -if (M::n leadsTo x_1) Set != 1_000 else Set -> 1);
  val r_112 = if (1_000) () else Foo;
  val r_113 = (b, b) == match 1_000 { | A(x) => 1_000 | B => 1_000 | _ => 0x1F };
  val r_114 = b[Set];
  val r_115 = 1;
  val r_116 = -a == x_1 != c >= true leadsTo (M::n, 1_000);
  val r_117 = x_1 % _u + M::n.f(b);
  val r_118 = from;
  val r_119 = _u;
  val r_120 = and((1_000 -> 1_000, 0x1F >= 0x1F), x => (c));
  val r_121 = 0x1F;
  val r_122 = from.and;
  val r_123 = (1 ^ 1, true) implies pure val { a, b } = 1; M::n and "s t" or _u;
  val r_124 = iff(from, c) - (Set(val b = [] (), ((x, y)) => b), { from }.f(all { c, () }));
  val r_125 = ((x, y)) => M::n -> (x, y) => b leadsTo x' = ()[Foo];
  val r_126 = match 1 { | A(x) => from | B => true | _ => () } leadsTo -M::n >= val v: R[(t), (t, bool)] = a and Foo c / Foo;
  val r_127 = { x => _ => [] }[M::n + b * if (from) () else 0x1F.f(match b { | A(x) => true leadsTo 0x1F | B => "s t" implies [] | _ => x_1.and })];
  val r_128 = () % Foo / { x_1 };
  val r_129 = { 1 }[-"s t"] and -(M::n, ());
  val r_130 = if (0x1F._12) if (0x1F) 0x1F else () else f(_u, M::n);
  val r_131 = { a: 0x1F - 0x1F, b: 1_000 or 1_000 };
  val r_132 = -f(a iff 1_000, val v: M::T => int -> bool => T = from x_1).f;
  val r_133 = Set._1 == if (M::n) x_1 else Foo;
  val r_134 = match x_1.f { | A(x) => from != [] | B => c % [] | _ => _u or x_1 }.and or x' = from == a[-_u];
  val r_135 = val b = "s t" [];
  val r_136 = val (a, _, c) = _u.f(_u) from iff ().f({ M::n + b });
  val r_137 = all { pure def g(a: M::T, _: (bool -> str, (T)) => int): str -> Set[T] = b; a, val (a, _, c) = c Foo } % any { if (true) from else "s t", match 0x1F { | A(x) => () | B => Foo | _ => c } } == Set(1_000, _u);
  val r_138 = x => a;
  val r_139 = [] - if ({ ...a, b: { a: [], b: () } }) ((), b).and else match { 1 } { | A(x) => 0x1F iff true | B => if ("s t") [] else from | _ => x_1 -> Foo };
  val r_140 = -if (Foo % ()) { [] } else 1_000._1;
  val r_141 = def f(a, b) = c a;
  val r_142 = x' = _ => 0x1F;
  val r_143 = [];
  val r_144 = and { action b = Foo; _u ^ _u * 1_000, _ => 1 != c };
  val r_145 = a;
  val r_146 = -(pure val a = nondet b = true x_1 1_000 * ());
  val r_147 = List((a, []), def f(a, b) = _u b) iff (Foo, 1) implies Foo._1;
  val r_148 = true.f("s t") implies "s t" % true;
  val r_149 = "s t";
  val r_150 = (action c = 0x1F Set + match Foo { | A(x) => 1_000 | B => () | _ => Set }, -true iff a) -> if ((from, a)) true * from else { c } >= c - 1.f([] or 0x1F);
  val r_151 = 0x1F != from.f(iff(1, 1));
  val r_152 = x => val v: bool = x_1 "s t" == if (c) 0x1F else "s t";
  val r_153 = { nondet c = 1 () };
  val r_154 = c;
  val r_155 = ();
  val r_156 = M::n;
  val r_157 = x' = -Set or a leadsTo c and -Foo;
  val r_158 = x_1;
  val r_159 = match a { | A(x) => from | B => [] | _ => M::n };
  val r_160 = a % 0x1F;
  val r_161 = _u iff a;
  val r_162 = if (if (()) Set else c[("s t", x_1)]) x' = b and "s t".f else match (c, b) { | A(x) => ("s t") | B => x => _u | _ => f(1, a) };
  val r_163 = x' = [] ^ b iff x_1 / b;
  val r_165 = (a * 0x1F ^ match c { | A(x) => M::n | B => () | _ => 1_000 } iff pure val { a, b } = any { Foo, [] }; b + Set, 1);
  val r_166 = { a: a._12, b: from or b };
  val r_167 = "s t" % M::n;
  val r_168 = b;
  val r_169 = { { a: M::n, b: b } };
  val r_170 = { f(true, "s t") implies a.f } -> match (if (M::n) Set else true) { | A(x) => -f("s t", "s t") | B => def h(): int = from c.f(M::n[Set]) | _ => def f(a, b) = [] / from c / () };
  val r_171 = x' = match ().f(Foo) { | A(x) => "s t"._12 | B => () or true | _ => match true { | A(x) => Set | B => M::n | _ => x_1 } } - pure def g(a: (T, bool) => str, _: Set[M::T]): M::T = M::n "s t" implies and(c, a).f(()[Set] implies [].and);
  val r_172 = x_1 -> M::n;
  val r_173 = a;
  val r_174 = match List(Set, Set) { | A(x) => "s t" leadsTo from | B => 0x1F | _ => { a: a, b: "s t" } };
  val r_175 = action a = () 0x1F;
  val r_176 = action c = any { and(match Foo { | A(x) => a | B => a | _ => true }, M::n.f("s t")), def f(a, b) = true; [] >= { a: Set, b: b } } { if (x_1) c else "s t" } < match 1 { | A(x) => { ...Set, b: "s t" } | B => a / Foo | _ => () != from };
  val r_177 = Foo - Foo;
  val r_178 = 1_000 / b;
  val r_180 = { a: b >= 0x1F, b: from != "s t" }.and < ((c, Set) / ("s t"), any { or { M::n, _u }, Set(1_000, Set) });
  val r_181 = Set;
  val r_182 = { a: M::n._1, b: 1_000 or val v: { a: bool -> T, b: { a: bool, b: T }, } = a 1.f(a) };
  val r_183 = M::n != ();
  val r_184 = { a: "s t", b: (x, y) => ("s t", []) };
  val r_185 = nondet c = [] b;
  val r_186 = { ...(x_1, true), b: _u.and } - ((x, y)) => M::n >= Set;
  val r_187 = any { (M::n, "s t"), _u } and 1;
  val r_188 = 0x1F % a;
  val r_189 = iff(0x1F + (), Set).f({ a: val (a, _, c) = 1; b, b: "s t" });
  val r_190 = (b);
  val r_191 = (x) => c and "s t";
  val r_192 = (c, true) iff nondet a = 1 M::n;
  val r_193 = f(-(M::n, Set), "s t" + -a);
  val r_194 = iff("s t", match "s t" { | A(x) => and { true, M::n } | B => "s t" | _ => M::n != c }) leadsTo all { { a: Set, b: "s t" }, -Set }._1;
  val r_195 = match { ...a / _u, b: match 0x1F { | A(x) => from | B => M::n | _ => b } } { | A(x) => Set iff b[[] implies 1] | B => _u.f(1).f(def f(a, b) = []; 1_000) | _ => c -> -b };
  val r_196 = any { (true), { a: [], b: _u } } implies -M::n and 1_000;
  val r_197 = _u[from] -> or { ()._1 iff (M::n, b), or { Set + a, b >= x_1 } };
  val r_198 = M::n;
  val r_199 = action b = _u ([] != _u, x_1)[iff(Set, c) or Set.f(M::n)];
}
