import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast
namespace CollectiveLeaf
open ReplayFast

def rootDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def prevDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x33c0ce03200c503100c302f80bb02e80b302b80ad029c0a202840a0026809502500930248091024008d022c08a0224088021c086021008101a8062017c05d0170055015004f013404a0124048011c0460114044010c03f00f803c00ec02f00b002b00a4024006c01a00640180058014 else 0x6501930648191063c18d063018b0614184060818105d816f05b816c05a81640578157053414c0514144050c142050414004fc13e04f413804c413004bc12e04b412c049c126048c122043410c042c10a04241080414104040c10103fc0e803740db03680d903600d703540d403480d1) else (if page < 3 then 0x98025f096423c08e023508d023308bc2190860211082c208080820007f41fc07ec1f907dc1f607d41f407c81f107c01ef07b81ed07b01eb07a81e8079c1e5078c1e207801dd074c1ca07201c707181c507081c006fc1be06f41b906e01b006b01a506901a3068819a0664198065c196 else (if page < 4 then 0xbe42f30ba42e80b5c2d60b542d40b4c2d20b442cf0b382cc0b202c70b142c40afc2be0af02bb0ad82b50ad02b20ac42b00ab82ac0aac2aa0aa02a70a982a50a902a30a882a10a8029f0a7829d0a602970a5828b0a202860a1028009e027109c026e09b026b09a426509902630988261 else 0xed83b40ecc3b20ec43b00eb83ad0eb03ab0ea83a90e7839d0e643980e5038a0e243880e1c3860ddc3760dd43710db836c0dac3690d9c3650d8c3620d843600d7c35e0d4034f0d3834d0cf43350ccc3320cc43300cbc32e0ca03270c943240c5c3160c543140c4c3000bf82fc0bec2fa))) else (if page < 7 then (if page < 6 then 0x1188458114444f113044a1120445110844010f843b10e843910e043710d843510cc43110c042f10b442c10ac420107841b1064416103040a10244080ff03fa0fe03f70fd83f40fc83f10fc03ee0fa43de0f743dc0f603d50f483cc0f2c3c90f203c70f183c40f003bc0ee83b90ee03b7 else 0x147451b14645171458515144c512143c50e143450c142c50a1424507141850514104fc13b84ed13ac4ea13a44e8139c4e413884dc13404cb13284c213044c012fc4be12f44bb12e84b912d84b512d04b312c84af12b04ab12984941238488120c47d11f047b11e847911e047611c846d) else (if page < 8 then 0x18b862b18a4628189861f17dc5f617d45f417cc5f217bc5ee17b45b616d45b416cc5b216c45ad16ac5a916a059616545931648591164058f163858d162c5861614581160057f15ec57915dc57615b456c15ac56a1544550153854d150053e14f053a14e052b14a852914a0522148051f else (if page < 9 then 0x1ad86b41acc6b21ac46aa1aa06a71a906a31a8869a1a586941a4c6921a446891a206861a1068319f067719d467319c867019bc66c19ac668199c6651990662197c65e197465c196c65a1964658195c6561954654194c6521944650193c64e193464c192c648191c63c18cc63218c462f else 0x1dec7791d907631d887611d8075f1d7074f1cc472a1ca47281c987251c907231c8071f1c7871a1c607161c507131c487111c2c7091c207061c147041c087011c006f51bc86f11bc06ee1bb46eb1ba06e61b946e41b8c6e21b846d71b586cf1b346cc1b2c6ca1b146c11af86bb1ae46b7)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x205080f20388041ff47fc1fe87f91fe07f71fd47f31fc87f11fc07ef1fb87ed1fb07eb1fa87e91f707db1f647d81f5c7d61f507d31f487d01f347cb1f287c81f1c7c61f147c41f0c7c21ef87bc1ee87b91ecc7a21e687961e547941e487901e3c78a1e247851e107831e087801dfc77e else 0x247491c246c91a2464918245c916244890023ec8fa23e48f823c48e623948e323888e023748db23688be22f08bb225c891223c88c2224888221088121d087121bc8622184860217c850212084620e083720d883520d082b20a882920a08272098825208c8222084820207c81d206c817) else (if page < 13 then 0x27749db27649d8275c9d427209c526e09b626d49b026b89ad26b09ab26a89a5268099f267899d267099b2668998265c9962654994264c98325f897c25cc97225c096f25b896d25b096b25a8964257095b256895925589552550951253c94e2534941250093d24bc92d24b092b24a891e else (if page < 14 then 0x29c8a7129c0a6f29b8a6c29aca6a29a4a68299ca662990a632988a602970a5b2968a582918a45290ca422904a3f28f4a3c28eca3928e0a3628cca3228c4a3028bca2e28b0a2928a0a272880a1e2858a15284ca112840a0f2838a0d2830a0728189fa27cc9ee27b49ec27ac9e927889df else 0x2ef0ba32e84b9f2e64b952e4cb912e3cb8b2e24b852e04b7f2ddcb732dc4b6f2db4b672d80b5c2d54b512d3cb4b2d1cb432d04b3f2ad4ab32ab4aa92a9caa52a8caa12a7ca9d2a64a952a4ca912a3ca8e2a34a8c2a28a892a1ca862a14a842a0ca8029fca7e29f0a7929e0a7729d0a73))) else (if page < 17 then (if page < 16 then 0x43c90e743890d9433d0c643050ba42cd0ad42a50a64294c9f3274c9b322cc89321cc7531ccc7131acc673194c63317cc5d3164c553134c49311cc45310cc4130ecc3730d4c3330c4c2f30a0c243088c13303cc0d3024c073014c032ff4bf92fdcbf52fccbf12f44bcf2f24bc52f0cbbf else 0x4fa13e74f993e54f913a84e9139c4e4d38a4df53714d913564d2533f4ce53304ca93224c793144c192f84b9d2d64b192b94ad12a74a8d2984a3528549d126449612504909239488521148011f047851d3471d1ba46bd1a7466518b45f917545b115f456114d4505131449111744290fe) else (if page < 18 then 0x5161455512d449511d442510544050fd43450c943050b54285099424508d4225085420507d41e507541c5069419505d414504d4125045410503d40e503540c502d40a5025408501d406501540450013ff4ff93fd4ff13fb4fe93f94fd13f34fc93f14fc13ef4fb93ed4fb13eb4fa93e9 else (if page < 19 then 0x542d50554014f853dd4f253c54f053bd4ee53b54ec53a14e753994e553914df53714da53654d253214c653154c453094c152fd4ba52e14b252c54b052b94ad52b14a752994a552914a1527d49c5255491523148b52254875211482520548051fd47e51e147551d1464518d4615179459 else 0x58b962b58a9623588961c5865614584560758115f957d55f257bd5ee57b55ec57ad5e357855e057755d857395cd572d5c857015b756c95af56b15a9567d59a5665590562158755f957d55d955a5559555555154e553154a5525542550153754b95285495523548551d5471513544550f))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x5dd97745dbd76b5da57635d5974f5d1d73e5ce17335cc972d5cb17295c7d71a5c0d6fd5bd96ea5b916da5b616d55b256bd5ac16a85a9d6a25a856a05a656925a4168e5a2d68a5a196825a0568059fd67b59e967959dd67459b96695999664597965c59616575955651594164f58f9633 else 0x621588361fd87e61dd87261b186a61758576159852613584c612984360f183b60e983960d583060b98286095824608581c606581560518136045808601d8045fed7f75fcd7f15fb17e95f957e45f3d7b65ed57b05ebd7ae5eb57a85e9d7a25e8579c5e6d78e5e0d7825df977d5de5778) else (if page < 23 then 0x66b59aa66a59a7669999e6661992664198f663998c662d98966219876615983660998165fd97e65e997865dd97665d197265999646571959655194d652593664c992f64a9925648d92264599146441909641d90463f18fa638d8e063698d163418ce63298b362c98a4628d89f6241889 else (if page < 24 then 0x6be9af36bc1aec6b95ae46b81ad56b41acf6b39acd6b2dabf6af1aa86a9daa56a7da9e6a71a9b6a65a976a59a956a49a886a09a7569b5a696999a606971a586929a4268e5a3768b5a256885a1f6875a1c686da166845a106839a0d67e59ed67619d767559cc67219c566e99b966dd9ae else 0x7249c8871f1c7b71ddc6a7149c4d711dc3b70b1c267085c1b7059c067005bfc6fe5bf46fc5be36f89be16f79bd56f39bc46ef9bb86eddbaf6e91ba06e75b976e31b876e0db766dc9b6e6da5b636d71b596d5db516d31b4a6d25b416d01b366cb5b2c6c95b1c6c61b166c51b0f6c39afc))) else (if page < 27 then (if page < 26 then 0x78f1e3a78c1e287885e187859e0e7815e047805e0077b9de7778ddd176d9db276adda87675d9b7661d947649d8f7625d8175e9d7975ddd7675c9d7075bdd6c7585d5a7531d2e7481d1e7475d177459d117435d0873f9cf373bdcec73a9ce27379cd87329cc9731dcc072d1cb072b5c94 else 0x7df5f6b7d9df667d71f537d39f4d7d11f3e7cedf387cc9f2f7cb1f287c69f147c3df0d7c21ef47badee77b91edc7b69ed87b5decf7b35ecc7b2dec97b15ec47ae1eb67ad5eb37ac9ea97aa1ea67a95ea47a8dea27a85e8e7a31e897a21e867a09e817a01e7f79e1e7579cde5f7919e3e) else (if page < 28 then 0x8212082820607781c206e81b206981a20678196063818a061818205b816a0568156050813e04e813604c812a044810a04080fe03e80be02e80a2023808a01e805e00d801dff97f85fdd7f71fdb7f65fd87f59fd27f45fca7f25fc37f01fbe7ef1fb67ea9fa47e89f9a7e5df967e01f7f else (if page < 29 then 0x83fa0fd83f20fb83ea0f983de0f683d60f283b60e9839e0e4838e0e283860df83720db83660d8835e0d683520d283420cf833a0cc832e0ca831e0c583120c3830a0c183020bd82f20b782d60b482c60b082be0ae82b60ac82ae0a982a20a1827e09d82660988252090823a08c822e085 else 0x8586160857615c856a15985621578556154854614e853614c8522147851a1458512143850a141850213f84fa13d84f213b84ea13784da13584d213384ca13184c212f84b212b84aa12984a2126849611f847211b8462117845a1158452111844210e843210b8426108840e10284020ff)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x8b322c08afa2ba8ae22b78ada2ad8ab22a78a9a2a58a922a28a8229e8a7629c89f627a89d226b899e259894a251894224b88e6233889e222882a20588061fb87ba1e3874a1d0872e1c886fa1bd86c61b086a219e86721958652190863618385f617b85de17285a6168859a165858e162 else 0x907e41e907641b906a419905a414904e412903640790163fd8fc63e58f8a3e18f5a3d08f1a3bd8e9e3a58e8e3998e5a3948e4a38d8e3238b8e0637c8de63778dd63728dc636d8da23668d863608d763538d2e34a8d263488d1e3408cf633c8cd232f8cb63218c763198c423008bfa2ce) else (if page < 33 then 0x934e4cd93324cb932a4c7930a4c092fe4be92f24ba92e64b3929a4a592924a3928a49e926e48491f647a91e647891da47491c647091be46d91b2468919a465918a45e9166457915a4559152453914244f913a44b912a449911244290fe43a90d643490ca42c90ae4299096423908a421 else (if page < 34 then 0x9692594964e592962e58a962657c95ea57995de57495c256e95aa565958a55c956e5599562556954a550953e53f94fa53c94ee53a94da52d94a25259482516944e512943a508940a4ff93fa4fd93e24f593ce4f193c24ef93ba4ed93ae4ea93a24e593924e093724db936a4d693564d4 else 0x9b166c39b0a6c09ad66b29ac26af9a8a69d9a6e68d9a2a68799da67199b666c99a2667999265e996e650993263c98d66329896623987e61a984a60c982a608981a60598065fd97ea5f997de5f597ca5ea977a5d997625d7975a5d597465ca97265c3970a5bf96ce5b296c25a9969e5a5))) else (if page < 37 then (if page < 36 then 0x9eee7b89ed67ae9eb67ac9e9a7a59e9279f9e7a7999e5e7939e227809dfa7759d9a7659d867539d467489d1e7419c967249c8e7219c7e71d9c667179c567139c467109c3a7099c227039c0a7019bf26f99bde6ee9bb26ea9ba66e79b9a6e59b8e6df9b4e6d29b426cf9b326cb9b2a6c6 else 0xa182856a15284ca12e84aa126847a10e842a0fe839a0e2837a0d6834a0ca830a0ae82aa0a6827a09a823a08a81ba056813a03e804a0027fa9fe67f89fca7ec9fae7e79f967e49f8e7e09f767dc9f6a7d89f5a7d49f4e7d29f467d09f3e7ce9f2a7c99f227c79f1a7c59f0e7bf9ef67bc) else (if page < 38 then 0xa3628d7a35a8d5a3528d3a34a8d1a33e8cea3368cca32e8caa3268c8a3128c3a3028bea2f68bca2e28b7a2da8b5a2d28b3a2ca8b0a2be8aea2b68aca2ae8aaa2a68a8a29a8a3a2868a0a27a899a262896a252890a23e88ca22e889a222883a206880a1f687aa1da874a1ce86fa1ba861 else (if page < 39 then 0xa4d6934a4ce932a4c6930a4be92ea4b692ca48e921a48291fa47a91ba46a919a45a915a452913a44a911a44290fa43290ba422907a41a905a40a901a4028ffa3fa8fda3ee8faa3e28f3a3ca8f1a3c28efa3ba8eda3ae8e9a3a28e7a39a8e5a3928e3a38a8e1a3828dfa37a8dda36e8d9 else 0x29a7a63a963a506940a4fe93ea4f693ca4ee93aa4e6938a4de936))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2511 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
noncomputable def s0 : Store4 := build4 6 seedValue

theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 15, refAt (2496+i.val)<10664 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2511) : refAt i<10664 := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := inPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := inPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := inPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases he3_4 : i<256
            · have h := inPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := inPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases he13_14 : i<896
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := inPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
          · have h := inPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases he18_19 : i<1216
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := inPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases he23_24 : i<1536
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := inPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases he28_29 : i<1856
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := inPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
          · have h := inPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5610, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2511) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5610, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128715198765541169 125897614121570778 249178405666361126 253830361857861326) (.w4 277042040361127434 97046158388406059 162202500424994638 161780652932795642)) (.seq (.w4 103661567893507170 162766287719434690 113788220098545838 237920192310485930) (.w4 122381912908303926 352625523362172798 352171108143141334 774066958042798))) (.seq (.seq (.w4 11612034644377614 10766420017611094 185566147351616342 140676944378530670) (.w4 124068026793535238 352487727739119318 103093373566914058 64249972897942458)) (.seq (.w4 64115729327525026 249179629627444382 337563124394305230 160659756763257902) (.w4 244817152751014414 321233671624131846 113647482559204658 160659756656430242)))) (.seq (.seq (.seq (.w4 249183653920838158 122382007284737742 11653773449301886 224128580042690369) (.w4 113935481712346918 231161816418812770 351783009535328274 4300630538264014)) (.seq (.w4 122371600614493710 9641074479140770 160516064158621378 125897614121570778) (.w4 352487727739119318 139551886487652802 352621636338787706 109427209307072299))) (.seq (.seq (.w4 110838243284291098 205550728945011810 127582005735001098 237920192310485930) (.w4 122381912908303926 352625523362172798 294609475405812182 128424463566183090)) (.seq (.w4 312652009020915730 123500120395422550 31886878830961934 351496170287072518) (.seq (.w4 120832937207336490 64109235314166714 111537932108498722 160656140186360426) (.w4 140249165757616646 124067842273123546 126456539888297686 165729059321744462)))))) (.seq (.seq (.seq (.seq (.w4 103658243422491234 352628542564670666 155309765057218219 127581653762249038) (.w4 26959132978810378 99435229681228158 344602657353173034 180358851764622562)) (.seq (.w4 236934329860431854 101121846105016610 64109248204048166 321238301696268366) (.w4 39055982356926798 216950933551251458 57501058965513142 160656135819559818))) (.seq (.seq (.w4 161078962574135782 259876052334613006 350229403860274630 139543902030604066) (.w4 126457570588566906 168684546577206350 128715194383010690 351637564825707427)) (.seq (.w4 162767868267401686 95353571916583414 295172429617241002 155875759921762622) (.w4 39055935106909562 346431496378617386 135329637255151918 48352172757418114)))) (.seq (.seq (.seq (.w4 235244552300731930 22739290052559462 162350779548893554 136455670217249298) (.w4 165721774975821602 101122017941590626 48626114349829302 259876052328185858)) (.seq (.w4 178529315880505870 84236336957821506 64250290622893638 351636010144435362) (.w4 87894403652324938 259319583660776362 166564649570995622 166286004833292922))) (.seq (.seq (.w4 253830361857861418 202174661303117071 160803096877664298 337563124431917574) (.w4 23855512316648494 235246686938664710 161785489152348030 346716291380383186)) (.seq (.w4 159531202363195662 126456797583843786 114914545215279710 114493032776141622) (.seq (.w4 140249663822430690 110833316999404762 84238836554601426 64250290622893638) (.w4 351636010144435362 87894403652324938 259319583660776362 166427163372883366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 139546294350451306 99541638683501946 131664015678052798 165441730299239094) (.w4 244114192387876110 162767859646009858 128568633005778646 114914729894546070)) (.seq (.w4 100982620435844402 111263372029922106 48625070894287298 320962573315276802) (.w4 125900371479827050 259310654228211406 166286004833817214 259876052511434538))) (.seq (.seq (.w4 155906915796723066 251289824216288029 216811480411088342 103093837414207822) (.w4 113789753351015226 351635735053149642 128714227862670758 166570731042309802)) (.seq (.w4 166286004833292922 350229081862514474 139551886487652802 352621636338787706) (.w4 99574017225041707 299845112656332459 128709181332069578 306319037097091403)))) (.seq (.seq (.seq (.w4 125893602770750990 249179105501712166 337563124394823242 64531618687458350) (.w4 231307214036343210 122944931628394294 275779401293564566 298574583703871122)) (.seq (.w4 140249805707611722 350235915030699226 349529156651919138 352625523362172798) (.w4 352767282883268930 231163293972340371 351498936103406910 162485723214849806))) (.seq (.seq (.w4 349529156651913682 337563124394305318 52989267741613102 11762100817166350) (.w4 31886616953952330 153055804719826182 113617281508118850 180362145887489390)) (.seq (.w4 351495444465521342 275357193195954506 160797479007490518 140677854963764730) (.seq (.w4 249179105748392258 136455751825296906 259876052508813026 337563124605855526) (.w4 347977414133521454 205980041130353830 162205871657517058 227506443002646042)))))) (.seq (.seq (.seq (.seq (.w4 337566796607989546 136455670218952134 128011502641161954 249186484276891146) (.w4 64390876953421518 351497029287877034 87895460039436046 126181919676636074)) (.seq (.w4 34696088108336078 139551907857508138 247462425481651578 290416001345194518) (.w4 128284525005442718 217374550582695710 115055175323163798 64108337653156362))) (.seq (.seq (.w4 114493415023119162 237920127925033550 122381981723593602 34695886259294114) (.w4 352762365032989646 128003428194651214 161078962572956126 140249165757747690)) (.seq (.w4 349529156884438234 352660707746058022 327435827877979709 160796555460805782) (.seq (.w4 349813329028255634 140396401706209062 277016623726405414 12601883024884230) (.w4 124201518532729226 57782597005312982 12600663242384086 240877947558625914))))) (.seq (.seq (.seq (.w4 253820350191314198 37507453339108234 64249887040373587 134200374249200626) (.w4 123788179458294610 140249165723935898 249179509461163226 350229404068816590)) (.seq (.w4 264238497840965410 253824353098344230 166431028599628955 292391076600153702) (.w4 329681842150507974 140249200008037258 140396401694416090 344570618136962854))) (.seq (.seq (.w4 135328456059848810 53270709339104002 136455670231667122 264238498038490850) (.w4 41026354536982302 337566796607983502 199819795394400150 199922440509266689)) (.seq (.w4 11329369961734398 9641074412294926 166569429828702550 55245561159951310) (.seq (.w4 124064998718768518 352487727739119318 41026354536976698 337566796607983502) (.w4 199819795394400150 0 0 0))))))))
def a0 : List (Nat × Nat) := [(426,1109271653573446052925511295040),(1616,176607859249015346162708892267138294097035921071513605),(2505,1085477471224553501),(2342,1135017067125628957),(1419,1317229864395804650198930792460)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 634815720661685 337566796607985198 253824336217056982 134195508187797039) (.w4 295205929217101730 140246403981841210 337563124362058970 128430239394536494)) (.seq (.w4 127579093734466518 55248185384960634 243686980460938670 100700900697250610) (.w4 277043715224965758 157138175312340278 162345599967628726 349806869270958606))) (.seq (.seq (.w4 264245391458897702 249185784182804038 155173833492342478 41026354536976690) (.w4 337566796607983502 352379232771575702 180358194593075885 89441184454346538)) (.seq (.w4 242427318118844198 162345599967498710 95360336504098246 329685252630712190) (.w4 249186484419760826 199777824773580494 328523881584731934 101687970121978886)))) (.seq (.seq (.seq (.w4 162345599967627558 95360336504098246 251857481699757950 352625841032471706) (.w4 199777824971103146 180365117050955550 124065003134985174 168681565964013050)) (.seq (.w4 64389911659355478 64530868176096070 249185784182806370 253830361857861326) (.w4 328597603574285182 244817158389569133 351358615200539770 64530867961138494))) (.seq (.seq (.w4 31462226854614882 140105421968840238 259876052334481926 350229404068810182) (.w4 95360409532049186 139551886487659674 312342424793326970 246507614447804390)) (.seq (.w4 253830361969921938 349813539360903983 312409786076434214 296467614693920673) (.seq (.w4 304209366213796634 493863302665794 55241141364260882 140249165767050766) (.w4 352487715041516762 352625841111764886 127589285762507930 140817549019616815)))))) (.seq (.seq (.seq (.seq (.w4 207940156638298114 159953011131618546 264238498038485322 135319827673714186) (.w4 352622061630328614 304212497103782950 337566796607980730 11927865388637230)) (.seq (.w4 120545341801175861 128708150499413242 120722728306676234 46658572703177253) (.w4 161218673526378402 259876052312986082 334012433177191802 140811952383131918))) (.seq (.seq (.w4 127023265017698846 49055288957408574 259876052312981882 349813694090519930) (.w4 352484785885613862 126462694576561494 312094714476734238 34693420992894034)) (.seq (.w4 24003805683584930 253824344605789958 15554453971571879 124907229208185630) (.w4 64249234196728130 34556501715786486 121818992896445798 23012265178240166)))) (.seq (.seq (.seq (.w4 65661225956605970 126735368958183870 135320617641907758 121396806305779610) (.w4 89441747006852414 259876052332513346 140396401706209062 337563124369133126)) (.seq (.w4 264239782212475894 352346968880916262 89481604323413546 137852384897734233) (.w4 239754697427321206 87751827818089914 134197062803328630 259876052405130798))) (.seq (.seq (.w4 128706557022906070 124914822524374406 160797517619731138 349529156877097974) (.w4 264237754837961838 135319827497166622 352622061630328614 97042704289864750)) (.seq (.w4 88735688728450650 247911630506626490 124907095829971282 111961579137473218) (.seq (.w4 350229403765377882 178529191267863330 114918500912140802 64250290642948626) (.w4 140527904910806386 137437151859249046 95360370829887274 352625841032469494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121812219949685674 329685312760254334 189653297331283742 41316445342473934) (.w4 207802777930894966 121106569489354034 140249874425518714 128574452683971802)) (.seq (.w4 126460697245457398 121811025683359518 351355428250389754 137437151859245738) (.w4 349529156877093526 350229404057407358 238522604692115350 55248996859969717))) (.seq (.seq (.w4 41316445234601678 259876052332777078 140396401705821562 352340161362077478) (.w4 195843707903709999 124488177523163618 350509259549246758 167412514552743754)) (.seq (.w4 135320617641908858 140255629745393562 352487727739116762 139544129662554006) (.w4 253824254403224954 116889839326923102 329685252466086390 64531555382926250)))) (.seq (.seq (.seq (.w4 264237754837961198 241053100638414630 123781299124902645 24278477640473335) (.w4 161923675341917814 283378615862891010 121248879152405294 64389361634839866)) (.seq (.w4 241015674048285154 139546118234377466 349813329028255634 126597655331671846) (.w4 264239782212475894 352346968880916262 64530713480204098 277473490123196910))) (.seq (.seq (.w4 24278477619139854 140249814267535366 136455670416088282 352622061632431842) (.w4 288487419324734510 194147766816932489 242983563670919798 219343187510234886)) (.seq (.w4 65657206080739870 34693421088311742 65093212450131874 137432886890793310) (.seq (.w4 337566796607983486 253824344804888358 264239782212475894 352346968880916262) (.w4 58203959138422314 61864303283737458 774401958806702 12877890353954822)))))) (.seq (.seq (.seq (.seq (.w4 9501204501571186 140248680336920294 352487715041516762 53410935786376718) (.w4 136455756131798946 185535581258196706 78182821045675642 162485220914562850)) (.seq (.w4 337566796628824538 102249644468935594 103133140697025414 344597700963407853) (.w4 134200374255224754 124909535545592690 352481946810648898 329685252405137302))) (.seq (.seq (.w4 161788504151102138 87752553470561774 65661784605659006 164356868810286878) (.w4 18225850666786497 24004127688303270 46658607227151986 185566473970581774)) (.seq (.w4 64952466243525150 84233965968361262 140808915858690622 349806813562867602) (.seq (.w4 140396401706209062 31458722153041422 337563124362054126 349529156631206958) (.w4 352347063384214406 84094340918710847 84551939741912102 97042516489867085))))) (.seq (.seq (.seq (.w4 210056871417423606 162343753088961838 168681565726642706 123781350577082870) (.w4 350507004768094654 164314735162625562 337563124587367302 102256452073495598)) (.seq (.w4 210096638521449814 350798908143373981 349813728308563790 89439633892772502) (.w4 9501784147955134 350229404069462998 103797615169834522 111960239035715038))) (.seq (.seq (.w4 251860487957713470 329688327759008442 337563124605852586 345165271243922478) (.w4 76493606002821626 344887753039613774 78745375750164378 84516673736476446)) (.seq (.w4 229332027217481242 121811712926885610 87752991680958026 161360446139208146) (.seq (.w4 337566796607983486 350229404068810234 251853599063219246 349529156727153818) (.w4 153062234 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2503,918844285011845149),(2219,5517310632642305400874871524925452),(1227,495220449051162679549236740125),(1725,49695828349984303231923093379840983798966826139782),(635,8670870515387027849245),(1167,39050271342585727484309546250013155357)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 352347063291157845 312334401641317246 172763734632767894 130253286393193562) (.w4 140249814265039342 136455670416088282 352622061632431842 89484610790300718)) (.seq (.w4 11479839885827741 189643772001980738 277473490978013370 130253286393193562) (.w4 84093159868668614 321240384599426854 352341239280241134 352622061550249114))) (.seq (.seq (.w4 349813715460368162 162627074944339450 337566796607983486 349848878462606382) (.w4 140671867999166869 126603883026650382 41316445319798478 139546126823654066)) (.seq (.w4 130252977442852710 140114471378816914 111543287054834734 259313119523445354) (.w4 304209366080233706 49193535540371654 6544295356728490 249179981913981094)))) (.seq (.seq (.seq (.w4 14154792850106062 337566796607983222 253829945246814094 288732850949232195) (.w4 158685613489458618 186275654628737646 124064900051178302 125186427862066894)) (.seq (.w4 500494804520846 11470790365872306 187955098234848282 337566796607980682) (.w4 5840607949164150 154460060281314350 296188085373312730 167834310341894546))) (.seq (.seq (.w4 207100950198948274 40888060753808838 140249814404634178 253824035555450074) (.w4 5840607949161086 49187934716494150 311628334710456342 288305042043633778)) (.seq (.w4 127016964203684834 139541397945516358 349807260322962346 323911605206319506) (.seq (.w4 277470076511526090 337566796607984090 345686807122742902 127863927597767042) (.w4 118575631087108210 323212440363017674 127016964116909982 349808303803665862)))))) (.seq (.seq (.seq (.seq (.w4 110835030621752806 259319489078038422 337566796607980682 32969207508831862) (.w4 10772738202337474 48629662130438454 76731748778930 259872852722647306)) (.seq (.w4 33323420754709958 288162951804553809 161219090056810214 140249874427220458) (.w4 172900237366861018 349531853939484374 64390998044905366 161782645811124662))) (.seq (.seq (.w4 33324507604651918 277013823285303913 140245338973995954 237921631323233498) (.w4 160661646280166558 140108454129111566 337563124605852586 96479642476190766)) (.seq (.w4 123646363936827050 47506163093275570 64109394242502982 259310796131338310) (.w4 200484419818299306 162627074944343758 124068026772951570 161781718182465382)))) (.seq (.seq (.seq (.w4 110841073688840642 253824336190443414 250554033224752042 180640661823753694) (.w4 140245295861540450 349808303803669722 64390998044905710 140812764250315190)) (.seq (.w4 321235273634486890 166289256120521174 139551886487654294 92922278036579706) (.w4 134201989182199674 23010598685845090 123499699506189326 11470107453887486))) (.seq (.seq (.w4 93664395757162402 64107891097275550 259318625773226882 160657961280541302) (.w4 162627092124340710 349808303803666962 259876052304331154 337563124362187254)) (.seq (.w4 140114054655708238 200526403317603374 288162951804553809 162767829613088486) (.seq (.w4 93671473802710886 161784810293103894 64109394353525210 140390607618778026) (.w4 337563124605852586 347274044531252270 42152387765543250 159249207570661398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 345732006060425598 288163797759624174 64109394353524642 166427163315479466) (.w4 162627070654616166 337566796607983486 125196671358802858 339712858621939598)) (.seq (.w4 157566207575269561 159249323689846374 208504373592528378 492604842116454) (.w4 13159365330665478 35406029231030638 113652782620280110 321242111176278282))) (.seq (.seq (.w4 139546182688640526 124070397706309522 140114845124467626 346328229349887894) (.w4 140530142452326053 5419864367762866 70547030612686 266631301430190398)) (.seq (.w4 259876052424524938 170511213237314938 140811591685677375 299422887022238930) (.w4 270854504112655030 346292503750321106 162491796468211394 138701762053607890)))) (.seq (.seq (.seq (.w4 259876052196206294 87894837268516326 349529156871720854 23855139882078078) (.w4 200523482629084738 237921021222920205 321242111176281246 140391763139435722)) (.seq (.w4 162627070630241270 337566796607983486 130263212256202182 296045598688255022) (.w4 345730692113310818 12737887350884038 48626290432999430 337566796607984442))) (.seq (.seq (.w4 253830735519223238 171180782531186190 78885821217967538 6546254048329882) (.w4 348817888600856714 46233689003462374 160515033497804814 349807260112982546)) (.seq (.w4 155027070151491986 140246163426837762 130257280933108954 139551886487652802) (.seq (.w4 163893794030691706 126457540437025750 185286544066582082 113788220066301782) (.w4 322790635936488310 138700580937601494 87896679776593622 337563124605852586)))))) (.seq (.seq (.seq (.seq (.w4 122381164559178798 87899768043671458 253830361857858778 200484411515804586) (.w4 306879719275405695 277895377150739122 14149024766562618 337566796607983222)) (.seq (.w4 114215495332371502 86907875414444650 160797500420725114 138704399165362666) (.w4 337563124606112562 264206475833318446 231588671874210218 64390491257375762))) (.seq (.seq (.w4 93804394349266730 162345599967627870 231169387631972882 114072718778241722) (.w4 162345599919262538 236232166165811730 161216702082650018 259876052312986090)) (.seq (.w4 322755143505749370 288200098929385470 140669037567610777 140249165757747718) (.seq (.w4 128852916877204698 114493032774540859 110697784965536914 170508675043892562) (.w4 124209627593909202 100136868372747714 160797479007488790 249179509298369030))))) (.seq (.seq (.seq (.w4 14154784260952882 337566796607983222 104782133201930306 64531696898608086) (.w4 301679703445150122 230180326362648142 115236564890226534 23855478891421469)) (.seq (.w4 127860409876283406 340799279380632806 328695782142189594 4015307073985738) (.w4 47078590435630610 96479845510745830 115197484747000494 139550426238226326))) (.seq (.seq (.w4 124070397706309522 349807260322962346 136451113261403766 140359667834886542) (.w4 140811329638832770 128574379668342562 249179509388808082 337563124606112562)) (.seq (.w4 161781675232533550 184827023239615018 161780313463919762 140387566763279675) (.seq (.w4 113791411370921162 162905079497689938 160516064158622078 337566796607983486) (.w4 138707461557521862 136451113261410006 347103038228863374 151751934))))))))
def a2 : List (Nat × Nat) := [(2485,109961028263965),(2301,495220449051261763689982058525),(1690,1228113596884360666673583595632),(1424,70729539807193609191940125),(1635,1053952275712729117),(1642,166236745983944921366003859),(2071,16307822583898920984689),(818,76473007631766138169335837),(2143,8633977043188433682461),(1157,603022728458297654820290485691741363134588)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 291542004394561437 140393708493801214 136451113422358978 124068026772953486) (.w4 349808303803669418 349529298618355582 348544075990865475 62984323284798574)) (.seq (.w4 337566796607981298 138707461557521862 253824344630699734 277895534964350294) (.w4 136448411908641082 125329415668436886 349529156700017114 259876052304331154))) (.seq (.seq (.w4 200484445786416506 155171561610454707 14149024602465270 337566796607983222) (.w4 24318519413120046 46662601377391577 238907515152961254 86625305193027542)) (.seq (.w4 64532057699585954 328414788327122526 229475896011590250 41307193841224370) (.w4 160797500461751638 138704399165362666 349525811116315442 259876052304331154)))) (.seq (.seq (.seq (.w4 200484445786416506 79453288299865778 214417031776116270 93804699291944746) (.w4 229479349165296222 161360450588576434 81426938622579506 348544136211271526)) (.seq (.w4 349529156756769854 56365374876588291 217088402621138598 79450506263731534) (.w4 140532122465274074 179095564355968574 113651914989833434 93522017429555542))) (.seq (.seq (.w4 172900971725523550 138699279564738430 110271728723764950 349529156756767410) (.w4 140249200008040354 115799514832248026 59467556858958153 127439494399592006)) (.seq (.w4 137861193854422938 46661922932591762 134203595527621294 45250635437509206) (.seq (.w4 332918821655481922 102248948844012794 140249831476235786 139546496187178202) (.w4 81421617179993466 348544136211271526 349529156672753206 24280612030847234)))))) (.seq (.seq (.seq (.seq (.w4 248058276818294338 96485033833991910 41170008281254586 328702456569331798) (.w4 138704399036387214 349525811116315442 259876052304331154 127583509150115194)) (.seq (.w4 93530567598511682 270852408168613666 160516064250499774 349529156884434814) (.w4 163192864047304550 113648638005645855 93803492406528830 162345591379397214))) (.seq (.seq (.w4 61999155461721654 102112136878296994 24281148888124478 161220911416545822) (.w4 337566796607983486 349807260322962346 247778970964171822 345862401268065890)) (.seq (.w4 11330851976320318 62003627728502786 126175077511660806 140812021201309414) (.w4 250171393275791950 161360450500761978 139546496313659282 349529156645889402)))) (.seq (.seq (.seq (.w4 126601117074919270 110415965364130334 64108492283122350 163046865050208862) (.w4 172900237366858246 253830361857861334 168221464231749326 87752381868610098)) (.seq (.w4 322049965568231766 264241465593764550 242706791783928494 162627122189111766) (.w4 172903608799665370 253830361857861334 64392381123864270 64109016253139558))) (.seq (.seq (.w4 93803505327082078 168259400663472347 160656835934099894 349529156721250778) (.w4 64392381151516226 64109016253139558 93803505308076638 212169826659047642)) (.seq (.w4 160656780174629302 326693370733335002 124209597397795822 230180326417960850) (.seq (.w4 212168672268455822 93803505332591650 163187967518510238 160802882054985282) (.w4 93662763597631954 180189141543620514 53419847722403946 121818889839512134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 161218716470941726 349808303803666914 118719095973816014 223845829294753850) (.w4 160516012680221358 244956688929329622 105487710472573446 140112100445455502)) (.seq (.w4 64531456509155214 93381279987206762 200485532263974694 234019005050720126) (.w4 115230448563716709 140529184757845765 140814426365694746 76497385612053706))) (.seq (.seq (.w4 215124195477010 165868147583295050 278732182951367266 233980367269200802) (.w4 230180326291473550 336580534663580450 45111091712299826 126601301563346830)) (.seq (.w4 160656741517564194 212166898501225910 93803505332591650 163187976108706974) (.w4 349807260148632382 337563124467042750 93381279959686190 346819188224367530)))) (.seq (.seq (.seq (.w4 46655557867086486 287598056301468042 140813348346203698 222016559828373070) (.w4 123503977308035158 226386521578345606 253404322577453742 101264091159005242)) (.seq (.w4 64248628460063202 93522919372556074 160516008261388906 259876052334219738) (.w4 87760499291787110 139551886487656002 163192142294099322 96479642539498542))) (.seq (.seq (.w4 51584208870902354 72183531247642 138701719104332070 349525811116315442) (.w4 140246799121320766 155027070349286618 253824353120224162 74103787564212519)) (.seq (.w4 221032320773195882 160797500448506862 139549150513009122 200491227432559994) (.seq (.w4 140812837328457510 59885602123652142 292524383668338698 298579703344210158) (.w4 230180326206408230 277046476776083998 62004963354022202 140677421332238226)))))) (.seq (.seq (.seq (.seq (.w4 57356175738641454 46665062345409610 74244516342210542 224690125375999142) (.w4 103939632497500454 126461088238609366 162627074944340282 200483230400058162)) (.seq (.w4 136449253746088874 61996244604492174 337566796607983518 298615119831044002) (.w4 205689941692189841 169804965991619322 321940146689479382 65233954105134018))) (.seq (.seq (.w4 285211201033931074 161779746569915278 162627122189111182 172899790700220946) (.w4 200483230189561558 337563124605852586 65274756329050654 116603944879595417)) (.seq (.w4 64248632882564002 64109398533147862 163751828141316738 168683730432234022) (.seq (.w4 65241925586067750 160656135835161466 139546186983739914 249186024854196114) (.w4 200491227432560334 140389941901203854 118997018089856046 322786426959767262))))) (.seq (.seq (.seq (.w4 124068026792088022 122939176418743090 110697780879363966 213681979506760618) (.w4 64391496267532982 238769062682893842 249180630282736086 349532227632697190)) (.seq (.w4 337563124394825282 79870626176801838 113933205303923434 231591175748003058) (.w4 200203172689026250 64671420761180094 231170028578735914 238766086120868750))) (.seq (.seq (.w4 160797483265625162 349808303803666962 249181841395748286 163195419357030094) (.w4 311494533824581526 287176269056640498 175434259463868198 140669011822315326)) (.seq (.w4 337566796607986306 74072216330244002 66645946050742050 298578676886997098) (.seq (.w4 175431270010004670 160797500553367454 140249165757747682 349807260311821530) (.w4 238801313595856450 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1424,109961028960285),(1159,129206039240733),(1724,89727676889095313284498980437188812844),(818,6125718541824039765016690286706702),(719,243555248529437),(463,9298059813896709570589),(1696,76774168905257408143097885)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 238804079562788769 61015214068671585 71053826393258 154882858105374222) (.w4 235246454980415386 221031285690669182 73958282482485022 135322906956728378)) (.seq (.w4 344598581445462054 134196139417470822 161360446139208166 172903935232250386) (.w4 349529156756769214 101269520210792318 140809487365377894 253825040477785894))) (.seq (.seq (.w4 238765055513660942 340520050653304971 74111816372122 92535102831790878) (.w4 79597608964656706 321798601567178162 178392177520614278 291541484701291018)) (.seq (.w4 46656107459054398 69175535925660550 108440195540913342 160797547726311970) (.w4 251852280404577862 200482555846136506 321235273606962090 136446075462684558)))) (.seq (.seq (.seq (.w4 140811720538265998 259876052388880354 238765055513661982 349808303825949142) (.w4 349529298618355582 21608266386545655 774754153334494 13194541125271566)) (.seq (.w4 155449304242921449 13169209717627558 241157498314886586 200491218945511294) (.w4 349807260091752542 64108492232263150 35405895895032746 126597161298628390))) (.seq (.seq (.w4 140251652659679138 163192864035904730 160659129488842070 287887321232282126) (.w4 345728965356360006 35396902339412342 137431156250551907 247918670189887490)) (.seq (.w4 124915071617669514 117875006055062482 321240384599426854 140109106783783814) (.seq (.w4 124209597387318758 53417940749850762 140815143630741598 140249870130549206) (.w4 349808303803669722 249181841395748286 136455296569517774 101268368997161358)))))) (.seq (.seq (.seq (.seq (.w4 159386857301121667 186693314207622378 8938318751401646 212250841776150) (.w4 278308385381089622 131660919165621410 178392383686119234 321235273593068422)) (.seq (.w4 140106160436218758 153197491420991814 165584675316502782 123782407173640662) (.w4 136452599386802622 92961030368336270 45257769218542266 138704081406201758))) (.seq (.seq (.w4 161219717221000918 337566796607982398 270857210084531246 336016489397261263) (.w4 124201222189024298 89023455969844151 321234315810639682 140113728168594310)) (.seq (.w4 259876052334481878 200483230189556530 140672099951254442 349807260219808314) (.w4 161219717405413246 259317586411850558 46383225768222226 634605052698822)))) (.seq (.seq (.seq (.w4 124201522837258246 52011433604186447 192041364636238990 155167807534203494) (.w4 59467428009942758 249597937769186662 249181841395748286 124909501144305446)) (.seq (.w4 96619122701441510 140668500768658226 349807260219808314 101265542906974078) (.w4 253830361969921938 184477107000253970 37647357592150557 160656904751619778))) (.seq (.seq (.w4 59145298027027502 101411631804785478 51583762023123430 22311176426166438) (.w4 124060454626198130 128711457647040066 92961030433607134 45257769218542266)) (.seq (.w4 138704081406201758 161219717221000918 337566796607982398 287321026615909422) (.seq (.w4 163612061263795322 160656823089963990 22068867205763546 191338793786475877) (.w4 76236921475706 22027407904146042 178390395201328446 124909501144305446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45257769218546150 138704081406201758 161219717221000918 337566796607982398) (.w4 178428714995489838 79879970036661 82692192938826146 105486250367978350)) (.seq (.w4 321240930060274146 140106160525739850 124065058971128278 230180326362651562) (.w4 128430077148860958 349526828787763794 238768358228428038 161359789185240934))) (.seq (.seq (.w4 259876052277334502 123646647637321082 178389965706564306 196509918500035786) (.w4 64248748719278366 122381775343261918 138701701923936422 249181841395754710)) (.seq (.w4 253830361857861326 163614616777070990 22870209097533335 314337195452204522) (.w4 41026565140455154 154891456506171286 123643082722577930 136449902110249934)))) (.seq (.seq (.seq (.w4 124908448814930318 45257769218546150 138704081406201758 161219717221000918) (.w4 337566796607982398 270857210084531246 293509739269757415 317574144666568346)) (.seq (.w4 50315329550751574 314337195323629694 41026565140455154 136449270744682806) (.w4 128426886023813518 349526828787763794 238768358228428038 161359789185240934))) (.seq (.seq (.w4 259876052277334502 287183110890005882 290420724914556470 100137057513311902) (.w4 217372965738846430 101122305681857686 100277842095443134 321238301540289558)) (.seq (.w4 161078962572431862 259876052334613006 230183766631451070 92961030436360734) (.seq (.w4 172900237357157050 349531853939484374 168676970172977642 217337370248679246) (.w4 79308343065120318 91271347255054146 114496782282983958 222017122675925162)))))) (.seq (.seq (.seq (.seq (.w4 322790193576087446 233273454376717502 140249822885908950 249181841395752154) (.w4 236232854433369894 238764097576439362 139551895006547814 161366197187061114)) (.seq (.w4 270857209911382502 103377094900881895 329116572988279646 126462483990775702) (.w4 65236114481417098 128854067672584086 160660108863674854 200488482949894618))) (.seq (.seq (.w4 172898953026146846 238768358228436686 337563124606111590 253823150627951082) (.w4 65242355267705319 128854067813093270 200483230235303130 96620213829049258)) (.seq (.w4 349807260219808314 161219717405413246 253827179282107198 213016718040799163) (.w4 259876056538746262 249181841395749682 238768358217295566 337563124606111590)))) (.seq (.seq (.seq (.w4 134196285525922282 59569133973871078 181346878783817378 89160293527922014) (.w4 41026564905831822 140106431084042922 233415158425258950 65235732371547882)) (.seq (.w4 233276482270861242 92961403998110982 101267909373663802 87754804218498854) (.w4 349807260158465602 161078975633234858 259876052312986090 188634086629647738))) (.seq (.seq (.w4 360779416404530 277043414473310214 293930993904453126 41026565068757930) (.w4 135323353658232330 128011412334126642 337566796607981310 108018888402377774)) (.seq (.w4 124909960699512842 230605424976400230 160937988854060750 337563124430606822) (.seq (.w4 132796319436833466 249177314654889678 220467249133557455 178251753629878282) (.w4 161219704323507078 93985204148309694 230643684704719769 0))))))))
def a4 : List (Nat × Nat) := [(93,26218518051121082085461695832583845506788912087054),(1773,699649459329615999611698477661097952534542),(83,6145810296269081956189029194121220),(1359,174241521488088289789082456625492131045390),(2483,13422977053),(2080,60451714976579802373095501),(1459,49851222363999145154238133595926306821),(667,4198966403825304247806020895088685),(1638,2329646173342254503306202450326339179598254469291524333572)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 42157146481957649 62981844977124378 140114471378816914 132796319436833466) (.w4 249177314654889678 136447875061290703 264238527824600090 337563124351307318)) (.seq (.w4 161785489163488958 207243444328900295 349248927417307586 56648499247128550) (.w4 211628106122770 24560283090884302 128008809578175402 76217280732137214))) (.seq (.seq (.w4 49900375431908082 337563124394037146 349525604952510214 203826077445328798) (.w4 69597078204913642 72279057644193594 87756676831583258 103796906403105426)) (.seq (.w4 292808620313872198 160514831484257674 264245133560713690 76213127499157046) (.w4 349525604946481022 215404946227960878 65093212298610590 103796103443842858)))) (.seq (.seq (.seq (.w4 224834990489672730 95211589007247170 344037697434226146 337563124351307198) (.w4 224871068318764734 128282695254743917 273813470284156750 179516711694571038)) (.seq (.w4 76213127610174914 15270767272726398 349525604952510214 264241495829453870) (.w4 21462979404074550 166708423472784718 306178179225559498 131666137334219546))) (.seq (.seq (.w4 54682387768352358 12878002047878190 205415214034911270 125468465167930802) (.w4 208088681124794150 116744480434889670 78323743110794446 64530112008226746)) (.seq (.w4 72270910098312746 161219704372141082 162767859677467090 259876052241681934) (.seq (.w4 344036919918529934 140673981053470154 103795897087103478 128008809730877162) (.w4 132796121872271478 289395024416155342 34552103637814390 166712009912552962)))))) (.seq (.seq (.seq (.seq (.w4 27943879893782786 290563241443524994 17099997833003442 212775006569518) (.w4 139543545546872526 132796319436833466 259876052241688270 249177314654889338)) (.seq (.w4 8975921401501942 261562750365272881 272124619399205850 104500911664338354) (.w4 90144322003864770 97046355971213830 17532170333392718 92118143011587030))) (.seq (.seq (.w4 131665398771683226 1337527998939390 138700988809937330 126033300686313166) (.w4 65516468694224118 162767859678383626 76213127499160794 24562417916514174)) (.seq (.w4 128008809669663658 349525604952510214 61151921854323758 126879009996480818) (.w4 160936129211604234 126601301563347426 24568993327024246 128008809669663658)))) (.seq (.seq (.seq (.w4 349525604952510214 87197303534099502 131660335139983142 100423347039575306) (.w4 64107886667302870 140535322401775298 293931767111024718 155023595448246402)) (.seq (.w4 52153936182186298 122096632590566074 126603869949201994 140669041728232790) (.w4 139543545671126930 253830726923789690 140107938765245839 69319434493822890))) (.seq (.seq (.w4 259876052332513078 132788146103330354 128008809522472654 253830361857853870) (.w4 328130706354505527 163300685712920118 140109106783659426 160796370767258734)) (.seq (.w4 126601301563347474 76213256463258298 349525604946481022 249150553787404194) (.seq (.w4 69315195361106574 139543545548315990 253830726923789690 140107938765244339) (.w4 69178697005467562 173883423928026930 249176472910499558 64248864705944150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 161216830954211250 259876052333040082 128008809780678406 337563124351307198) (.w4 253824078516260542 156288983249881011 167697687465363038 292811949023502922)) (.seq (.w4 239188092404565446 259876052312985486 344036919918011770 53417623129886398) (.w4 277046442591822411 49330038288228534 304948070496014590 286335172655129057))) (.seq (.seq (.w4 70478300120730 153056887088030170 126174025510199771 153761339066880918) (.w4 20900644452897034 70375207534698 304909428577469970 128008809578172670)) (.seq (.w4 337566796607981310 132796319436833450 253824224269379278 304944544295751178) (.w4 207975555902677297 49329222144041229 211744085966850 54817262467876370)))) (.seq (.seq (.seq (.w4 201891777571365135 277042285009510682 211744228843790 126595035126366210) (.w4 140246829263166806 135319827659955418 253830726923789874 201858106062603758)) (.seq (.w4 57217513632503298 152771082912337450 132796319436837106 253824353186555598) (.w4 217936095037984266 155729924399637030 73248554032154 165587995462274918))) (.seq (.seq (.w4 161078975457599170 128008809578172286 337566796607981310 132796319436833450) (.w4 165616698686645966 126172217107489385 253824357481521654 166677706911976930)) (.seq (.w4 20764751684502570 299146866795939418 183033761652347118 52152544645944670) (.seq (.w4 62983932557856270 76213127610175378 135319827659951998 308850417552795186) (.w4 140670845626421030 304950699192946366 65093212415526813 87756676677175082)))))) (.seq (.seq (.seq (.seq (.w4 65516468651760554 160513220867727946 140671026130003506 337563124351307198) (.w4 122094068588547774 116044412543933486 215405896630602510 115337105519613934)) (.seq (.w4 64670836624788274 72411639245637418 87756676845602822 304912705818790546) (.w4 161078962539405898 264245133586272746 139543545560108598 140818523774461306))) (.seq (.seq (.w4 69350512894872974 139543545733782157 253830726923789690 293086414594548819) (.w4 277051240127989222 293931766998569306 154886336879730818 259876052241682746)) (.seq (.w4 135319844656588154 52153906110604850 69317377290476458 140671026129997198) (.seq (.w4 124206139104664622 247911042164401238 292808620224220038 69317377047988654) (.w4 259876687988329870 132796319625187198 128008809696667342 192741856511167887))))) (.seq (.seq (.seq (.w4 127017337767269178 95215913883078502 64535742717823594 46664882253014450) (.w4 161360450434310098 128008809578172286 135319857541351166 41317119507244594)) (.seq (.w4 259876052296732278 253824357481391482 339531198786479579 349525604899038682) (.w4 140249200024555062 122093746454863066 175545238100974638 339116833110954422))) (.seq (.seq (.w4 78436854468138 227363613924071862 93944234189719138 127161498470516170) (.w4 249177984502533990 236796130792907882 134195486602364782 160656754383857114)) (.seq (.w4 139546135444132326 140669041728232790 132796319436833478 122093746178959054) (.seq (.w4 253830361969921938 327963937989792246 139545315025554374 253830726923789690) (.w4 95216566887289559 349525604946481022 153060472389475374 158438366))))))))
def a5 : List (Nat × Nat) := [(1597,9408771832677510832273),(1477,699648462773789201078659538798172405309447),(2115,111529605474390907212341253),(2324,76774427398391612700778641),(867,1135017067126333553),(2422,76776087627889988726841457),(1205,77076658875827012160872478),(1782,62569475230943425059881107),(1208,673463561658670717739531829254)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 318951524685391065 302655992475223278 919984148387086 249183378983161502) (.w4 169667789218194866 264238892996961754 24985197061541430 349525604952510214)) (.seq (.w4 140248633151521942 126460379575164122 70582661531608539 72131834754966978) (.w4 131662241952242942 249179487672797842 286612017751457934 161078962572956126))) (.seq (.seq (.w4 344036920210034558 253824035566587582 342911561470221567 62983889594164634) (.w4 217936233478426122 140677558772371174 140246168036511526 135323070069152986)) (.seq (.w4 337563124394042930 161077961941520862 253824980459392702 186133516770387475) (.w4 64248649922317214 235385654807168810 343048072517854738 342070434884421718)))) (.seq (.seq (.seq (.w4 161219704523656998 128005004269261266 344036919918923678 130253806371278526) (.w4 337566796607982990 316734013902265390 128005004236753618 132796319436833478)) (.seq (.w4 122093746178959054 154891907656126354 340940841229160758 337103057283649438) (.w4 64248619890183090 162627122108368950 140105542225301182 140677421332238226))) (.seq (.seq (.w4 52006665139362862 75093116029307594 139546135444524774 253830726923789690) (.w4 340940291544128854 279443519728289223 155164453202239442 24982165073497998)) (.seq (.w4 140669041722723958 337566796607984090 349525604952510214 301254784004889646) (.seq (.w4 338554007621275062 264238498024594650 915556161490486 132796319436836470) (.w4 12429278034994894 277047937032323298 5840607926095306 127587387398324451)))))) (.seq (.seq (.seq (.seq (.w4 284932466367339434 48489392646193378 254525678553335078 264238497840177562) (.w4 259876052221235506 341087746369201530 42010529087819210 43278278765772802)) (.seq (.w4 279444545959952406 24989651033723194 132796319436836470 7994598568175310) (.w4 191624525289033573 311812974532693546 7956459273389290 5844769737605170))) (.seq (.seq (.w4 279444692295951870 160655817973112786 259876052312986074 132796319436842362) (.w4 62983932557862606 253824336033287626 57077966007608799 54957991350699178)) (.seq (.w4 49892296518469134 336436898070204314 127016934074555374 128005700054094302) (.w4 154885864453769882 337566796607980686 132796319436833466 140111773946029774)))) (.seq (.seq (.seq (.w4 252698177236343854 256494487057664806 336440733447030562 48769828367967638) (.w4 215038334009778 297316957412721218 166430534625853954 42019209372438962)) (.seq (.w4 95494292367937038 41029704611596030 135319844767469458 140111773946029618) (.w4 341079628976685854 349525604946481022 64249727096560686 15273868240030490))) (.seq (.seq (.w4 154319048990070366 92112692715131178 2748399239895818 166429847686545794) (.w4 155166871309324954 259876052221235506 344036919918529982 28081404798895566)) (.seq (.w4 132796229187476110 39336761517090510 337563124394558822 231689553046346798) (.seq (.w4 338546822174804774 132796121872273218 257446845760349902 62559770062686722) (.w4 137861327091731134 27937209800399290 15275775069982198 301539365385079338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 264238497824440750 28081855597054618 48626114355071094 297307946348910994) (.w4 24566622505731214 52287883517169414 132796229339257770 140114471266756302)) (.seq (.w4 49893094272244782 54536238577551110 41028884405223426 135319844767469458) (.w4 239190965748180530 139551886379263454 297350874626729338 338551276055889877))) (.seq (.seq (.w4 16677897042988534 293512050074127894 1478269936278582 633329469949298) (.w4 54537462563405826 160935248568583686 128008809578172898 135319844640720014)) (.seq (.w4 140111773946029618 341079628976685854 157566284888739710 259876052459914534) (.w4 241260763289167226 335413936649733322 335311363250523390 55249306386894378)))) (.seq (.seq (.seq (.w4 128005708534054930 135319844563652914 140111773946029618 341079628976685854) (.w4 297309359667875518 140530125428821906 253830361857852810 55276153978160894)) (.seq (.w4 335311298805835069 259876052334480938 140114836332684666 220118459980846) (.w4 230325354387537998 154886341255697022 28781423247328718 291538173261185602))) (.seq (.seq (.w4 100418158681204118 13585018187093534 243551070661714458 52287767291300506) (.w4 126598179270627226 39618000375717206 140809371075805782 49750721501136626)) (.seq (.w4 24565720576368822 49899044181970694 239184218582746406 132790079040981110) (.seq (.w4 140108896307455694 253830361969921938 136446642364908119 291548133336878950) (.w4 336435815717732786 327008800555861794 140808499312140422 71685167449842)))))) (.seq (.seq (.seq (.seq (.w4 299701999769550866 128008809578176694 155027070093560474 49900512783569278) (.w4 24561017468950930 239190966019886854 139551886379263454 337566796607980686)) (.seq (.w4 307828714812936078 225819834071877098 307867419829282286 64672520443858498) (.w4 64248873304394534 292955061528233758 128571626421293582 76213625643010714))) (.seq (.seq (.w4 349525604854864810 322789175830843262 264239541536886314 62562109887843894) (.w4 140246236489917754 132796229339258074 140530125463693006 253830361857852810)) (.seq (.w4 292911584507528958 223703434147204534 38493388839912542 49895728261038678) (.seq (.w4 249177318739616002 41035386779802254 140249165736644922 349525604946484442) (.w4 164989930710178862 8625208231399802 295905321795654018 36943867893191250))))) (.seq (.seq (.seq (.w4 211121299850410 5840788308688898 921083885987038 76070568936278014) (.w4 159249332360258474 95494249323630122 344036919918923274 286619825823351958)) (.seq (.w4 62990435113307766 264239537406676862 160803247120911926 323207873900157998) (.w4 2183340399071138 105064394205111742 286619825823351958 341084546612797190))) (.seq (.seq (.w4 160662144566626046 349525604751318358 136420186305403950 321243185073037002) (.w4 71989194595961182 339959007553849350 24985867172912834 22447683400175366)) (.seq (.w4 126594562746817354 130261575917444870 139543142019832410 128008809609897338) (.seq (.w4 160800326745001662 323205551252079703 191478040993406530 301957360221101762) (.w4 294639650765480134 36406358 0 0))))))))
def a6 : List (Nat × Nat) := [(1208,45197037963593842850951494566445907974),(1855,5517323028061076333277820362285087),(2250,125435351862875212374761616),(447,138551888076913),(2140,737777535528057532565870685846516980252697),(199,61662596272682678434537565),(306,10749994038856796062220540397092936),(1636,505113691983282919768546738221),(2187,579392814792502302995458138119),(2423,918844285012287519),(1172,807234832369042925229879951432),(2102,900800747162918943),(277,19316038187032841154118979981244712401905452077126554145355213181664203438620968725249972571001155623779936878596)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126602409794536533 105064394201042502 41316952005870278 130261292415782802) (.w4 139543142019832410 128008809609897338 253824967574490814 42011284894720218)) (.seq (.w4 6122232416667002 37091077723062298 159104110835335378 157564073012166946) (.w4 7427693131403642 62562046565224353 124204757231146394 135319857508191754))) (.seq (.seq (.w4 237357749370431026 160656101476345310 349525604751318358 295901984470667738) (.w4 253830361969921938 160801108110386267 56928499803986990 152917296358162922)) (.seq (.w4 46382994809749714 7530600511377790 24984763329085802 140246168039395078) (.w4 237357749370428634 337563124338992606 132789726782099926 7572386122376910)))) (.seq (.seq (.seq (.w4 922449524362909 190211906107284394 70547228533982 24982165022900438) (.w4 160662252031905398 259876052312986074 132796319436842362 128008809696667342)) (.seq (.w4 97183398924093182 161219704426931734 132796121872273890 62983932557862606) (.w4 343090558529375974 70442302184949705 136450301461464862 152911309137977050))) (.seq (.seq (.w4 160797500480884146 75093949211152866 139551886379257574 7568413364266362) (.w4 7534190995119809 123789090121785442 223677523742891054 277050948074013766)) (.seq (.w4 155167812032732226 239187637331886878 160662312061704794 126601301563347418) (.seq (.w4 75085372154649942 349525604949757670 5848352054644606 74073573348803678) (.w4 15276174637468982 154742777578590114 277041829806153874 28081864177031570)))))) (.seq (.seq (.seq (.seq (.w4 239185395257383850 160797500480625242 344036920137682834 62983932557856270) (.w4 132796229241473110 253830361857861326 73929799309918798 199216146095869294)) (.seq (.w4 140812145723116242 161078975365973766 128008809702297490 134195486570515098) (.w4 139551886379263454 293338190940939642 292562785097549238 190636605345566617))) (.seq (.seq (.w4 292526745900615666 160937176964600738 259876052334219750 264238498030620422) (.w4 75085372124368438 349525604949757670 176879584778456958 140113483413134361)) (.seq (.w4 264238497968231330 75085372124368438 349525604949757670 193451424032296830) (.w4 338688928853760862 123645118658841290 153056753792782222 131666000112193786)))) (.seq (.seq (.seq (.w4 343055060428325278 161078975457333726 264242565174858258 134195486570516022) (.w4 139551886379263454 54535955215230330 130259789065659927 160797483189601422)) (.seq (.w4 337566796607983486 264242380686167742 327110369015172662 249179698252421366) (.w4 135319844548706986 253830726923789874 192987031571995990 100275926653013494))) (.seq (.seq (.w4 73959510843008406 161217758747887674 95500885022675426 24569160716585046) (.w4 341081398342517910 62987269724117930 160796486964810198 337563124605849278)) (.seq (.w4 31321411053001774 234259810727568790 279860728415977970 52290395879712142) (.seq (.w4 66643476598954922 140249814295845466 264245133560716506 134195486570516022) (.w4 139551886379263454 24559952527304058 70124118997402190 70583043891731914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72129932084447034 123501164133812230 130258350283882910 160933496494949902) (.w4 259876052333040082 75085372124374578 349525604949757670 41314199120187262)) (.seq (.w4 277894641826366138 140809766504957422 96478522659508070 139546126821952202) (.w4 134203496867893138 22448379100866014 137819095978147842 253824357396325526))) (.seq (.seq (.w4 14575523735438311 215690493826375766 160797478972759770 168677743437352850) (.w4 343047630036470426 64673151683596602 70441090847672390 74381731912027034)) (.seq (.w4 66084181744490442 127020486014863138 180216610904024430 160938237877623378) (.w4 62984941748297046 132796229241473110 253830361857861326 14575222014971326)))) (.seq (.seq (.seq (.w4 194433137527562690 337281554895279622 186128508925055918 104500744208979914) (.w4 100277438351215510 66079345402258510 155024304135669546 140106431026890818)) (.seq (.w4 123780530342269954 160516025503912414 140249861540876762 264238498030623962) (.w4 134195486570516022 139551886379263454 24559952527304058 62603466928883066))) (.seq (.seq (.w4 118158400964208237 341643300392996430 100277644458266038 72130817103176782) (.w4 74100544684230430 160935978757067598 135327025860776422 294635965627835954)) (.seq (.w4 134195486538013074 239190965722359262 237358049895580822 139543141760437878) (.seq (.w4 128008809609897338 253824967574490814 87232527391065466 63265420382900121) (.w4 50598088542457222 38777385093505170 277050110595891278 298998419672600422)))))) (.seq (.seq (.seq (.seq (.w4 163750728560747918 294637825560351270 249176580027783570 239188096805572918) (.w4 130259788997267342 22449134825965298 41307202623569922 62990435017230422)) (.seq (.w4 160655749476453902 259876052312986074 132796319436842362 180187234578147022) (.w4 161225107378873674 124204568098836962 139543919405767594 132793884195104122))) (.seq (.seq (.w4 338088554709591758 348969256218202862 88455433579865258 162767812432564746) (.w4 349525604946481022 124208579693186966 127586610182391551 235390121738048726)) (.seq (.w4 72131431271046490 261711841524254494 160516064159142366 259876052334612954) (.seq (.w4 140389379434024638 130262847081880918 308541683593321518 15552538468484810) (.w4 115485393623121946 212024919802976358 121533888809730482 108448566423129246))))) (.seq (.seq (.seq (.w4 64107899543291906 138704399128921890 74100544693798974 103659811151091806) (.w4 168677283654210562 160656754403386394 161078962574135782 344036920047243790)) (.seq (.w4 122375066823888574 337563124526419862 253821982368009674 66082790175054411) (.w4 74108537618368962 140113951549625346 160655633324907082 259876726642905574))) (.seq (.seq (.w4 140389379228378830 253830361857858902 140674796931816011 307448811025534490) (.w4 3175048147575326 161219695766085538 138699674694259206 132790079042159574)) (.seq (.w4 5981349734328014 291678644333118838 337566796607980690 130261292177493902) (.seq (.w4 345024907365686318 122381912799906242 337563124526419862 313502076676578350) (.w4 239887115521826498 223450086 0 0))))))))
def a7 : List (Nat × Nat) := [(2078,174243349278006922978289993807113356410886),(1877,13422977137),(447,77076400553833994510295185),(2310,42373321049638414511090428359920975920),(1682,5172509682376770216168143150514223),(280,42539433971900831044616308703254388767),(1619,77076658853303516331770003),(1704,1011069588104456923953852361727877329124299163935928829798128090750980)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 318700044547463841 137431211809775602 95493287228673950 337563124397705850) (.w4 349525604952510214 270853116959333422 193978765438163882 15560273820714698)) (.seq (.w4 224691607093969890 231446345096694306 208086881354456522 89581565361722538) (.w4 78323743123114802 64530112008226618 72270910098312250 103660481111464986))) (.seq (.seq (.w4 130261292210524662 160797479006310878 349525604952510214 337563124394298954) (.w4 264238918720885434 270857210029349802 100881340972732134 155730856408056541)) (.seq (.w4 20759584873059402 253827080682274818 188488259600719378 75314686266810) (.w4 140104803226425898 160798157605509218 139543919206534630 270857209913877882)))) (.seq (.seq (.seq (.w4 17522871960801174 344036920023646642 249183469432147646 339247717848880367) (.w4 91131730645030026 15275770607898270 140671313678893554 95493287228673526)) (.seq (.w4 239613865521516030 100842187912717902 259312226268552106 140252133553544722) (.w4 132796319436840154 140389379225102030 253830361857858902 187392247073380939))) (.seq (.seq (.w4 208362661267570706 55381505220739810 342488966568543994 259876052275497506) (.w4 71850282655092630 270851622185926682 15273846519828198 131670419529990938)) (.seq (.w4 132796121872271474 89828733352355534 64249070847465458 294637825459816734) (.seq (.w4 160660237587519114 161078962572300774 137401169687548394 300832576934447878) (.w4 34974320399159142 25544998791225918 124345391655748222 76213324940380154)))))) (.seq (.seq (.seq (.seq (.w4 236793115647876626 337563124605849278 277007342297750574 5563883173387014) (.w4 8797216397530598 249176502669738150 4014813263761298 131659948343627494)) (.seq (.w4 236793150003939442 344036920210034558 25586784807620286 197251426271957321) (.w4 914971923645462 126742936789619907 203584613078470542 138699580191343806))) (.seq (.seq (.w4 308427273062256462 100138560692224002 111535239140025934 4011046587669706) (.w4 71850462920249062 124343896757569622 135327025841379914 125196662567020082)) (.seq (.w4 139549283636153750 137824413064570234 140536524773065698 41869684412716674) (.w4 17240872752316434 264238892964315602 159108599075508674 40888108100682794)))) (.seq (.seq (.seq (.w4 344036919896506510 140248684895342270 17424010471873754 34555260567883621) (.w4 176424584335000546 161078962572300774 349525604952510954 277011946387217454)) (.seq (.w4 176419520619680014 75085642743349742 12741598301589374 914946183725214) (.w4 349525604952510214 337566796607983038 120966067059661870 94371304368835166))) (.seq (.seq (.w4 21885252933717862 2189885867106078 111534990171511722 126735356201997350) (.w4 161219704211308686 125193926679794154 264238918730976842 159249216474779518)) (.seq (.w4 236795555194802602 918571148182142 349525604952510214 266628384193748014) (.seq (.w4 126594618741032222 221456135356489926 16403409989869250 352060625191402) (.w4 6263005063086094 123919386664173738 135329396774735762 253830726923789874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155308686894502214 39900222778053034 325178061057524906 325216897308499474) (.w4 245525003081029813 211116989415914 159952903607746734 90537583256998330)) (.seq (.w4 70160380347878398 124623524955884062 5564347048201650 161078966719807990) (.w4 76072389996384746 132796121872273054 71955806770636494 223426202427133294))) (.seq (.seq (.w4 18792266608085626 277046807707452014 227931966881074610 76078536219497510) (.w4 160937095392988830 337563124430606822 349525604952510214 155589221241003350)) (.seq (.w4 155026619211518382 53832774579591754 332211895806362667 227934891735850538) (.w4 62984121542581450 37510515709905362 349525604946481022 155593039596425110)))) (.seq (.seq (.seq (.w4 34559528470420042 181491520599560038 62984121542581450 337563124430080466) (.w4 264238918942527166 155589221241003054 22454855823331758 271730050366637562)) (.seq (.w4 137862259119430697 17530177513785134 249179955892258886 227931013247079426) (.w4 259314360780000354 130262469261722014 160934462658911786 140249165756174822))) (.seq (.seq (.w4 344036920210037978 264238918942527166 159108590461062630 253827286675689358) (.w4 62946485615788670 230039399834001566 337566611943530202 93950783154792142)) (.seq (.w4 270857210029349802 62990104304750494 132796121872271478 140112233589581518) (.seq (.w4 222543076769861942 227932274829918270 345023266954257434 270849796945022454) (.w4 75087468104450074 249178405643028594 277043667946636330 70886307076930)))))) (.seq (.seq (.seq (.seq (.w4 159530218964321786 155590174751527354 132796319436839498 140389379225102030) (.w4 253830361857858902 27660974829115979 76075280515403230 87893943986101910)) (.seq (.w4 162767812433220062 349525604952510214 111544761130618262 270857209913609738) (.w4 218537881263345558 11751599617418573 218502555139637902 15555313078701970))) (.seq (.seq (.w4 342625538128023302 97042705231449958 286620676421783230 139544194094145042) (.w4 253827286648825210 131660764491585603 349525604952510214 70123298844249718)) (.seq (.w4 64248649922319530 92114891661444906 161219704522871754 123929857694437842) (.seq (.w4 132796121872271474 239862244628178638 27657238208387686 157701095508082690) (.w4 342628578847953270 160937292930293714 128715099775898086 97042705258974614))))) (.seq (.seq (.seq (.w4 259312226146258790 236793798547676690 264238918931386238 26816067576896558) (.w4 64256995094888882 235669870112607394 155449282630459430 140396143808025050)) (.seq (.w4 97042705258978646 17532483975186550 259312226265668522 138699769164013074) (.w4 337563124500859578 199077928805702702 36944228613693478 17532170339942406))) (.seq (.seq (.w4 259312226265668522 125188944516292114 15555342992215782 139548446077161294) (.w4 132796319436842362 11717524644636366 140108905073419598 259876052402504730)) (.seq (.w4 339248417908261242 111541320963916274 96620518698458314 126174132700384742) (.seq (.w4 236793785666175418 344036920210034558 235707854922124990 137433058714520333) (.w4 131665398767878578 259876052402504066 219516310 0))))))))
def a8 : List (Nat × Nat) := [(1328,47135122856575967596307614229168167226978448056334),(1907,82512913647199954160394257),(266,742796666339456884927222652939),(1682,9408740301980815458351),(2416,61964827799640081475698776),(792,9408740278341114134575),(1674,64161497327148728370368060438511547226585389245869367732477035351369786412794108782567440)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 345020278543161897 78432676022738 23010598674825854 224835741903562154) (.w4 138705060680240226 97464806053972666 97042705155952130 135329396662671946)) (.seq (.w4 253830726923789874 187119327794069547 211744036557110 249176258172486274) (.w4 15559406044387574 134197402196450834 126174132665780922 135329396662671946))) (.seq (.seq (.w4 253830726923789874 153621760177442278 187399458326912706 20899922930500066) (.w4 22447635835715586 159952903623213710 124205689082679738 140668582102729083)) (.seq (.w4 130253810560475102 158967827249044506 285635741426851794 12745798680249510) (.w4 70379537106094 192881245350592518 94369543421236466 17522356447813314)))) (.seq (.seq (.seq (.w4 160797500480623070 132796319436836734 159671557623457486 140246331072385462) (.w4 140808937598164186 103657908474288714 155026619315592394 165761323130097558)) (.seq (.w4 140671352391010925 130254871505215526 139541857790526506 140396311309395322) (.w4 159671540443585878 253824791285797290 287036987511964243 10066705448243046))) (.seq (.seq (.w4 336016236089909202 48771275818472082 211499257103522 277042220549734994) (.w4 13304750141810090 132796319436836734 124205689050703566 337566796607980846)) (.seq (.w4 230042651130397678 270857209913610566 264238918761385870 123222926341020718) (.seq (.w4 127860384250269134 192886253440930434 160933710958888522 344036920025616870) (.w4 46658267846611394 103657908474282990 249182919481820898 132793884195094906)))))) (.seq (.seq (.seq (.seq (.w4 259313729425319630 259876052327407122 253827286662456698 340234839061333039) (.w4 160938757746132994 140388808198263270 337563124369005910 253830726923781966)) (.seq (.w4 232994813962266055 153619660922492514 16959367715685162 277051295687311526) (.w4 46659217034777026 103657908474282990 140669011647465922 140812137184172590))) (.seq (.seq (.w4 264238918934400462 922724448016970 76213325007490718 259309228401173958) (.w4 155026619179015698 344036920210034558 340838758723555006 276628610802848897)) (.seq (.w4 152775622601670750 124343896808039894 59602908325815750 61996012524470378) (.w4 249177731249934238 46655557815566714 139546126820122130 132796121984339858)))) (.seq (.seq (.seq (.w4 125194059823916750 159249216380932002 13342623139565454 127024759496050325) (.w4 253257112498409374 249176240676870702 160801898553218410 344036920137682834)) (.seq (.w4 159812299478339490 75088318531703214 138704858706021250 337563124521834546) (.w4 161074461422064094 140109089868287678 272653018558042422 253261403233519202))) (.seq (.seq (.w4 337563124430084654 259311985863626430 253828124180680590 207096968806308895) (.w4 352900748889887102 21180994145555802 253264714569941582 159812299499835282)) (.seq (.w4 34694082389283258 277042302246260642 217936233553404390 160943619543342282) (.seq (.w4 132790735865712358 155026619213489870 211794736946222 123501353237681754) (.w4 235813334788676522 140670493405813330 160801061094754018 344036920137682834))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159251694487670246 140388807947784618 305338435646987606 259315473180725574) (.w4 134198106756288382 349525604782113146 253824791285797350 130255245174411691)) (.seq (.w4 305338435646984618 160941231614529382 264238918767022566 155026619208240614) (.w4 132786226262640726 253830361857861326 39759798765003239 43708209590371454))) (.seq (.seq (.w4 23019824263397394 162623226770817666 46515378549363310 118995746545959034) (.w4 94367430308338830 126601825463242598 134195486796223094 159249207700947322)) (.seq (.w4 161219704351035702 337566796607983486 236795121598140094 72133401296870446) (.w4 257199724976740642 160936197799746622 160797479006310870 134195486629764314)))) (.seq (.seq (.seq (.w4 139551886379261458 299953681822328186 249180016208185058 329820505350675010) (.w4 254390859314956066 344036920045801950 126598441139113446 259876052226344438)) (.seq (.w4 132794086052792406 34702092488615630 236795121483452262 62004017576778798) (.w4 236516953551740526 135324015088572962 166145671033988658 259876052226344438))) (.seq (.seq (.w4 34702457554536534 236795121483452262 134203260492910414 253830361857859090) (.w4 343472540038112415 72270897206331166 264238918859039902 134195486629760486)) (.seq (.w4 139551886379261458 249150605327017338 329828794733103554 126601636565157974) (.seq (.w4 349525604946481022 329861234552410006 168261646796135061 160653863834423978) (.w4 259876726642905574 3169297285588686 249179998855433846 139549283636152770)))))) (.seq (.seq (.seq (.seq (.w4 338370128470549882 277042280556336718 343901383741865986 180218204367031034) (.w4 3168614330206274 249179698384143506 160797500412856786 259876052312986082)) (.seq (.w4 132796319436842362 125194059823916750 259309228389633954 253824336033293470) (.w4 214140765699149258 108305780369986374 122937110397126430 162627122189111198))) (.seq (.seq (.w4 132796121872273938 253828124180686542 166431233632211642 215122115220145650) (.w4 66641436385157866 160659447353770482 349525604952510214 137856138795356046)) (.seq (.w4 180217298168253122 124205753508633802 259876052240764798 105349958107342202) (.w4 336151587693200638 180224857431280310 105767823940198382 161078975375018050)))) (.seq (.seq (.seq (.w4 140249165757616646 349525604946484442 259313119655563158 336190465853820814) (.w4 139549996790516881 253828124180686202 214844655013432778 249179492015741114)) (.seq (.w4 93523654067557370 64109098001963770 74100544919373602 219202389898371054) (.w4 213292639474356778 82404902652154542 336153460239828922 162345599967633114))) (.seq (.seq (.w4 344036920210034558 264238918942527166 329826217658486246 280252005410606990) (.w4 290834717876490858 48626681545687054 336859471198363670 112804999014583718)) (.seq (.w4 163049369016538106 162343796037980846 140396311309389694 329826217450347862) (.seq (.w4 259876052226478386 236795121305593210 253824336033290634 131662946382028871) (.w4 48628017308829682 140531787339203838 336894123308158878 0))))))))
def a9 : List (Nat × Nat) := [(1682,1148527866007650351),(2417,62569475230942324675821715),(339,24427140551040100805786390262247186443),(94,900800746357129263),(2343,900800744880734255),(22,691537848406327438639843711436200755748988),(1974,61662596218638933149745199),(2065,11155840326727357742055269717106719),(2393,80563387747521892380362926426692219555065860295488670420757370376750613066107795267387441406090217455030115106220652384294649860)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127863940327875941 161219704373709958 139546182690214370 264238918942527166) (.w4 259876052226474362 236795121305593210 70865601171364234 64531366176425990)) (.seq (.w4 253828540786745414 215089087929192998 249179955872209082 105344194267384442) (.w4 161219704337138942 140249165757616646 264238687009181446 140114235134119842))) (.seq (.seq (.w4 259875000165797302 72279367058138490 185001294663157747 62278037372208830) (.w4 15273795041167934 249180853486034842 90009314070565866 99857167231946230)) (.seq (.w4 95499063833463566 125469654979382694 84233403362256278 163755087931442978) (.w4 162767863972303398 132796319436836734 259313970059087766 35399758299735198)))) (.seq (.seq (.seq (.w4 100700492784799650 118011942474288034 105772406674230590 72279367136124122) (.w4 277890266279642922 314484765080132654 164035789839080362 109293330656595006)) (.seq (.w4 101825537832848550 168255560820263750 64531001105130454 162345599967633478) (.w4 337566796607983486 140396311309395506 168681106207481174 134197471093923018))) (.seq (.seq (.w4 342317628617334490 126737280218636242 329826217684045718 253827286662448110) (.w4 88454716401683987 126742979600779734 139545495603056358 253828124180686202)) (.seq (.w4 123497173954240219 105070914079887006 61999156529269830 48629554754952730) (.seq (.w4 332210843415675926 35395600994869234 135327025841374510 140818523774461490) (.w4 103657019214207562 249185788630474458 139543919212562882 253828124180686202)))))) (.seq (.seq (.seq (.seq (.w4 264798050472469731 208081010090253282 306599008614809602 127582302088005422) (.w4 251430540228626442 105067770149935678 160655766499167302 162767868267925978)) (.seq (.w4 13303513343397638 88597412280865270 17529043713852378 332214936717037414) (.w4 161084120920035806 277891090968153790 264238918698867626 88637179579666302))) (.seq (.seq (.w4 36804668033144189 57500362881434190 88598541797229446 217936233440805362) (.w4 87898166026899174 139546135444525534 132796121984339858 140815921031358158)) (.seq (.w4 259309228405496394 332254506165544094 36804668033144189 57500362881434190) (.w4 140249200023634822 329818710149504218 253827286662448090 114071184276816370)))) (.seq (.seq (.seq (.w4 236370817262094122 95493759643753026 160656754372447654 162767868267401702) (.w4 349525604946481022 264238918713545206 114078404304804910 72272095502208030)) (.seq (.w4 95212293378350106 138704012499033002 161219704331114546 344043091893621218) (.w4 168681106401857214 277889334118781430 264238918924180682 349633757586725934))) (.seq (.seq (.w4 72270669614615722 253121812485704794 132796319460954590 103658097395705550) (.w4 253159303398756246 94367400109870949 124211216789085210 277890030095112242)) (.seq (.w4 349525604946481022 277931420627049518 140667186402761641 271138199520222914) (.seq (.w4 256775717300539278 5840874236478822 35404259669245954 134193317554226478) (.w4 76070903942418078 259317302823422070 236795121285014686 140249165755911654))))))) (.seq (.seq (.seq (.seq (.seq (.w4 344036920210037978 264238918942527166 275500532467342382 229478747777734462) (.w4 108300841030984618 235811999023303262 160797500480621646 344037757565735402)) (.seq (.w4 87331024201518782 161782890697133950 140395611202588170 194537776876035414) (.w4 187929570280809418 194006642904073266 289004434542493946 155449304242397606))) (.seq (.seq (.w4 340664928329339142 126601434609156998 110838376437195842 918588498448166) (.w4 76213325007490718 134194619248873222 139551886379255894 259876052314162914)) (.seq (.w4 194049558174442874 277046627206370545 5567405046567242 5841123344581990) (.w4 231587091261329847 161219695921535246 349525604782379482 161787709582151574)))) (.seq (.seq (.seq (.w4 337563124409502386 64390997189303342 160797483366812938 117484537713857038) (.w4 214420467728976477 194010860693425418 132796319461085670 337563124361668302)) (.seq (.w4 136454961528639990 253828124180683338 101122305809487243 290273855120542086) (.w4 348405657866408482 162767812432564070 161782890486900274 76213144651242410))) (.seq (.seq (.w4 323487408474753018 97329939990647638 87338278199430550 139549283636154150) (.w4 225366536730649978 231163946761261798 111820901779448814 323488087057830390)) (.seq (.w4 136447660291853718 337563124526419862 290278385351236654 132788111753283702) (.seq (.w4 264238918730983118 225434018261045118 85930117366357541 115619534123242986) (.w4 231167868066007230 323490432331222522 194009597781681742 349525604952510366)))))) (.seq (.seq (.seq (.seq (.w4 337563124361661546 136454961528640186 253828124180683338 194575519927014795) (.w4 5840607926093510 46655540509343902 128427976924666110 320677426188717494)) (.seq (.w4 64249066767584562 288867167390076774 105066490330683150 194010551264939078) (.w4 130256563539738650 76211671444162554 160797479005785550 259876052334613006))) (.seq (.seq (.w4 349525604952510214 337563124361661546 126457570509262350 236794988432788354) (.w4 76111543047753622 286622291312845769 66930685177693150 126456496725496550)) (.seq (.w4 61997743525268990 140675050398879650 87329933190040218 136454961678192534) (.seq (.w4 132796121872276042 317963214133864142 61573168699479522 287324831958630402) (.w4 340664928331436358 124202257287684050 126456496930754310 138700641020615594))))) (.seq (.seq (.seq (.w4 140249204318603898 253119287073381594 264238918698338418 139548446113866818) (.w4 253830726923789690 323627811030339083 134198501797857334 240313236421283338)) (.seq (.w4 161078962572960746 103658097342752306 76076337042623566 326589405660383666) (.w4 337563124500860710 66963606384086718 64107891088497077 160797483220011070))) (.seq (.seq (.w4 111826601173263922 161788044473469362 264238918921161602 180218448167279662) (.w4 180257284334621158 66789926283713413 124204692623001414 259873814597014530)) (.seq (.w4 103663826848654898 140388309732498458 326591643337563478 253827286658388470) (.seq (.w4 323771610883592695 174167789541856750 122374216399005262 136447660313218750) (.w4 345057395781341078 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1798,62569475230950572086788243),(1682,109961028173871),(787,923347886519197843),(2290,14433756086492175748778288235916966714893955842052),(1133,212281337490690161117609076659858296338354275301795162571409522692),(1642,631425590996179236219887181870),(540,923347885579460656),(1149,1144027018716930096),(2451,5687373384072650727238663596041626766474215470)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 345060883363079757 120833663135718045 214415519940283606 122378300910017198) (.w4 95495323072006862 103655481839258234 349525604952510938 136447660291853418)) (.seq (.w4 139549283636157002 16504635063215482 165864213160330638 164457946528160546) (.w4 323770609983488026 128708107668760246 344036920047243738 125753676909055502))) (.seq (.seq (.w4 170225404782515030 115619151741520062 169524315590430058 6544316877836806) (.w4 291678631447822826 286619825823351954 140388309981400806 132796121872276822)) (.seq (.w4 130255708846761678 236794988432787306 12280886793673774 131664127309709518) (.w4 62280627207866914 50458686733624434 774444919620982 291678622863654914)))) (.seq (.seq (.seq (.w4 66783913483764882 140112100445457850 284787623028788966 103658114722630762) (.w4 136447660313218750 139549283636157002 12280886914917754 131664127309709518)) (.seq (.w4 62280627207866914 12738024789714034 5840805482790934 286613151573811298) (.w4 46658753174245850 87330775087648486 264238918837538598 140255573821034366))) (.seq (.seq (.w4 62319269257223386 78745255592925437 326873229913168934 140809757743844234) (.w4 344037744679129554 343339069471525994 236794988209965954 337563124526419862)) (.seq (.w4 62319269268360894 12456575544267617 10212704278086102 44263355435651750) (.seq (.w4 308716749805264578 12741473746882874 49187930421396858 17240542040229070) (.w4 41174616669356042 140527685834932399 227787642930003994 86767081865025490)))))) (.seq (.seq (.seq (.seq (.w4 173606076461812538 279443184454929962 341503490753365138 174166479439988458) (.w4 162345599967502238 135327025841377810 168677743221089842 134197470931264578)) (.seq (.w4 136447660084241950 139549283636157002 253830726923789690 106191887635485527) (.w4 341219996955380602 162484602201777226 326589272537108998 136447660084241950))) (.seq (.seq (.w4 122381912799910474 139549283636155222 291650157124461946 286613151573811610) (.w4 140668492063641206 160797895587990950 140108905101201298 87330775087648486)) (.seq (.w4 264238918837538598 349525604946481022 335034598812261422 70757477852494) (.w4 41174243273146534 154886341286240210 140809280998674318 343333198256343758)))) (.seq (.seq (.seq (.w4 236794988209965954 132790078969417622 337566796607989454 164598803222731822) (.w4 103374925959467990 341219996948433298 130255717368407114 343334417955494166)) (.seq (.w4 111818599682608002 162488656715785282 162627122189111762 344043091893624026) (.w4 264238918942527166 164602312221105198 78745255462115582 326867951398357826))) (.seq (.seq (.w4 162345599967498762 337563124522357262 125337400055375410 111819106488752714) (.w4 259310860502765462 163052126358150674 163046379882582555 132796121872271478)) (.seq (.w4 239153154117543630 337563124351313350 270857210142592702 247884285759393510) (.seq (.w4 341227843841361694 125331696364753434 66788002156448650 340240482360299302) (.w4 132796319436839498 134201461052876494 122378578770107438 136448407374210538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 259319205610193558 139546126829428242 132796319436842362 253828124180686542) (.w4 343304302848445930 136454961522615998 124211139479667350 135329396662674886)) (.seq (.w4 140396311309395506 236794649062612310 57491266320115143 140675059141248738) (.w4 118858064071036342 34834489098963898 163894790533090466 1060494149751342))) (.seq (.seq (.w4 41169578796976786 279444584850591634 286616802166247738 284786605121539814) (.w4 264238918721146346 249179105571054658 130253273596887734 132796319436842438)) (.seq (.w4 284825238253151950 284792158297204441 264238918766760406 326582087137430606) (.w4 340236853113458470 349525604952510214 33117186312051274 59322657556727334)))) (.seq (.seq (.seq (.w4 12737763026607810 180918043428454466 302657452664750234 140527754526138670) (.w4 128848922357993374 1059828320903070 155027070164863634 337566796607980690)) (.seq (.w4 160796856230420230 110841249777524690 264238918639754154 344036919917874982) (.w4 349525604852633066 284825238349483638 84375227543261869 259876726735046442))) (.seq (.seq (.w4 337563124369001962 136445740369382478 135329478258393766 236801490832795186) (.w4 46382473968327726 51582082868125950 501641717810550 6272054559178774)) (.seq (.w4 201051956764278970 44968202477445566 154881638298750878 337566796607980690) (.seq (.w4 160796856230420230 110841249777524690 264238918639754154 344036919917874982) (.w4 349525604852633066 1098461825142390 71285498615240733 163754452482198690)))))) (.seq (.seq (.seq (.seq (.w4 110833677728294618 264238918730976362 284789263700922238 249176451257148482) (.w4 135329478258393782 253830726923789874 78307221674570 41168290177813942)) (.seq (.w4 279444584850591634 286616802166247738 249179105739607782 136453058892333750) (.w4 125337232554001062 130263212147808842 295164273596245446 12738025056838962))) (.seq (.seq (.w4 12879303437353323 254533327796379846 2326959739444930 12736744888933602) (.w4 96339108023174446 84382090858138318 41169810855501778 343333838188515638)) (.seq (.w4 249179887207124878 340236853113979558 264238918837538282 349525604952510214) (.w4 337566796607328146 337601796317319642 156855373308302593 168960283538951726)))) (.seq (.seq (.seq (.w4 2330219593274058 113650596647476930 320111310925530910 162627306971274442) (.w4 142043569808024954 142216698828494586 127722713339203150 168963101031995454)) (.seq (.w4 39344179030725322 277041816732503586 64109394286814046 266636940711108762) (.w4 494000847524366 139542626581021878 168400318448993638 1589613711402362))) (.seq (.seq (.w4 18648827503248190 241580122992083722 76916041807241030 263817350546788822) (.w4 126176297487244490 293650725883022786 162773206913453610 174869295082016607)) (.seq (.w4 206959263411933022 42432367773418922 46092947197993878 293650725916839806) (.seq (.w4 2323339055274702 162767868261901194 166008004576353326 123780104953863698) (.w4 318567759573487138 337564004990128758 40322971950813023 55135687195959402))))))))
def a11 : List (Nat × Nat) := [(43,1373241731574607538627293692459446634109590795563883962382),(90,10425549753742228871264695258038276),(2398,1638547),(991,7139843979810819405654817085988878),(1470,10466159154809693346174967042154510),(983,85739080104169161028188175271771381774),(391,18818472859653142661932168204527755979237246509070)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193731618830616093 46519514732895770 139686271616616182 134336898401766106) (.w4 40893962283716446 266632100400533026 168400318546645622 59463072784000378)) (.seq (.w4 306006609176235522 64111833946852906 58198874945422198 157844439774471534) (.w4 266632138970304026 124061910651569174 134336228531575234 140953733757738514))) (.seq (.seq (.w4 240776959833345970 267191231920672685 24707630678475530 162772244873023018) (.w4 36662294206029130 75231933715516870 168400318546644714 337563794426892198)) (.seq (.w4 277042933598553359 61291182661895438 166286305380737130 161500582339222730) (.w4 58233913454962042 126031174590993465 262835143174069162 155590174755851690)))) (.seq (.seq (.seq (.w4 57500328653033390 61433758411982382 263821430655352842 166286412855319962) (.w4 134336228531575234 140953733757738514 182230164677529522 212868739041266857)) (.seq (.w4 141239052651662754 162767812336617074 166148656076624370 270854224939911258) (.w4 58099699954556106 293654110304930793 302102826431352750 58056062987075590))) (.seq (.seq (.w4 58200511414866238 266635222756954638 134336228531575234 140953733757738514) (.w4 58240437436485554 72552200523816057 218077048300445146 160797483271128806)) (.seq (.w4 134336228410727754 168400318546645486 318141401522873722 107315420967935614) (.seq (.w4 188942034544172738 127161412655850530 137997344487310966 98448868935274418) (.w4 134341012958808778 253825027528265638 270854371089388014 5850907402640586)))))) (.seq (.seq (.seq (.seq (.w4 124068220031143426 634618200101947 228215267016508662 166008004481058234) (.w4 127579703610642738 166286077951279634 309034641692105930 145315874235813909)) (.seq (.w4 145738078111338510 146019544498507782 146441748373901310 143629365133905910) (.w4 36385019487650614 145175162678218730 85079666500636646 25125573793745274))) (.seq (.seq (.w4 127720853482968646 55802463790892446 2041181107455698 42150892795133958) (.w4 160656754292229298 168960262028071402 263816328443138762 126172277173059782)) (.seq (.w4 142923285294812646 164737574612176858 113649449744011218 162626061455918878) (.w4 155027070311535122 277042315065234034 168400318449258810 59744284784043386)))) (.seq (.seq (.seq (.w4 46795530734084394 146723304951587014 147286272089067598 147708497455681630) (.w4 148412206356697194 149397394545643650 149960365974687898 150804812380180650)) (.seq (.w4 151508525592678598 152071492726493398 214136737993789670 160655685082481170) (.w4 166004422602723854 148979532884152842 168959888248607238 246787792298777294))) (.seq (.seq (.w4 128000923902482002 169244575767534922 177967070293200458 163329168863595366) (.w4 154890709392625194 166145335947894170 160797513372865042 155171535590593006)) (.seq (.w4 337564004990128758 204424579959786343 262549661023411114 128850949586753166) (.seq (.w4 212985328109242 188808581288099854 263817350440617582 64109394231889482) (.w4 64390650216784026 294637825411845134 155171535590596894 40751639838659190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168400318449127734 337563798747157010 75228273251422682 45673238675263342) (.w4 249181923036702062 221309749847724490 492591948562730 147994477739050162)) (.seq (.w4 127587494703074150 161219695894012086 263817350548623886 270854366703328666) (.w4 123782471489356894 155027070150450574 277042916208215174 168400318449258810))) (.seq (.seq (.w4 46905659058103674 40322731551165982 42433643377262602 270854362502078662) (.w4 155171535592821042 337564004990128758 142218979474048319 127720844893035690)) (.seq (.w4 263816328352436930 293650725916840626 162773206913453610 200066545364141367) (.w4 150986442269072714 249180329736867701 50885718353052178 158265067391483910)))) (.seq (.seq (.seq (.w4 46942152193413526 127587494703074462 161501235168874966 40748229738700106) (.w4 155171535590588482 337564004990128758 182048043998872894 107741447312575214)) (.seq (.w4 64248632786361438 113789740526013946 19357527388004018 1625144874176046) (.w4 188803221279412626 351901740368418 294361448512947586 38355855441069366))) (.seq (.seq (.w4 40752404456603714 266210519203778870 162627074944339430 168538075225854482) (.w4 166148656038878618 168400318546645622 52848127326233978 75228264771587526)) (.seq (.w4 222445713144614702 168400318546645466 208648589065168250 161219695679703114) (.seq (.w4 259317088109269458 218042818705035954 122232804457253690 182188980210831282) (.w4 270857347406434778 123788922644405450 81706644074304295 84656118362870826)))))) (.seq (.seq (.seq (.seq (.w4 218078104862400906 121956637927474302 153619665086775314 23014885165826110) (.w4 277753832082571906 137997344340115974 97463710812016514 160655942631100338)) (.seq (.w4 266635222755774938 126172277154979346 318567759573487038 259313897046479654) (.w4 249148938957689522 331374325645249610 259213570814319946 137012066038128425))) (.seq (.seq (.w4 98313014939294918 168400455883100626 265927823479514490 113650661020999598) (.w4 112383847559923486 162767889693607718 160802882075562678 259205560784818447)) (.seq (.w4 76915951624593277 153622847898717942 78041391972681934 101122082320484502) (.seq (.w4 293652551273482014 127021718826324514 320529700760653354 275216889683449594) (.w4 127298306202083010 161219695766082342 253825027529970138 263817565295940078))))) (.seq (.seq (.seq (.w4 259317088114122138 36803031760442034 134022538090450366 259317088083715274) (.w4 139795910505599666 136695974726010110 153615705254331646 337139675120994394)) (.seq (.w4 265927382119419418 113648951644064914 218216789321910054 294637825411850394) (.w4 291686899295265054 155167807667635334 161501235168874970 169241973121159874))) (.seq (.seq (.w4 166148656038878618 337564004990128758 124063873445593254 99049271032356238) (.w4 4997282503394649 131801905591158058 5842901496434598 134337710104183826)) (.seq (.w4 139687096362540562 337101622842561006 189232035079718686 161500152744052010) (.seq (.w4 123788922644405450 337425679965851078 122797214622092486 160941274568787750) (.w4 222897930103099882 0 0 0))))))))
def a12 : List (Nat × Nat) := [(1710,85740357848924006999158171855374237755),(2195,5423905766453069438993),(729,5753852266195794060443847364490183854589616142),(1051,55166531893157009906361905068183265294),(335,5423910264006255419409),(1072,1228112989986327492850638372960),(1891,10466196301778462084637232908607502),(1294,430850589433642473865385082897),(1225,10466196301777797956803038218952718),(1955,58034859520089411706683409),(1091,76170591641838608687145024),(703,10466196301777797956776100184072206),(35,5753853624832594168728118189346375740938133518),(58,479146486579168927449189458468817934221329),(1583,22016377545613443457914991550939111071351074193436)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 337564004956183881 27379189432683974 5562109364997970 31181907269980970) (.w4 222861014840320334 125749746974265158 162486333045015558 162627122189111762)) (.seq (.w4 166145671165713454 277045523285344290 140953669097166310 136586469040390378) (.w4 270853396016205314 161497751955774666 64672167125558650 244535696123564910))) (.seq (.seq (.w4 161501175007878538 128714734736842058 5140687318846459 126034301480541430) (.w4 140951886714050750 139682693784207594 126172642255896742 270853396046745022)) (.seq (.w4 99012991480569034 5039489453724142 244535262339861425 64109145129690478) (.w4 126314187405993506 128707454735548558 160796366707561254 161504014012715526)))) (.seq (.seq (.seq (.w4 168400318546648394 137543835614913914 249176017549596982 317019647238409994) (.w4 318561261437131470 136589969753965706 73538282107770994 5848351857904330)) (.seq (.w4 270853396001390914 266209887822880462 337564004990128758 27383389908210138) (.w4 137997344376030506 98448868935274418 40894348797611818 126171336800017454))) (.seq (.seq (.w4 270854224939912638 168400318449262286 141204994621515130 137574827157691570) (.w4 27383622937150474 241440596577685258 253825826407257682 36662921028377930)) (.seq (.w4 259313897056964030 161500530792534706 6689228129674618 110690290268181722) (.seq (.w4 173044346176864962 27381033143567374 71148454853286798 218075824219424606) (.w4 166854228983614882 138838479466861818 98167381114294098 263820168045202158)))))) (.seq (.seq (.seq (.seq (.w4 11329636402666906 123782471486735378 166289810272095978 140953501744831690) (.w4 132933277358040262 326204615265033614 9641632503890233 8128708802052978)) (.seq (.w4 128849480829701957 36530043354940302 172617508156146442 160651871001051366) (.w4 162627122188849674 134337783107493194 166285399346847250 139686864349633738))) (.seq (.seq (.w4 286013790015525358 293654423984737342 84233403340623014 70441073634379550) (.w4 70020708011018202 249175751173149930 197253758270250690 160943271648232110)) (.seq (.w4 162767868267663830 169101025186618414 123778799250775370 166289466546265806) (.w4 139686864349633738 326204615265032306 5567585434016681 5848351923971326)))) (.seq (.seq (.seq (.w4 166285399346843070 139686864349633738 137535739800654318 141230325355839678) (.w4 128853290386129030 36386016067394462 137997344343130994 98448868935274418)) (.seq (.w4 24844335192542986 131800685784531646 331229980557772902 134342400368250754) (.w4 161504014011010754 270854370998295882 8806394658102474 126172470457205058))) (.seq (.seq (.w4 44826330134060430 2327071567059886 259313896943066818 113620447068492466) (.w4 127584346705825134 298302549329121142 76775304318488442 166148741970462866)) (.seq (.w4 40748233929592254 166286077951280194 274652294531849418 337563772977225034) (.seq (.w4 325459544661660178 302798671262455486 42437337049140238 147994460794588714) (.w4 331228052112089374 138423701520320586 161641934002655706 166008004576350902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 39336473992434290 155027070282829314 2329536689669186 123783695656885954) (.w4 324900096344261766 337564004990130290 77478330487967583 255797044492438946)) (.seq (.w4 309420359790825002 136166511556239646 166148742064706010 40748233929592254) (.w4 166286077951280194 259318737458767050 309454951644205746 309418976725771461))) (.seq (.seq (.w4 123927482438061918 155171535557040846 220185044040225398 253830361884728522) (.w4 133351903518691167 132226909818260186 259317088267865950 220191924776932018)) (.seq (.w4 132646459504627551 253824284591198086 206923517633568142 97183338600432898) (.w4 259317088109009074 126319826770399922 73545092705786926 139545267754307246)))) (.seq (.seq (.seq (.w4 2329536703171430 220188535771307714 270854371080084878 48635103862660298) (.w4 64108074751200702 131802940939765702 87613349382397734 2189035390962090)) (.seq (.w4 160937202770313362 263817582483018210 197252044836769514 161500092671398518) (.w4 337564004990131730 31176336686221763 141238189234002110 261003013078453790))) (.seq (.seq (.w4 64389357380377838 162486333077260242 162627122189111762 102671848227544394) (.w4 140950890484275650 277050385279289794 5844383345350118 270854225062727146)) (.seq (.w4 222903298818645194 249176558533018637 97744842228567914 125330584064297702) (.seq (.w4 259317088109661930 141342343545295538 294496194445780146 36522213625237330) (.w4 126176228674048490 259317088109661930 294532220918239922 30896188942523305)))))) (.seq (.seq (.seq (.seq (.w4 30048237869663094 22589060518445066 263817329180869126 166289797252455834) (.w4 259317088084363354 337563794422436530 266065057140474587 97605758305767250)) (.seq (.w4 25689859641248482 75230988771858546 87894862983272898 160797479007490518) (.w4 263820168047038982 283097557490533394 123783695696076482 161504391935099046))) (.seq (.seq (.w4 337564004990131730 330670535154636991 260579774171516846 70724756224149286) (.w4 248193217230079958 131806406890555494 102675078009660670 277474560424480678)) (.seq (.w4 283097557580582594 266208784076185282 160797479007490518 161504014012715526) (.seq (.w4 259317088114122058 5840642588349106 266243921137435666 132928853725220781) (.w4 326022693302240118 141094642985147294 131804495483442706 72552647178782946))))) (.seq (.seq (.seq (.w4 137579276568562490 24846426841616138 141375018397663934 98448868935274370) (.w4 4859611730741962 153056693802833610 3875381461455098 160800704380473994)) (.seq (.w4 169241758380003858 166286408654069066 337564004990131730 36662921031123110) (.w4 266243921137435846 266067505401237421 127580691700188966 132934759156879270))) (.seq (.seq (.w4 14003820339339514 155589556263522154 97182240130011458 4151874145296066) (.w4 166008004576350738 124345421554979442 259317088109661930 193549380425159346)) (.seq (.w4 59462711993108066 15554166206535367 138002434114919338 172617512413499178) (.seq (.w4 299991686935811782 127160630931824010 261003013078453210 101123169128488178) (.w4 70441284087777054 242714586 0 0))))))))
def a13 : List (Nat × Nat) := [(766,4563977968309631117730816447209548),(57,47135568887807676245677263785997198867965619036169),(942,10466159154809693278596233418645518),(729,106115691077728),(624,673492882131704538504588566542),(1891,2323962420948893713),(34,7047318307085928767503),(1457,85740317212298232087100836531728244740),(1851,715418001266471668915907547803135833342964132382673102932937985535448798108097516027542222684518454276406104030348818052930221490182)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 177403905600462061 14426045799275990 162486333024436386 162627122189111762) (.w4 266635222841758226 126176232969146990 161500367549828542 337564004990131730)) (.seq (.w4 70404078047789194 14576812160517918 259876035134425802 161504013986365578) (.w4 337564004990131730 4898751766793662 102668429412998401 168400318546644486))) (.seq (.seq (.w4 266384675803440506 259881081892707597 259317088195645914 131484173830263474) (.w4 175010049747657294 335733275061587606 14003820339338250 107319909293818018)) (.seq (.w4 64107890953226194 163334816786746378 299287372445191722 277045673578660930) (.w4 154886336879469458 266208753832235322 162767868267400638 266635222762328562)))) (.seq (.seq (.seq (.w4 168400318449259122 59153054603224442 127157272354817466 162625150952476270) (.w4 276762167331065434 320393623301983878 166145533599879474 4900929356242122)) (.seq (.w4 297596881749746981 4296373997216078 4861810757928994 175010943099668198) (.w4 14711008287204718 70446687216796038 107595877980506174 108582277303437086))) (.seq (.seq (.w4 160797479006310870 166008004576350690 270853241384800882 155171535699251506) (.w4 320392820230001270 337564004899032698 266629068194352135 337564004990128750)) (.seq (.w4 70020835997748810 129128606231365590 319407696473562214 283806248683770214) (.seq (.w4 169382482975588474 38359102638068422 22734179017760450 297593411345645578) (.w4 155031335227426098 168402182551704178 337563794416668978 106189723009714119)))))) (.seq (.seq (.seq (.seq (.w4 311946599357287962 190351419508722858 127299195084278490 270853241512989198) (.w4 46804296708329034 166145336184349330 154886745161800906 126181459940019834)) (.seq (.w4 320107866337871815 130823778335919742 311390684543787274 277045051001081386) (.w4 155167807667643282 169382534515068538 263817582482231790 259313896953290138))) (.seq (.seq (.w4 108336532414075570 169380236805343137 337564004994323138 136166498670249927) (.w4 228348273581297366 123638014556833462 40612534307587306 270857433391763982)) (.seq (.w4 38355692308205058 46800289526521538 43841245894222482 294635445848180434) (.w4 168400318449127734 70021071957763450 168400318409539706 55665994410075514)))) (.seq (.seq (.seq (.w4 270290278543066806 220047278818270122 228350816227756758 134482850166542686) (.w4 161504014012715482 126179424223436106 277042916350299722 259310250526183738)) (.seq (.w4 43840421574283954 60483449597003474 13724076451761817 267196776817822522) (.w4 122798365672152578 131564668876037450 71145495549777973 131384649691107070))) (.seq (.seq (.w4 11189049092675738 160796736065834674 166286077951283506 168400455847713994) (.w4 221630373666563450 270429220682927837 131526787371964570 156575238387079514)) (.seq (.w4 38359231489708558 259313896943066818 43840421574283954 228458333172989962) (.seq (.w4 64248628443285430 131386019620259802 161501170716180870 297034098235385210) (.w4 267197953747521310 4297194301755134 60452955365903802 352765028794794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294361448452785538 161641972655530642 166008004576350902 155027070152413810) (.w4 166286077951280194 15034028517825738 199643581215611229 162486333125759854)) (.seq (.w4 263817582482625006 163329168863597234 69177382677320374 293650725910939474) (.w4 244290062856819214 285353085282098565 13731837294743238 244256995825749742))) (.seq (.seq (.w4 270857347406041574 70441309954448586 162631129303551134 64390830523091922) (.w4 168538109587295246 203335393615876594 256502780637552005 130960233979775010)) (.seq (.w4 127297494170278962 74242454869972626 71989375030725586 293652083080365862) (.w4 161078962572956194 168538075227034126 168400318546648394 59752415213757818)))) (.seq (.seq (.seq (.w4 266635832507171458 337564004990128754 126033252401382042 277049771233841962) (.w4 265924199512346250 123499235765459114 248339125940457258 93522180684588062)) (.seq (.w4 70722548611090434 14711124294961110 161219695734751638 161360437549011466) (.w4 168960523915170310 20763854281969206 161500367552843334 337564004990131730))) (.seq (.seq (.w4 11196462320882235 23440817217540906 160516064158620586 128005708645077466) (.w4 128564329277103434 11234116325805990 101120304208876465 88039453164768962)) (.seq (.w4 263816169431437786 302067767882617522 153896450237731194 283801141739586178) (.seq (.w4 166289479317790402 249186024769002698 136587761886069055 140954683007107390) (.w4 127578990733234746 128005674370537106 168400318546648394 126172427492730234)))))) (.seq (.seq (.seq (.seq (.w4 128706247972555782 318847039913100447 141234238078126810 270854225051193066) (.w4 126181459946446026 250027751418465866 68759327599697278 87471331929558902)) (.seq (.w4 356024997053274 294635359994716426 154886337131519682 168960523953049914) (.w4 166286412855319882 337564004990131730 228458333374713346 66078370539964438))) (.seq (.seq (.w4 70582008691099430 133208451610647438 319411334191717898 134760468130762378) (.w4 4301575401316638 277050737376953650 155167807667643026 266635222755774934)) (.seq (.w4 259317088114119282 38108525724766898 177405855505254361 132926993703571366) (.seq (.w4 267302649026384366 337564004994321026 70724142048641451 13724127925438370) (.w4 88031756504078686 134341983708713678 168400318546645486 23442422354519418))))) (.seq (.seq (.seq (.w4 205130157208181674 141238189497196226 162486333200729146 162627122189111762) (.w4 166289479457774638 126181459946446026 128706247972555782 23439729292575902)) (.seq (.w4 249179891428951486 132930859320941478 266065967652733346 253824159926653874) (.w4 263817578180711118 69177614696521234 127587494703073234 164210431982637582))) (.seq (.seq (.w4 20200079566511057 113227134247443414 2745963735228334 249183503666451486) (.w4 169241986005930454 113648908674338358 93665761608664862 64390998062336290)) (.seq (.w4 162766798822902798 277046652978139830 168400318449258810 13725969396245882) (.seq (.w4 196825437516304042 127726922219984202 72840358460853394 180781072861300578) (.w4 181202202960532058 112386458779452478 64389511964593310 38254374010947358))))))))
def a14 : List (Nat × Nat) := [(1891,283686818963473),(34,563570743062514045110947471194019949191184),(2114,878981860602526829158880256062),(769,940892161968395819367906156560),(497,76471015171707857859100688),(1904,5132004275223929248039370580156427),(429,32429888927471761946581424407967282221782552551440),(934,5132006755033496356927522222850081),(1574,1196471058902842019967806105362290234779412757223996064064029958873100),(959,28913954480140230134030446772072226832),(1735,42208120895224750347601317283607871504),(930,363986410482477567094154166283),(2312,5132006755033496356927522961104929),(295,1277630592147979961911252361249),(1444,85740317368288651487038089716539334702),(1623,67101286649357867327954977),(106,6899861494274374918289),(270,1277611852654019244797370834977),(1166,85740317291532439968562713042715418657),(1287,49851202197953185112240774677673910337),(1781,76168082704500601173581857),(271,288960088727507878468414161139699681943282240827303657850668006656414302371817626747051337052795934613537)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 38073384023560737 162627074914583710 168960283403293202 259313987149828594) (.w4 337564004994321974 266208264238072398 70726000669853338 140950714167920422)) (.seq (.w4 162767812546859782 134341983708713678 168400318546645486 14711367933863290) (.w4 70442387999628406 302096912416048926 283801949210476550 30897589111034186))) (.seq (.seq (.w4 249176257878367538 228491480739940278 141373059854961378 108298766750781162) (.w4 161504014012846606 270854371092012362 20769081168305354 266208809717662742)) (.seq (.w4 88316259549744135 27238117929191390 30892993355121418 136589943793582746) (.w4 141373811474107106 161501437179399914 259317088204952266 27271739121406642)))) (.seq (.seq (.seq (.w4 283798659297510021 274376244284432566 166148656038878618 337564004990128758) (.w4 23434404605526606 68475566872566698 256497648319138382 30895935451374946)) (.seq (.w4 141238442720691090 134340463260147370 160516064159142358 161501222282793434) (.w4 168400318546648394 93522262414918674 64390877764323106 64114887513933786))) (.seq (.seq (.w4 162773206913451986 60450524675479491 266635222768360338 155031335227427826) (.w4 337564004990128754 44825188715105267 280142048742936242 277041829701293714)) (.seq (.w4 127585063836394130 64389357386277018 162767868183513042 259317088114122058) (.seq (.w4 126171504369799858 108305101554392462 9786947545433106 155171535678145786) (.w4 337564004990128758 62706567823662875 136023618119208526 161504014011009750)))))) (.seq (.seq (.seq (.seq (.w4 259317088083709442 249989116165165746 136026938152911142 49609975410794266) (.w4 166009370404656786 27236554445492850 155027070069050374 259313896943066818)) (.seq (.w4 132331708316717746 20199984989802266 285353373097858946 64107890999233658) (.w4 181204500840516622 107597703283802626 162767868267400854 20766830605570546))) (.seq (.seq (.w4 36665420719263306 277041829778627470 168400318449258810 50563227499963770) (.w4 211741104172762734 331088834792062982 17671215712109186 266632074416160890)) (.seq (.w4 277041829615050258 168400318449258810 108545341830538618 160656827504594158) (.w4 168538075227034074 337564004994321974 107739888298794063 64537907439273814)))) (.seq (.seq (.seq (.w4 228913298000643874 265784883611241642 127581932850060678 50879885624417358) (.w4 168960283403293142 259317088207576394 126171792132608690 108305101554392462)) (.seq (.w4 70023103563531282 125193776287256106 262690822564453774 27381720154572534) (.w4 132931825619898194 162486333041345390 162627122189111762 270854224939912706))) (.seq (.seq (.w4 262732008023203018 62702444677631909 141238086295690870 177406589963411114) (.w4 128710963698929386 270854225046864646 36672417352457418 27271193594105346)) (.seq (.w4 155730341116056665 62707259361009030 263820168015447338 36803199106620618) (.seq (.w4 293650725916837222 108580937318339086 161642148751020578 161500569421287898) (.w4 278453429836293498 98031539886296138 204847715910225842 165300236737777078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69175943872321526 293652083080365862 160796473982128674 168960523915301390) (.w4 11334442473427442 263815108524973454 259317088109661930 265191144319423154)) (.seq (.w4 132930863517207946 269725323017524538 88035115078851630 160800631625944998) (.w4 168400318546644714 313256766336340498 206535831208922149 293657443305593650))) (.seq (.seq (.w4 102530483741986098 65374524053326858 216531349711948958 313215590447778890) (.w4 98032304389689194 162627122189109994 108305621370606098 161500367679719878)) (.seq (.w4 337564004990131730 248757815562835906 113929159556797362 80715417090459434) (.w4 135467209264400614 125757142794568198 306325092726021826 169241986013274530)))) (.seq (.seq (.seq (.w4 259313896953159066 110694963198103014 302982929692826954 141091486305817521) (.w4 255794596415342370 302942711553138178 160797479007490518 166008004482109958)) (.seq (.w4 134341983633346050 168400318337719826 161500582313658102 95920755755951482) (.w4 267376345138928970 107741133736187433 114070820306094018 160796328030836790))) (.seq (.seq (.w4 88036459526820558 199681613240016202 241718055795367449 267334915913486246) (.w4 134337237657781266 213996490214153746 161500088524935090 64530300078368122)) (.seq (.w4 125749781457474482 200763017254994954 97601905716956866 266073952175199018) (.seq (.w4 283238509834866606 162486333127989186 162627122189111762 36667280572488750) (.w4 27235390599663106 270854224939916618 214036837052259530 136587762068293537)))))) (.seq (.seq (.seq (.seq (.w4 161501437005993922 266212872953598658 168400455758711238 265644106487801210) (.w4 88036455232243554 283279681323081034 25264275418061317 46523276027724818)) (.seq (.w4 270290519067133186 136170896717714986 215824977924792926 169382530219971334) (.w4 108301347846820546 320396943239089634 259313896943066818 266213603160167090))) (.seq (.seq (.w4 60448102198715059 203304293703419186 127586871993115282 114352643388545078) (.w4 69878136565599034 160802117485791150 166145748378391054 88034603988884682)) (.seq (.w4 168402182454582602 312550901459527034 311390684798322357 155030257055374746) (.seq (.w4 112565107948069778 113648951644069253 293652083080365862 199639561177207330) (.w4 161641972657230298 128712484099134134 283244496950993810 133073422137071147))))) (.seq (.seq (.seq (.w4 46523349004029882 127721807085901386 171352936777452690 69175943817403806) (.w4 293652083080365862 162767868267401762 161642161634742990 88035205396632246)) (.seq (.w4 166286077951286602 168402182430072010 141625742616765818 294643700818583818) (.w4 266635815429677714 320393623291630194 166286077951279226 283279681323080906))) (.seq (.seq (.w4 135742031235194653 126038042553026726 9790521842667074 14991027277205194) (.w4 22738851927362262 297589430010712414 294635359994716446 162626061285139090)) (.seq (.w4 126176228674051482 154889656933223906 4293664071815478 259313896943066818) (.seq (.w4 204812451122582194 69177704850327574 293652083080365862 199644770982498850) (.w4 162627075085762682 168960283403293202 11337418885763570 312550901313242130))))))))
def a15 : List (Nat × Nat) := [(493,5172442824547594424014840879652897),(769,19037900159567880790049),(1990,47191123375917272517302635176034410528),(361,742816012805386351152831381551),(1811,8633936510243709280401),(193,1277612156029284889160034951233),(2152,1078502368931348407122354579658179877615627461435875929246692016390173),(1899,9334831712004035731601),(1520,1277612156029230838817546141761),(1717,5753831841111243122798705603315213937464811536),(2220,3163224962210142619157220021425373388647752486068020314123)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 277042577004503729 259313896997851450 132190992303198898 51582400641831954) (.w4 160801542169364254 168538075227034126 276762167324510662 154886672101215990)) (.seq (.w4 259313892647969682 297559753028866738 127588036083647794 270854366674228242) (.w4 320393623291632842 133886074161009330 60456271157992962 294635171125334366))) (.seq (.seq (.w4 162626061473751698 166007918550520302 320393623263842930 267334894255146050) (.w4 166286077951286802 60492237256596682 265927257455921009 69175943776114678)) (.seq (.w4 293657473264322350 108307034367395510 160652674115770306 162767868267401682) (.w4 263817354849358542 126172973248615090 122803385358589326 168963470216336562)))) (.seq (.seq (.seq (.w4 168400455852561098 162631129303551134 163329168863595642 337563798747157010) (.w4 285351774284648922 112382326949092622 64107890953227422 163334816786746378)) (.seq (.w4 161641972657230298 168400455836439222 97605409407346042 286479711095685562) (.w4 87613040139108474 266635222722087338 277050011612417538 166286271088234810))) (.seq (.seq (.w4 286516643555253450 129974543088032869 156714940940098342 4302262575763070) (.w4 266635222755118690 277042916325921074 155031335092293946 259313892653993594)) (.seq (.w4 266459804644217522 44265180886928374 311946599357287962 245942727409077418) (.seq (.w4 286479711065671546 46796728854446726 213995244722135222 129272453508960782) (.w4 128709164248931858 168397333413569426 46804295712089466 259313892793589942)))))) (.seq (.seq (.seq (.seq (.w4 155027070349284018 46796510085678971 18516456808448014 277042916325924250) (.w4 166008313723162938 259313892647964978 51584183184462514 127015731537683067)) (.seq (.w4 64397689805932606 196683953603546710 127580107451736218 130817391912093562) (.w4 161641972657230298 259313892658188982 320393623291629058 337564004899032698))) (.seq (.seq (.w4 232427985669619851 51870464173344178 285103697961615798 49617594654983001) (.w4 285073285553258790 129831276029739518 129551840977292910 213998955331256398)) (.seq (.w4 320397346919743626 129272118400061750 266632100189507194 270854370998424174) (.seq (.w4 20769081168305354 27276012416992922 311948802706444129 311391461930500218) (.w4 160801890035896846 259876039341448722 139686692652129326 168400318449258990))))) (.seq (.seq (.seq (.w4 125330187612431738 18516113085629034 136312398697800438 112388812486418350) (.w4 64390869207812158 163334816786745118 128705603484061226 320390131382296258)) (.seq (.w4 139826665522794802 27240634937970562 162627083534406118 168960283481936402) (.w4 266632336544305650 270854371089387062 126181459946446026 113652128605773198))) (.seq (.seq (.w4 249179994598082334 223703812029227162 162622316014276138 124343055118832146) (.w4 38359179743792754 40607840038887106 263672885027475330 259317088109011422)) (.seq (.w4 27240828241777330 4898373935894406 18234676761400657 138556188590678654) (.seq (.w4 241578903182839586 40604142185545866 139686224488239418 160797483393163742) (.w4 266632100400534034 270854371089387062 25272680795675850 4891459044445698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42152112814629061 22589069108379666 38355692342943130 259313896943066818) (.w4 197640100551398066 129412061400467766 39198605405003166 162344590603787746)) (.seq (.w4 277042916451750382 40606650343297338 108580937370508490 160797513372865058) (.w4 293650725909235710 105522899338465806 105490626905577029 310683930472025578))) (.seq (.seq (.w4 64107890999233658 18511964301757454 160792711740591658 168538075227034126) (.w4 155171535803194698 337564004990128758 136163599672839095 75367916582276758)) (.seq (.w4 166286077951281234 131423931387681994 105486701167447766 337564004990131730) (.w4 266208809698918722 280953334683468550 241896344126817138 134758071422096497)))) (.seq (.seq (.seq (.w4 65380897804197642 129271469941001902 270853202704272094 124349695010079042) (.w4 155171535559394054 265645829885596278 274652294538267050 160797719620033450)) (.seq (.w4 139373633453237626 74945695528196826 200629624259940090 11337633626921898) (.w4 4856274540240270 259313896943066818 133319709708587698 129522009240046318))) (.seq (.seq (.w4 273103383448980206 189757654447231450 134760180303469954 282538842377752278) (.w4 320111413846413594 200621373665253590 270857433401070062 266208809698918722)) (.seq (.w4 277042916210574086 259310061547622714 133601184685298354 216532230311714690) (.seq (.w4 129271499906026882 259317088207576394 64109394249454258 162773206913458330) (.w4 258894106817235311 29204139199890186 47643464593643666 194148029017554990)))))) (.seq (.seq (.seq (.seq (.w4 4302103401407018 70441705188953574 15974402870283066 355165937795130) (.w4 42296599833804814 314768401519412406 156853281581106434 160656754439557486)) (.seq (.w4 162627083534406118 161641934008816146 166008004488270518 126172277401784946) (.w4 4856274540240270 277042916350431538 168400318449258810 75932196965426554))) (.seq (.seq (.w4 74946772468469382 295161761049415294 309694211073442998 154886671998589658) (.w4 259313896943066818 138952537842455218 129936374808644322 15976022288567010)) (.seq (.w4 129514162525901274 253824967453902958 22915327865721326 98453258371534781) (.seq (.w4 15983156007862922 277045540580819002 168400318449258810 312798028255044986) (.w4 113650308847044382 133919522203435890 282392757638729462 166989735213735334))))) (.seq (.seq (.seq (.w4 128005674285732366 11334438176103754 38355696487828942 132222949838098062) (.w4 27240828047788154 166286077951286802 307768004296907978 284222722916293725)) (.seq (.w4 265503232535893862 133640349368261546 309696929878444634 134477000266424874) (.w4 200621609745977082 160797483295645378 263817354842411538 259317088114122138))) (.seq (.seq (.w4 126171504369799858 4856274540240270 6688829619738183 79309773178208978) (.w4 141233155739289854 63127418705353642 125327457104236110 27374388559414282)) (.seq (.w4 131804826239045482 98308127192190658 75930162107976430 200625389318246322) (.seq (.w4 161501437030633938 259317088204952266 36662921337311922 27236498848288258) (.w4 122519870433886346 2799 0 0))))))))
def a16 : List (Nat × Nat) := [(1284,63143441546411854514803724587253735489),(801,628950013222980946815530295443),(2035,91280946834372911405596688),(1991,5131885437212357459909610256023568),(478,44432709906840577102061630),(2206,363993061862165472458620518447),(2025,386134031942523271693299359154166180089815160817270796),(193,2323962973658546323),(34,2323962973658439744),(2207,1364671507708092430),(749,55166491392716729311856896361355403280),(933,3167052937944455780631459368265768349834158126),(1718,703177750449038486378511573003),(1940,3874338899050344183357510149963792),(603,50183103397668681693798242443990269963),(773,76168267203466535660945424),(14,5940567744895774851088),(2200,703194373179058187529663782926),(113,3874338899050344183367957591048208),(162,52594213720981264874717200),(1425,2323962973658439806),(699,626472924402909396335601197218)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141093466073927493 268601806757888790 325603307111914398 259316873360638834) (.w4 132930485656034714 270258290900668910 249176713254604186 325885932870111146)) (.seq (.w4 263815400610398986 128708283693735322 46515653561618154 168400318444801958) (.w4 98168608522216826 326025519298842410 62699970801635178 75369226547826338))) (.seq (.seq (.w4 134337911993075794 259317088207573486 124345421714494130 97746228553420362) (.w4 97746151294996146 297036418535460450 315050477816323362 183456107253277426)) (.seq (.w4 40604678841766714 166145671165710830 154885533798436354 155171535590592822) (.w4 337564004990128758 129411868142380083 32018502404214374 160793690959446938)))) (.seq (.seq (.seq (.w4 124351872597826890 280247474105286714 62142260557057578 27382184011566670) (.w4 22873804012463298 160797483242162902 128708283558468938 259313896943066818)) (.seq (.w4 128985970669064882 271281458218207334 48624950589981714 295164007319798534) (.w4 241857667985645914 166145670946300154 155171535699251506 75650365599355510))) (.seq (.seq (.w4 48634751520416090 200622408737431070 126171989502525578 337564004990124354) (.w4 62143849694922855 337564004994321998 257903932127749315 135603948094692070)) (.seq (.w4 32018502404214602 36389305953747866 27377257645548738 97602146235254182) (.seq (.w4 75369166417365722 2049861259298926 259316873360647218 20759125591659186) (.w4 271275303526008166 266205790304802374 122801706304635922 32440972591438762)))))) (.seq (.seq (.seq (.seq (.w4 168400318546648394 310544643659113850 270290458875463546 271275415194110406) (.w4 75653991471058346 126177280857542318 129269721786155146 27236498634513806)) (.seq (.w4 263822371455311378 134723270661182130 254949853795387258 20761088124718806) (.w4 4861566076784130 326022336736723718 337564004990131730 127586776380579214))) (.seq (.seq (.w4 44969662944448246 173183078057316714 134475909279974698 124343055023540326) (.w4 27232852359978526 270859245751960594 266215260859997386 42293352622229607)) (.seq (.w4 62699970854717114 132225200454829186 75650486929006938 154886337145146970) (.w4 4861565944012318 166008004356017614 168400318546645618 48625921076307322)))) (.seq (.seq (.seq (.w4 320073065289944578 70024680905182762 282253145442295274 76217109034893390) (.w4 129270082536938906 205274081445092682 270854224939913846 282294518904593610)) (.seq (.w4 64109677705632901 51589251168931574 309561625681268266 162767868267267370) (.w4 166287606959643978 270854224939910402 102678299391106250 31598785445796943))) (.seq (.seq (.w4 124344541193506518 11337148444380922 2605020191985154 266213572904164834) (.w4 277042916242687106 161500367588890314 337564004990131730 192008899921120102)) (.seq (.w4 320116550529385922 96338927754088150 269168226937539258 277042916468919982) (.seq (.w4 205268326297437314 266632100284534506 270854371089387062 25272680795675850) (.w4 126320019847054430 249149153417038694 4295712770950594 161504482054708634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155171535590589570 337564004990128758 51583732026084279 105486903193701930) (.w4 162623544582278702 320390311765414382 166286077951280194 105528233530301642)) (.seq (.w4 64108939088301769 51589251134721158 127724057714036266 161501235168874970) (.w4 253823915224014154 320390311818365642 337564004990126122 128851828967443302))) (.seq (.seq (.w4 160796473851190562 337564004996947274 311383044043873571 162631232428121378) (.w4 97183086302270062 46518470952159954 38354098823963538 259313896943066818)) (.seq (.w4 315009127115723442 320115021506348482 136167563699493946 277043165412396166) (.w4 266632100308657042 102671848434897526 97462954896329418 337564004994320850)))) (.seq (.seq (.seq (.w4 122937209220795319 160801542098454302 263817350548623886 126319826770399922) (.w4 31742210369887278 122943544206231138 259316873447280206 141372621710889650)) (.seq (.w4 138840498064657106 282251977411072494 59752415247303430 135465757471081090) (.w4 68756999832936234 69878557488122062 220331193187109690 17524830338620050))) (.seq (.seq (.w4 160515162302651306 266632327955157466 96901611412329074 263815121399777322) (.w4 138840498064659122 161497468579023798 27241317643527546 137577910827784851)) (.seq (.w4 224128296511541166 312650218028733722 783460324672342 23151327572066322) (.seq (.w4 192043859876840078 128008882624991710 126316966162406730 259310241931792234) (.w4 193836567708373682 18233959666615538 123641699611514194 89722247089034162)))))) (.seq (.seq (.seq (.seq (.w4 101122017896368102 160658566932008374 166286498757808602 126171929267739850) (.w4 263815121377495910 136588706845364914 138840489476033226 161497468579023798)) (.seq (.w4 27241317643527546 141200746971991494 128848922528520558 259316873447282002) (.w4 141372621710889650 138840498064657106 161497468579023798 27241317643527546))) (.seq (.seq (.w4 13872586615921298 70443418791781423 218215432172539310 239327043267141786) (.w4 105487061945484586 162767868267399634 166008004576350702 39346429631208650)) (.seq (.w4 259874905674681858 96900726643953158 27241317644437546 210758282498050771) (.seq (.w4 64255118178320506 130401269573554490 282251998640016082 27236558825528538) (.w4 253825027528269198 259313897046872558 320361833187578546 259317088196169290))))) (.seq (.seq (.seq (.w4 130781143518483122 223703812078378170 161504314550984162 38352204792536394) (.w4 259313896943066818 293650725916840626 162773206913453610 257343834078747835)) (.seq (.w4 139545267829409066 263812540305313258 40604249307160082 259313896943066818) (.w4 293650725916840626 124343836620296718 108580937239038038 161642148751020578))) (.seq (.seq (.w4 126319826605778298 258713822469495854 64388232094353514 160796473985928206) (.w4 337564009194131986 126319826703942750 89727163677514798 130819483424197434)) (.seq (.w4 126030629209446454 129552790128362690 196400644626121014 124343862397574470) (.seq (.w4 263817346251821534 126319826501304642 39195508622564398 161497468368916746) (.w4 49609975423501522 44267010441027766 46099664550039834 333969429006))))))))
def a17 : List (Nat × Nat) := [(1659,29231772404850845726221886973918381044294465355801),(701,42207735427920921321656090727248191516),(2315,23203836350335995068672865722962082338040474476569),(1891,34629738643),(193,165631102284321119616000077),(729,155958551889652777462014029),(77,47135725054296161661946905306415905548980755996683)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 166286077703429825 168400318390018706 221876615730931066 113648376041119502) (.w4 349382771259541422 73404377916704826 355741444538678 3874964637811802)) (.seq (.w4 294353863538183610 102677500668485814 155023582779475010 161078962572955962) (.w4 161501437032469006 263817565295940290 270854370998427034 39346429631208650))) (.seq (.seq (.w4 253823915224014222 132934334052600679 315187186494934606 166148656069288394) (.w4 40891986458385626 168400318444801658 14572103838049658 255094473847541326)) (.seq (.w4 263817324751036242 126319826612853962 337563794416671790 124060527802490707) (.w4 128564325108752210 128002349878545890 48625148128468298 161499401187821022)))) (.seq (.seq (.seq (.w4 20658099175499130 113653285163179277 108440191195350818 160797565028994062) (.w4 168538075227034126 168400318546648394 253823915224016250 282108383710453007)) (.seq (.w4 211606418101833646 168963100938669194 130394766991626954 111396387210857318) (.w4 168400455981276430 25407326986937722 159811616614056674 125751658248737218))) (.seq (.seq (.w4 126034657847354110 173178959334148882 14570064720239990 116606423145188794) (.w4 71146041159523678 101121841801005878 114493415069386530 263815087146339490)) (.seq (.w4 48625607785386610 40891986458385626 259313750865284730 261705253298967218) (.seq (.w4 37514144009657742 212871943129468394 318563237192868606 113650935666774842) (.w4 343469967092418514 263813051331841834 48625435889308274 40891986458385626)))))) (.seq (.seq (.seq (.seq (.w4 259313750865284730 261705253298967218 324618620076662158 263818918258216426) (.w4 212763791723401906 128848931010973609 113650935666775966 126319826701715410)) (.seq (.w4 161500247213022254 190955888961985738 132934505788147701 159953032475246782) (.w4 14570528671998718 177403450332219870 100981319202310930 64249749435385686))) (.seq (.seq (.w4 174870063861533878 264523859713658298 64109166741759522 160933947265324338) (.w4 166148656069808598 259873256183897618 130394530885602822 168400318444800870)) (.seq (.w4 266212945834616186 212725158343377483 64109660485520542 127157740458807218) (.w4 161500247418667594 168400318546648394 261739677395395962 83252827963332817)))) (.seq (.seq (.seq (.w4 64109007688239894 189368945907403578 160797483356329890 126316824425468430) (.w4 337564004994320850 13864023704901539 136589630330800919 193593638960305214)) (.seq (.w4 249179960171889542 99857304821504158 177403497666643134 108441088849418086) (.w4 141091292788753706 257205523254415278 128848905177861550 161360437549668258))) (.seq (.seq (.w4 259317088109662738 266206773893071894 102675743846374618 168400455977077202) (.w4 171211287614825850 249183142705435622 161642174518989266 161500466345480906)) (.seq (.w4 319268413883000186 132930867764200710 88883143689181178 122375092397476626) (.seq (.w4 123504896486874958 171072904809220126 80996844832099274 78182756485498854) (.w4 113647482593675038 88460007675333814 160797500480625934 168960283403293154))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168400318546648394 266205592742339962 102675743846374618 137574646761954575) (.w4 9641898995814318 168400455883104050 9686003953897154 229193458766252517)) (.seq (.w4 125512956836780334 256924091206536353 272821002140323238 172617405065269062) (.w4 160516064158613778 263817384907968986 161500401917563570 118997017820767610))) (.seq (.seq (.w4 172618281361022054 137571893476528046 135460126864641518 4162375400365762) (.w4 162345591379399126 11329546299445774 277466262665235918 160797655019753154)) (.seq (.w4 261703672558060682 168400318444800870 120972831941043578 122942036742442142) (.w4 138845948293091246 94085036256334994 3873367121791334 347977608466603646)))) (.seq (.seq (.seq (.w4 161360450434043362 263816328346407438 277467753013772610 160797655019753154) (.w4 261703672558060682 168400318444800870 64109393382319482 127723022609880326)) (.seq (.w4 302243220335037994 161501235168878954 259313892658191690 301009907773936306) (.w4 300975573494604489 277471704295480146 337564004990128758 20020873244512730))) (.seq (.seq (.w4 178108005389242810 141238438338959970 347411209539362622 263820168047173314) (.w4 277464591810756774 259313896948960962 249180630447624882 136594320367452831)) (.seq (.w4 23578204695371426 347981044227576618 162345591379399126 11337418880389646) (.seq (.w4 277466262665235918 75791116836474562 166286271062416654 160802882081856714) (.w4 87338123584120483 277465206304607722 75085763001257594 160795713868336590)))))) (.seq (.seq (.seq (.seq (.w4 259313897044251118 102703360682824370 124345464593125921 291688213706645230) (.w4 88175981630787282 160796405196720562 263817565295940114 134335171850870170)) (.seq (.w4 270855560807649774 337564004990128758 124342015734352339 337564004990131730) (.w4 256924940439096766 134900995086683542 46517616151307158 113645966506006266))) (.seq (.seq (.w4 293650725878040402 3880049951707682 160797500480623070 168538075227034126) (.w4 126313379958431050 205274081559777002 132223048633356918 168400318546643814)) (.seq (.w4 101122966010045818 122937110416791074 254249877227376374 132224882622400630) (.seq (.w4 134342056811499994 168400318546645486 5843739027776890 123640020515063635) (.w4 294077808894485386 277042916243873178 161500367588890314 168400318546644570))))) (.seq (.seq (.seq (.w4 120972831890843002 122942036832488606 128005674285732366 259313892658191690) (.w4 256959073918718642 51588735818211509 46522714474876662 166145671068853138)) (.seq (.w4 269161823160963378 205274081445086338 270854224939913846 294116467926441162) (.w4 46099153205663181 48625148019679890 257023636668485062 320109549777259962))) (.seq (.seq (.w4 218076554493365050 58902751422389382 160655788158946766 88461648492564954) (.w4 65943727461433510 277042916242687106 102672097456363210 168400318546645486)) (.seq (.w4 14148164786562426 134335945101213806 270855560807649774 337564004990128758) (.seq (.w4 88488874140174802 249179758491668057 88453595185610818 102672097492672194) (.w4 259317088114119150 311912593134260914 138987772407645490 226980816269938218))))))))
def a18 : List (Nat × Nat) := [(709,871548477895258300936769216537),(418,85737741299227778191369461891537666059),(729,283686953181281),(1612,1826734682152455290275328760044506910874944146803688979925438185463885)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 257201073596471601 27237027001206566 161217084513264530 263817389203198442) (.w4 160799368792182694 168400318546644718 253823915224016250 126037149017868375)) (.seq (.w4 9782683682808482 93523954689967354 108580933134915430 128706398288021466) (.w4 162627075093103366 270853400191635986 266207250713083978 259313896943066818))) (.seq (.seq (.w4 259874905558028978 337563794531618310 141660869946151867 263817389297049950) (.w4 277042916458303214 168400318449258810 254709971180523430 279016393811103597)) (.seq (.w4 260161019114226954 130538047019352174 177684873722792034 277044037316444234) (.w4 155167811934816690 102672299372121838 162767812400717018 263816328345230382)))) (.seq (.seq (.seq (.w4 168400318546645622 126355204138280314 324900658864396741 64250647248439254) (.w4 281412534410086826 266205137710944786 259313896943066818 139826536843645618)) (.seq (.w4 120974352284618246 273386365857768814 259313750884951242 273421928377422514) (.w4 257199312659881061 270859073952744394 20769081168305354 204537044737531278))) (.seq (.seq (.w4 282819789012928570 2047799836615354 273386555026376566 160797483400367918) (.w4 263816328345227794 20758957928288878 155171535590595982 337564004990128758)) (.seq (.w4 156856704774376986 343508879566638586 324900835053869993 93661629692444730) (.seq (.w4 127583517604775718 45389203770647186 160796847815856058 259313965668569618) (.w4 266205137779626674 343508866669809158 47221320850939717 259316873362481810)))))) (.seq (.seq (.seq (.seq (.w4 133181192718324402 2012594873107702 273350521111905546 102668116138462698) (.w4 277045540501133766 168400318449258810 283488830113129850 250724821216860614)) (.seq (.w4 249183306129015182 87048101560918114 281689396570164714 294637825411850394) (.w4 160655620384956702 161501235168874970 266635222762328562 155027070287155826))) (.seq (.seq (.w4 166286077951280194 156434509461265610 168402182427447658 281269476715636090) (.w4 232150479276149174 263817389201491190 208755965539717810 51021331932971522)) (.seq (.w4 281686098057038250 311390701798884534 248902840469887430 263817389306356626) (.seq (.w4 266205137619852698 155171535590592818 337564004990128758 273425501795719618) (.w4 64390259299915821 160656827505642510 162767829612696038 125899984969863666))))) (.seq (.seq (.seq (.w4 298293237693193327 127588036083647734 263822199646919790 155027070189641114) (.w4 166286077951280194 156440019942841546 132364993052712771 124343866717578442)) (.seq (.w4 337564005003239234 253830542332599694 67908116851236443 107737848078469946) (.w4 270854456900389862 281590831462816970 293657052503542937 64109235305254058))) (.seq (.seq (.w4 107737822308402986 162767868267400174 128005910514307778 125899984969735498) (.w4 171490878075869319 343478183419517062 168400455890834114 343508901159183738)) (.seq (.w4 108441716101551393 107456360216594218 122795707105222466 168538298565333466) (.seq (.w4 337564004994323142 298715888391724867 39759562378773886 309694236990312850) (.w4 11334438269817302 38355696627549462 259313896943066818 156996544782734002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200062665845608798 293652461222038686 640923228504930 303363682940822162) (.w4 74945012533101818 4296476978911342 45810170714853658 124350163174231918)) (.seq (.w4 253825027529970138 166007918550520302 155026198404469362 166286077951280194) (.w4 127025884876577994 343474627217920366 260439851728473670 133069483529412034))) (.seq (.seq (.w4 311390684541952286 72129979465535018 257199724976737294 161219695766078214) (.w4 266632100315730394 155027070287155826 166286077951280194 156434509461265610)) (.seq (.w4 337564005047012938 123646986977713603 74670199090122282 108160034807809822) (.w4 320397072120482782 162627083534802754 263817582482625042 266213225043402138)))) (.seq (.seq (.seq (.w4 277042916350431538 168400318449258810 281585303801374074 4296674649250245) (.w4 294635295801802862 162767812573077678 266635222762328562 38355696627552882)) (.seq (.w4 259313896943066818 232186445584732850 139259751187423665 266628385305986162) (.w4 277042916350300782 168400318449258810 127583320080852346 27236584665031271))) (.seq (.seq (.w4 74245267957555814 64107890953227242 163334816786746378 320392820204703274) (.w4 161641972657230298 127025884876706482 309870163127867847 309834966028979893)) (.seq (.w4 124349317151524954 343476924975349870 155171535817088398 337564004990128758) (.seq (.w4 138987699483482563 343476924975356354 139231641945054606 311383056768632086) (.w4 124344704144185794 266215441354004934 166286077951282694 343515326339161290)))))) (.seq (.seq (.seq (.seq (.w4 75232144052258845 183877868904713930 74244344618753550 64390787610118022) (.w4 163334816786745118 300548804328885802 123779864405153854 160797479006310870)) (.seq (.w4 161501235168874978 263816328351781362 266206572020964882 166286077951283510) (.w4 300590392390786250 309553658427805385 204569539384250166 64389361639557182))) (.seq (.seq (.w4 293652083121653534 162627074944340514 161642161642082834 168400318540092086) (.w4 33855489899439482 311919421935521674 326444497918035250 108864439713340322)) (.seq (.w4 162626490808869214 337564004990131530 10740406783384974 2044479597249418) (.seq (.w4 43846696505642446 294634247598178314 155027413783749266 166286077951280194) (.w4 31922527120465098 2045785267315117 228346890835133650 634617966305478))))) (.seq (.seq (.seq (.w4 18649476208723374 162623140723492282 154886672097284590 166286077951280194) (.w4 31922527120465098 107173558133525421 208928531870452898 160796641460817614)) (.seq (.w4 161501235168875014 263816328352305858 205796664353297074 25407319362701478) (.w4 209632704446923590 111402103756097954 107173893212278542 125334672656505562))) (.seq (.seq (.w4 127160115604297298 298294431682864022 43980780844949794 311390676184662878) (.w4 308998903112866730 3870352084637590 160797483180819590 161641934002655758)) (.seq (.w4 263816328443138742 11329546208481902 155027070282826846 166286077951280194) (.seq (.w4 343480141967072458 9789872248562014 124343866745356362 259313896943066818) (.w4 249009236556452530 197893946 0 0))))))))
def a19 : List (Nat × Nat) := [(897,34629755027),(1901,10466349820850886110096037606326349),(2395,85740337732410458460504417858463735855),(1819,76776087758488881167974547),(1569,17746920859514168631443),(2440,19037756037229557030989),(2135,1277630289732053113917034725453),(761,343043676431805459492642604549567177670684),(226,1277630289732053113915155521595),(2196,386598157132494396285404800357932001140794),(1509,2698718240773014099275995712042362488570912910)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111395751486756757 34134830384877166 309139670728246578 294635445848179830) (.w4 162767812573077678 266635222762328562 155030467364590194 259313896943066818)) (.seq (.w4 126316124508590770 62136642927632979 75935475210719006 203156520919566254) (.w4 309133786608378010 300545879321939822 39344179063099918 166286077951282694))) (.seq (.seq (.w4 343480141967072458 204564527273779551 168400455971839814 74241883509163810) (.w4 163329168863595798 337563798747157010 225538427759464922 130537806525827510)) (.seq (.w4 141653856324354106 161501170845027430 166286077951286602 64109394235301066) (.w4 64390040331427994 162766798822902798 320534536879936182 225577311097392714)))) (.seq (.seq (.seq (.w4 217801332892178769 82268649213467802 64390787610118758 163334816786745118) (.w4 160797500480622122 161501235168874986 270857347412988402 39346429631208650)) (.seq (.w4 300548748550937998 52424845702895883 23432875579474838 73683679525541998) (.w4 74106141132526526 64248735851678770 253822922931636010 166286077951283694))) (.seq (.seq (.w4 111115827164027054 259313892777729354 168538049450021394 168396332863263218) (.w4 9789872328123770 2747703182036422 217518423516980242 111122028960353542)) (.seq (.w4 266205305214668362 125894757982215874 225540808303518046 168537873363571314) (.seq (.w4 270854203546997234 117350182552149194 2044479603941209 166286077951282638) (.w4 217555274261142730 320390642497947281 317294267410356262 11334433876934734)))))) (.seq (.seq (.seq (.seq (.w4 155171535590590106 294643434806907510 259313892647966986 132335062686175922) (.w4 67344316286443958 277042916360655374 294643434641887546 168400318449127734)) (.seq (.w4 9789872281593210 320533699326574666 81419465369126778 161221431015049858) (.w4 155171535565427178 270856080530674294 125896411517488390 225540808261443934))) (.seq (.seq (.w4 162768044452811378 161642148749185334 128432223705474426 94648445681601098) (.w4 142216273556211110 161221521240297270 20763845597794794 155171535590595982)) (.seq (.w4 311390865006072438 161642148751024302 166145336119992502 259317088109009070) (.w4 282428534926676658 217476157617276325 50880783393719190 160799364366146474)))) (.seq (.seq (.seq (.w4 67913691546854290 259317088046614314 93522021733701302 168400528857046874) (.w4 57352580628063610 337564004990132882 249747050546628475 34137510549324450)) (.seq (.w4 132086198241529794 128848926600924982 59180571349424934 72698663302405006) (.w4 204569792787322666 67908254119562190 64248813140249758 93804390054299434))) (.seq (.seq (.w4 222298442975480414 266635222754857430 266206078315336310 162771888486944262) (.w4 22734037296288218 211589462556682 155029226382886270 337564004990128754)) (.seq (.w4 282677445268773039 128004561985017134 155023956220255562 259313896943066818) (.seq (.w4 320498026600534706 3880196139584974 38355692436653190 259313896943066818) (.w4 130788930294190770 117312301046766682 343477891396997050 160797547849785694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 225540816753988278 168400318449127734 196227567304779130 303785809371661618) (.w4 184019924855623098 282955806353197682 276482161236707754 166008004480277418)) (.seq (.w4 166286077951280194 49750721750961658 49609975400563830 294355856478380214) (.w4 155027310794576498 263817354848965082 139788097960088242 20168577174150362))) (.seq (.seq (.w4 125046012433474446 166286077951279182 32309555213442250 249883444921206226) (.w4 276770052754573434 356935445447890 294635295570207546 162622719841739410)) (.seq (.w4 270854366703325678 2745551545897266 259313896943066818 320357976306946738) (.w4 158965323397531366 303781918282026670 638414678066362 49611483211694090)))) (.seq (.seq (.seq (.w4 270854362404164054 277041829615046962 168400318449258810 317329451774584186) (.w4 123079050515517169 127585480423706002 23436870178119862 129271650123194054)) (.seq (.w4 32300853578113934 160796396526966822 166148656038875630 20759249841888786) (.w4 155026198398568090 259313896943066818 15449863114003122 313073427036572241))) (.seq (.seq (.w4 185707202552467162 2605028691744850 64391436166433382 108582766940850306) (.w4 127580107451733010 162767829612696038 11337633634128370 277046476981864090)) (.seq (.w4 168400318449258810 133882053876983162 303790976216276490 270854362499453398) (.seq (.w4 155171535590592818 337564004990128758 133878875527774226 43421434369089006) (.w4 162627268211711398 155171535590596114 337564004990128758 298302883042264310)))))) (.seq (.seq (.seq (.seq (.w4 76635597677201530 166008004480278970 277042916350303762 168400318449258810) (.w4 76668265053103482 270577599068835549 270857347407480954 166286077951280194)) (.seq (.w4 76395573440748746 62144047307888085 249883205476884766 153758036171096986) (.w4 353181657008258 294635295626691970 160798097621459118 263817565295940114))) (.seq (.seq (.w4 270854366703328666 155027070090281282 166286077951280194 128573997248486602) (.w4 31181928672695315 244676210285548590 122239143851140298 134898108917550166)) (.seq (.w4 49619067828773782 294361448450821182 161641972655530642 263816328443138742) (.seq (.w4 154889729876234866 40747426367213878 180781248722042990 259872242779098862) (.w4 155171535807122950 337564004990128758 128711367564103059 132224835301345894))))) (.seq (.seq (.seq (.w4 39203660567610614 308990729941749470 40743573859667498 160796684455579226) (.w4 168538075225854482 259879896215395858 155171535590592006 337564004990128758)) (.seq (.w4 180812958695493190 300551789085792429 266208882691085330 168400657846010295) (.w4 126319826587952506 118999775349146038 294923011208060006 316589278729277850))) (.seq (.seq (.w4 130534082789181522 220053351753524426 263816328345230382 155171535802794306) (.w4 58626666835022454 125898674894077962 126319826587946242 166149588095926710)) (.seq (.w4 155027310709906634 337563798747156954 74104655070399747 270294152549304194) (.seq (.w4 161078953983021526 122797300679777810 270331832394390858 223008332096150849) (.w4 38355868285994406 311386767634538178 282391284361265206 6339))))))))
def a20 : List (Nat × Nat) := [(1766,76776087758488881167851667),(361,90675782813157513568460847),(2006,13097850363814565224465),(1006,1277630288735874878094927568961),(1846,105562982056000),(544,7200812534605892953193847820992526),(109,2323938230217211981),(1284,1277625151834285304083112525901),(832,1277621827288209299659022925901),(1920,626465668966360758799104729235),(1584,32430412996347549429819727476912846727535370035245)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 155031335145118633 337564004990128754 156574229201852611 256643359354719998) (.w4 223002503837721490 270293950628568922 263816263938673922 266205592742337946)) (.seq (.w4 155171535590592818 259876095452582518 294361959524666886 161642148749185554) (.w4 259313892647968950 320359226142429874 223002705701181786 38355928528002906))) (.seq (.seq (.w4 311386767634538178 294635445848179934 168400318449127734 241861339274913146) (.w4 277045540676503662 168400318449258810 62425744648807802 272964484110811810)) (.seq (.w4 213432590942144678 124908367088387874 88031348368411810 4293535046899722) (.w4 129971149962153538 228350618851020574 263540724683179314 223006154801879102)))) (.seq (.seq (.seq (.w4 266632134673501602 20759125431881270 38352578373682194 343474914979552962) (.w4 162771888309478034 263817354848965082 15414609950085050 353181624369206)) (.seq (.w4 49469233614095746 259313892647968950 49509928728859314 320535730732466233) (.w4 228346705870005110 160653352768051310 161504014012715482 166286077951280194))) (.seq (.seq (.w4 43839785894749730 155031334983630858 337564004990128754 127162308988998674) (.w4 116889865092661306 141796814382370178 162626409287459734 38359089518026138)) (.seq (.w4 343474914979552962 15414609950085050 353181640630930 111399239193134466) (.seq (.w4 259313892777721910 168538049450021394 337564004994322930 324902037557252031) (.w4 263540982174384194 320533424402925614 166007918550520302 38359089518023282)))))) (.seq (.seq (.seq (.seq (.w4 259313896943066818 129938135927558834 73677503443310026 64108058509646758) (.w4 190350947062319930 180777361878224830 49609975420093662 311390676184665142)) (.seq (.w4 161641972657230298 166148742064706230 155171535590592822 337564004990128758) (.w4 126319826587952674 32162558764614070 2744933123424830 213572963366542250))) (.seq (.seq (.w4 169241986103184538 166286077951282742 293650725916843210 122798425871158826) (.w4 180822789800402250 129975006836104109 277049788384874070 168400318449258810)) (.seq (.w4 183877426422424954 104925314720144294 11333274326867350 69182957430964814) (.w4 64109394231887826 112382133745950874 127583517604775718 161642148751017078)))) (.seq (.seq (.seq (.w4 259876095247061466 168400455747702278 111680713067177338 263538813366638378) (.w4 161219695730561882 270857347406041554 266205592888614090 15414609950085050)) (.seq (.w4 162631129303550954 108580937282815878 162764131614921250 160802882075562678) (.w4 77899138383256899 85220867866827678 265930599051232194 135603497236893890))) (.seq (.seq (.w4 249179620943269354 331375317877200466 3870352099317390 2044754588009606) (.w4 138979100942867162 263817578266697026 39337246844846246 166286077951286670)) (.seq (.w4 141662764054158538 64247133850770650 64109394210262026 64389666669273242) (.seq (.w4 40184446465412110 337563798747157010 282819732364693978 160660010078248090) (.w4 168400318546648394 161222917016062930 163329168863595110 168538109472607786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 161360437713900018 259876095452581370 258015168495816198 93665718559907330) (.w4 162767889693607718 160802882075562678 281377467111641578 267617653670087018)) (.seq (.w4 74249507092370634 163329168863595110 161219115833036330 162767829612958170) (.w4 270857347412988402 266215260859997386 141687936818289882 111685112180051545))) (.seq (.seq (.w4 204283726565805518 113788224454068838 249177683886803918 270434894514688546) (.w4 161642161635922394 125893589764084406 270853400295446662 337564004994325706)) (.seq (.w4 117028910450514055 112384599108557990 64390869195884834 163334816786745118) (.w4 161360437549666774 168538075227034126 125899984969735498 94795969217337391)))) (.seq (.seq (.seq (.w4 160657557616922078 270854362404032998 166286077951280194 294635450143411706) (.w4 259313892647964202 129233718341341874 298294659237747438 64109394327441146)) (.seq (.w4 127587524754475614 220895637798590510 20763849989627210 154885460910218638) (.w4 155171535590592822 141656394586067574 337564004990131730 76635506468946358))) (.seq (.seq (.w4 319403813576448938 267054115215450294 277050011616477702 168400318449258810) (.w4 124351351693223290 285349202687763658 133638296308488942 113650661016804882)) (.seq (.w4 112383847559923486 162767889693607718 160802882075562678 23434374703778939) (.seq (.w4 127581962957553742 277050011616477702 168400318449258810 85504463422596474) (.w4 133497623166126314 201891751737101778 2745323965448762 183879341893426090)))))) (.seq (.seq (.seq (.seq (.w4 18649682229529758 293657752478615326 162627074944340514 168538075233194514) (.w4 270854366667936458 166286077951283510 168400455847713994 257022408282809722)) (.seq (.w4 298437789100083638 249175806901690202 270854362499453398 155171535590592818) (.w4 337564004990128758 134900656005612031 268882538553216686 17950410020292870))) (.seq (.seq (.w4 109707004705051586 64249749429750626 210904117920468150 125186565094050910) (.w4 134762886176113158 155022813854240494 166148656070070742 337564004990131730)) (.seq (.w4 126319826703942222 116886094247264695 177965953686640370 109708112999287798) (.w4 64248619851909986 113789727627613330 160655221126798810 66360309332775438)))) (.seq (.seq (.seq (.w4 168400455989136186 268919123319001562 193584842767016533 93105568868142786) (.w4 141377707165683194 253825023233823206 59462711974629998 130397137936391566)) (.seq (.w4 259317088084366638 101122756700216702 117727379439689342 110270302707977794) (.w4 108444666595054062 168400455883100690 264946410435749242 248902883430571026))) (.seq (.seq (.w4 110271221668711698 259876675054278502 66360309263437318 101122164025789098) (.w4 162767812528774782 134338848375381390 168400318546644902 337563794309582766)) (.seq (.w4 266070481779853995 294356771452162374 64250136109850018 160800786112514730) (.seq (.w4 168538075311837714 87049991522947698 259317088084366638 140953733761932670) (.w4 96098821804065206 14432406819636233 217654582588414650 288989810))))))))
def a21 : List (Nat × Nat) := [(1547,76473192180266173684105363),(109,283683865755725),(1910,626465668412895371347681427552),(682,19037828109120668778592),(2204,87671970395205343770998952919199548255954106127691302337381189583993146925409689382008161826802816783974102178102138839308394513)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60589359195431537 152915952019774314 138838483788825538 141379403677763162) (.w4 113651335333744558 127583393223083806 87051958497381034 253825027529973118)) (.seq (.w4 5845671928995146 259873586923504658 259317088084364806 161496738317931186) (.w4 57216726514115962 51722012785577906 160796890657660430 113648908547857454))) (.seq (.seq (.w4 69180075592712894 162626061455918878 270853396131811858 15415056541490378) (.w4 126319826770399726 333167767544208298 75229527554359694 24706376626278082)) (.seq (.w4 249040305083190714 64389511998933054 163334816786745118 161078962572955178) (.w4 161644751501201934 259879896424452790 259317088084364806 161496738317931186)))) (.seq (.seq (.seq (.w4 227679766383502714 72129979468810229 175010268768044834 161501187922399710) (.w4 104965283576880458 193586904285910857 160656883285431082 162345617147367946)) (.seq (.w4 36662294194098702 141378926743979030 266209260703914914 294360722684845386) (.w4 15415065004678902 249179578108285422 166141238666004010 227647854701255882))) (.seq (.seq (.w4 337563798747156954 20768677456156491 106754995520635798 324331807629051934) (.w4 177401762352925862 71709626720387482 72129979356354506 161078975457333726)) (.seq (.w4 266068201142164526 263820546084507570 104924107598667510 132934823541278810) (.seq (.w4 259876700737441702 166283037088484870 20769081168305354 138001454727464791) (.w4 324759272880931618 177400044459857382 66078211501132182 162345591379399126)))))) (.seq (.seq (.seq (.seq (.w4 36662294194098702 141378926810041830 294355856609713058 104924107598667510) (.w4 132934823541278810 259876700737441702 166283037088484870 162770818914910798)) (.seq (.w4 161642148749187398 66121736790809930 277050196207149925 278880324751655022) (.w4 104924107598667146 132928853643431858 20763854191009098 134337787610340750))) (.seq (.seq (.w4 140953733757738514 227644582011407846 337563794309582458 14013282312427847) (.w4 130400230073500562 168400318444805166 15414609950090618 74351526458760106)) (.seq (.w4 66500587271554858 263817337662282662 337564004990131730 130394036939955111) (.w4 266206653820771238 270853396003757274 15415056541490378 277008257208095214)))) (.seq (.seq (.seq (.w4 268742127686984550 266065263439970714 248898558287741846 333200060347911078) (.w4 263820168047168994 266206078217952666 4156057568481002 130394019704937674)) (.seq (.w4 55525107539582170 104955452554285550 67767366432658265 161078953983021526) (.w4 337564004990131730 135462210040272683 26248402836590406 14426694249287158))) (.seq (.seq (.w4 141231111341937586 75231783424430002 36670166783037918 126319826577457838) (.w4 70723790028738346 55527306505161194 161496738311770022 337564004990131730)) (.seq (.w4 270291613173259662 160652832976474030 162345599967498762 270854224939913742) (.seq (.w4 31078102190333130 176697031200802577 270290583403046070 36666022120852898) (.w4 108585404082358038 270853396080428838 197251640995942930 4152492498813326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168400318421601914 249178448413655922 161500569349196710 126319826470380922) (.w4 111120881322532238 34129869702501162 211589437398494 31042707440738698)) (.seq (.w4 277464385825480386 127581898384150210 208645291535439718 4152492591094698) (.w4 160516064158617210 162767868268843482 5840642428837194 259879896212898114))) (.seq (.seq (.w4 259317088084364806 55525107553211058 1231923636408814 123075352510271401) (.w4 101122035217535922 160795430244386590 337564004994322926 128432688552905311)) (.seq (.w4 248615257904582186 162486350340887338 162345617147630034 59462712200466958) (.w4 259873466739917770 141378926808337926 140948631165803426 270853396131814798)))) (.seq (.seq (.seq (.w4 337563794452061386 107315600195682742 325598135785950750 127583543546942854) (.w4 93381808353387366 162767868237389194 266632332249734190 141371848616640834)) (.seq (.w4 270853395956833186 263815108551318730 31036402197140146 337563794426496554) (.w4 266208814199275958 275782717224813427 107739961390468634 64107895254617034))) (.seq (.seq (.w4 113649003032939322 242567785154809706 141233817175270434 11334442466214770) (.w4 248895942638640346 134342056697071726 259317088109658550 337564004994320838)) (.seq (.w4 127588262397706274 141232026113220762 267334151287803754 31036672948903434) (.seq (.w4 253825027529968070 75935470749025226 263820545983971362 168400318546644714) (.w4 337563794346938154 31071655529611702 123779606951304305 75935470749025226)))))) (.seq (.seq (.seq (.seq (.w4 263820545983971362 168400318546644714 136586679721198234 15421056604374570) (.w4 174276453221997786 74664529903814554 64249749606828034 258326939184467454)) (.seq (.w4 270572131477164910 123783536748728002 75935470749025226 263820545983971362) (.w4 168400318546644714 136586679721198234 15421056604374570 217764337123794138))) (.seq (.seq (.w4 2468173945572906 141238588890227506 160797479007490518 166285248916034054) (.w4 75935470749025226 263820545983971362 168400318546644714 161497962379543194)) (.seq (.w4 270568802777507194 126319826484927402 315613548143222283 128571815505498682) (.w4 31040220443778570 75935470749025226 140950289079664674 161504198559207146)))) (.seq (.seq (.seq (.w4 270854371092012362 36672417352457418 262088859180014990 330386547622088158) (.w4 293652663135182530 64248628441455678 177401758063855570 132927663775482274)) (.seq (.w4 232715662580715130 160797479007490518 266632138970305030 266206078082421366) (.w4 259317088084364834 161500530701570738 315639472425477498 282956957352662077))) (.seq (.seq (.w4 52574533740727382 294643155416843550 161641972655530158 166148656038875830) (.w4 59463201747180746 139683883605237134 15414610022437358 52605384503925674)) (.seq (.w4 132930537154611125 31181851427406854 257627722966306666 163329168863595474) (.seq (.w4 160656513783500330 168538075227034074 36662461616299338 270853396004674958) (.w4 139683883642330314 315611421890776582 297634905128898346 282991269920841577))))))))
def a22 : List (Nat × Nat) := [(2367,10465911544133296362548996788592654),(2304,5753935287116940577671771846887202690393571373),(1769,8301890613316437565585),(109,34629378144),(2242,1277598553178411607405216784429),(373,1277598553178546723091558793221),(2114,1277606714239571429474628403205),(2010,5172611207062104377644874061947027)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160797483414658917 337564004994322962 14286974758199147 175993335263858126) (.w4 36670750877614966 259317088084368782 126316158612738738 136595364145070518)) (.seq (.w4 132893494334001646 130397077578121642 15411873977795590 126322197428375426) (.w4 40884693491024299 184577673643232702 46520000095654698 277041876888653746))) (.seq (.seq (.w4 136595364145078538 160797479007490518 263820168047038982 166286412855319962) (.w4 127297236615371978 161500530701569606 315639472425477498 101123731614141013)) (.seq (.w4 161223174615269802 168400455884935658 162486333172161934 160516068455158234) (.w4 248578047609737710 130401076303175478 14996146966173350 160516064158618410)))) (.seq (.seq (.seq (.w4 263817384907968986 270853396134036498 63124687136824522 126322197428375426) (.w4 70404387331441078 66503877300522350 36243882654499234 315604275079877514)) (.seq (.w4 270853396004668434 139683883642330314 15414610022437358 68752219483579147) (.w4 168397561083141470 193275829464016250 45255600269754926 124343858250321602))) (.seq (.seq (.w4 253823837734509918 11334442562162230 127298872875221710 168400318546644714) (.w4 125327203738127942 161500530671821578 25301384022926714 131803056609496913)) (.seq (.w4 71145272346085606 135463670351072058 232710195091151786 160934089002385830) (.seq (.w4 169382534515331546 36667254890631882 315607642319554306 337563794425316214) (.w4 253968650034712070 73960790957039034 64670832363374462 162767868182595502)))))) (.seq (.seq (.seq (.seq (.w4 168400318546648394 15414640020759930 132930326844704703 130395411277091910) (.w4 136586447583386538 263817578188047054 134334402944635510 139687096362540562)) (.seq (.w4 125330588427948526 45256917603820298 127581898424780246 69739740006257414) (.w4 249179702671515498 253824228536418990 263816328352174798 270853396004674958))) (.seq (.seq (.w4 63124687136824522 315604288053383042 162486333034926890 160516068455158234) (.w4 185394689229001198 111677162159016346 248615060350895902 255376245163892890)) (.seq (.w4 160797483266410338 161641934002655758 337564004994323126 125186466309545358) (.w4 45255570263546971 252978476563369470 274651684668246642 130393736296995754)))) (.seq (.seq (.seq (.w4 25267647188376666 161219695910129130 161360437549011466 253825027529970182) (.w4 266206078217952586 168400318546644714 161500530701569606 315639472425477498)) (.seq (.w4 45255570064481109 259313897034944986 15411208152748722 126322197428375426) (.w4 155730903685563655 253825834988020574 189506951578453014 48629941396636810))) (.seq (.seq (.w4 15411208212514562 126322197428375426 90987578771281155 135462231355887094) (.w4 159953032478531366 277046498389065838 166286507347745838 59462711988650150)) (.seq (.w4 48626050091257414 15411208212514562 33570102263613866 260437005099410186) (.seq (.w4 252976586830188058 126316158801873522 263820803644917774 270853396037702106) (.w4 45251159259684042 81039910550048378 153202494946350993 271977668142764286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 74801998805926106 127016938545423210 252976586685224194 274652294526995058) (.w4 166007918582895066 134342056573997686 40890023834623506 63122247595400394)) (.seq (.w4 139682427505413666 130394663916998150 155692228713189870 24700415161082886) (.w4 14853588237097898 166289088586777738 36803486869429450 139683883604051302))) (.seq (.seq (.w4 15414610022437358 333907931275756807 74943664008270938 255376245141081550) (.w4 45250879991908790 11334442562165806 259317088084364834 139683883605234354)) (.seq (.w4 15414610022437358 189508120006657287 88316228346940962 64255075233632010) (.w4 46092882742681646 302237654042217558 198938369154162862 162764002823573834)))) (.seq (.seq (.seq (.w4 168538075232803886 166148656038875850 42996425860645454 15412681563374950) (.w4 282960324608066166 33711896270278578 162486333305327402 160516068455158234)) (.seq (.w4 259317088084362502 161500530890707634 71671664500483450 173461044063964082) (.w4 248340259768572074 72131186399186086 70441073634379550 132931971623618522))) (.seq (.seq (.w4 35962222891696546 253825027528659422 127298181370682698 15412681563377222) (.w4 282960324608066166 33711896270278578 162486333305327402 160516068455158234)) (.seq (.w4 259317088084362502 161500530890707634 277011473941865850 14847932025217878) (.seq (.w4 32304164994090122 172623164731630398 34129869591482290 63130395033669418) (.w4 160797479007490518 166286412852171270 270853395900472718 161500530799615178)))))) (.seq (.seq (.seq (.seq (.w4 5111366608430458 257303380754366526 68189591861794546 113648607840635238) (.w4 87893488738572342 347410646895234486 266209926505239002 141374739347738346)) (.seq (.w4 2189035412195062 259309292631687278 5844460629986938 263817350690967470) (.w4 293624188596196018 111677153479822586 24144358497651870 249179101448441322))) (.seq (.seq (.w4 3879921102291006 259313785250841738 128853294525390234 15412668514508566) (.w4 168400455850987394 161505899483435482 249150180040451450 281125128129282714)) (.seq (.w4 182610660140715714 35824345932433346 134341983701110250 62702865476951570) (.seq (.w4 123783549601124226 36807605762728722 277043229753023534 337564004990128758) (.w4 113649213644768251 127720879388167722 263816328346407438 172583038008234674))))) (.seq (.seq (.seq (.w4 120964487597988350 66363298594624610 218075824205662834 160516064159142358) (.w4 162627122189636058 266206572003663178 168400318546644714 315608127754145666)) (.seq (.w4 249179500871225838 117027115200317379 30892963334000266 160797479007490518) (.w4 161500436304957958 88982362797712762 114639645958670110 52710387838421666))) (.seq (.seq (.w4 179233248133058094 35541917397877310 20762685956755982 315608127884428766) (.w4 88316907908042666 136593336704894914 139683870732256250 189512668244545030)) (.seq (.w4 15418500982706506 259313897056568678 337563794452061514 114074140529164791) (.seq (.w4 72270897206331166 168400455884935694 124909736146740602 137993796912612294) (.w4 113794829942720290 128557450 0 0))))))))
def a23 : List (Nat × Nat) := [(2010,77076031605449418958168211),(1879,67706339872996540965593230),(495,155966225802755732187275409),(1814,1277630289769023178653631144081),(1346,12987084341975846608928),(2242,283683865993292),(15,5517171963105483216534565592088587),(2244,1277598553879626593879030235147),(254,155956854523446581612773380),(125,10466154210607167287680918005841924),(513,227066265968787),(980,7741242203832378009600933799823756120060127554768148614630915944040269513332927881230)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111118653109112657 259313750888483894 168400455994121626 138033258983925114) (.w4 2466962712632441 216532230090722742 138002068841368734 162767868244852858)) (.seq (.w4 270853396134042954 63406544328790394 35822765548315410 189504941610043398) (.w4 48632548234563914 139682427648416970 161505899483434502 319269354287768954))) (.seq (.seq (.w4 281408664678109034 87476928471962674 315886385786718050 157842876422361010) (.w4 253825027528266058 266206443169586506 139690222982332854 161505899483434502)) (.seq (.w4 168400318449262274 81284859935040890 66359682197167242 265926570287237538) (.w4 66501132832020534 162627074944339390 337564004994322962 333622413665078758)))) (.seq (.seq (.seq (.w4 135467720507857614 263820168045338350 36812484800611054 15412002664946602) (.w4 166289797256380526 161500530799615178 26423641797502330 293654200548398901)) (.seq (.w4 64248619887299630 249181493527645342 130394530652815422 162767868221660986) (.w4 134334403182002342 277045600690707986 36807713201918582 161505899483434370))) (.seq (.seq (.w4 189126301613366602 637199238235241 68189591609744530 218080772037087994) (.w4 87898165860831506 24140535851581586 160796559757739146 15418878910995866)) (.seq (.w4 126316158806200042 263822053517757826 161502038303506554 168400318449262274) (.seq (.w4 82827350185059706 177970029524752110 109708499546349454 64109235313642426) (.w4 182469626239584034 110696642480641094 162627122189109182 15414639923368466)))))) (.seq (.seq (.seq (.seq (.w4 121675472412675818 263817350690967470 123817583118717618 132930326655212665) (.w4 249176438462027958 189084983895723454 270853395905447942 315608127754145666)) (.seq (.w4 259313897056571886 159249349618766514 72098549806600634 74950561840826146) (.w4 232856967098469814 127305182167368346 259317088084361654 141233924427813554))) (.seq (.seq (.w4 222621823835513610 74101532703399057 168400318546642818 15414640020759930) (.w4 160659649221396355 162345599967498762 106372658454008334 233563106912964257)) (.seq (.w4 88036528212741070 169384359958480830 141231188649251522 159953230277714698) (.w4 36807592850035118 34129311268407030 126316158685613866 134339702986704674)))) (.seq (.seq (.seq (.w4 168400318546645486 255795651821282682 24136545869437866 64247705085215882) (.w4 160656011227367298 162345599967498762 134334402939523598 141233924427816466)) (.seq (.w4 259313897056576266 36807592849642162 337563794471325618 331508384492851519) (.w4 211121386365322 61293055342085986 128425606028003722 87048617086094138))) (.seq (.seq (.w4 134342056814124670 259310241839783442 138838565318754742 102532691356751730) (.w4 141235208738643490 108444666648273674 141374155129688594 126322197428375426)) (.seq (.w4 265788353960255103 194995614807690946 138845914123276886 271417677383145330) (.seq (.w4 108441363763631974 263817565296988634 270853395920257614 166289797428875182) (.w4 36807713117248714 15416525395134198 126322197428375426 55668008648413502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85502330071483150 183881644029054362 249179101205960498 66502442573168702) (.w4 74101760290655674 62703290707019554 277042869137510322 168538075227034074)) (.seq (.w4 5845680516304438 134334403182003782 139687096362540562 161505899483434502) (.w4 318563283140060538 204564003171403618 161500367448382862 337564004990131730))) (.seq (.seq (.w4 130360361032156182 200064947631498910 263816135162794478 172581410215629490) (.w4 258042900256462026 162486350340886314 162627122189636050 126316158801871438)) (.seq (.w4 249180651902013358 163329168863595110 337563798747157010 189929218900201946) (.w4 111683312612609514 121673964689887750 5848656788916282 270853395900472718)))) (.seq (.seq (.seq (.w4 315608127793339594 153056685382767086 286756610879882262 266205592993732406) (.w4 139689870922157802 128002358468480518 124908233948860742 141238352517860390)) (.seq (.w4 102532691409969930 263817354956706286 210757736857932466 337563532362058762) (.w4 249146920158433810 347836681872678874 109427209174454058 259313755329334522))) (.seq (.seq (.w4 126316158568301134 52709318438489134 271413859249753642 141234736106376202) (.w4 160797547732603374 168400455852565258 284255665384531322 106331018774649769)) (.seq (.w4 20766693294939410 93524740521532814 52853358709769690 152913241851633186) (.seq (.w4 160797547732602798 168400455852565258 141372720495137094 161500530657140622) (.w4 306000093713212794 211180838293938426 62700159654759518 177966447677870002)))))) (.seq (.seq (.seq (.seq (.w4 102530608390151714 155589959918619658 162767812317352258 166008004576350902) (.w4 15415894144782962 315608127754145666 293614709603373550 64109402958796622)) (.seq (.w4 177401762358560550 141231192814322082 162626267470963466 270857347406434834) (.w4 266215260859997386 134369587424726534 129690619892794189 130683328651923050))) (.seq (.seq (.w4 125890626155388730 63546792111317182 43841516743105078 106187743044895578) (.w4 82123547938987102 196400644652597258 153475745087293214 44262058342945050)) (.seq (.w4 113789727759074590 116891986992373942 127581889906543702 161501230873776598) (.w4 39341198323424666 266206907040990566 15411994217352738 166286077951280194)))) (.seq (.seq (.seq (.w4 128714215004773578 160801125403135722 168400455846662674 315467019968030074) (.w4 125334947799695874 200066455156759466 161499676206240874 40610889357790774)) (.seq (.w4 155171535590588854 128714215004770934 166149588173262210 134338663698472138) (.w4 168538126716176166 64109394281697778 337563828915740826 187255382613135890))) (.seq (.seq (.w4 125326817329488630 265927382162282458 161219695721911306 169241986005930474) (.w4 266205592977477174 166286077951279542 168400318449131694 64109394257056054)) (.seq (.w4 82263920395886746 162767889693607718 160802882075562678 316035640211836059) (.seq (.w4 112667963864580174 161501170711858250 155171535569231178 168400318449258218) (.w4 315467118596433274 51862316655510786 161503872129898710 16876638))))))))
def a24 : List (Nat × Nat) := [(1998,633901773453711285276537675921),(755,19997410081724500115514),(954,34629378124),(1989,2323997612436185235),(375,155960839709271679072100417),(806,10466357257257715848199891244007489),(800,6111106569244399007198784760115426215810572320),(128,27521977232897418410542685483636127813981031053396671463817227)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 38351435913560577 294357531543543490 155027482593268338 163329168863596266) (.w4 337563798747157010 3874233390305754 266632100457423610 134338668094620086)) (.seq (.w4 337564004990128758 310679034447700727 2326852340747874 277042216374702554) (.w4 259313896923664698 136841505581896370 215548111454545178 95916216890493254))) (.seq (.seq (.w4 63407566526417030 314904917097383266 216527299619791486 125327285400182634) (.w4 113508450218089642 52854788933486610 5848871667700182 126320019774833862)) (.seq (.w4 15411994217221666 128567623658704334 166149588173262210 134338663698472138) (.w4 113647903478319446 162631129303551278 163329168863594786 161642148751023894)))) (.seq (.seq (.seq (.w4 132190197569627514 125328316292735750 129273991058103210 133638644210795022) (.w4 20767045442671062 277042216244020318 259313896923664698 67802353356313266)) (.seq (.w4 133915544841033601 280427561007651754 67768508870891062 128005704275532342) (.w4 127305182167375378 166286077951279542 121671486729293262 259313892777729354))) (.seq (.seq (.w4 113649621537591986 106472873048999710 280002217493595942 337563798747157010) (.w4 3879181449925082 281271985940008426 40610889326595174 166286077951279542)) (.seq (.w4 134337860681272782 64109394377641346 162767868378423450 160796435453256158) (.seq (.w4 337564004990131730 44263247950417523 42160896048563982 4293706760388614) (.w4 130119670049082910 108580937487819230 128567408872591906 168538075227034074)))))) (.seq (.seq (.seq (.seq (.w4 166007918550523290 266206907037064722 40607492120579590 155171535590588854) (.w4 320533424574370422 337564004873735754 51588503852713751 4296722088272462)) (.seq (.w4 266213096166596458 160801889907450774 153623006803205650 139968360680066594) (.w4 15411994190612246 259313896943066818 39340227855979186 51588503852720719))) (.seq (.seq (.w4 266632100462270202 38351435913561182 134339007283535554 160796435463212494) (.w4 337564004990131730 263673481913994823 87050060004004106 139971470432739918)) (.seq (.w4 161501175171977486 126313096494521674 38351435913563682 259313896943066818) (.w4 134337860681272782 153652100993979058 63157874234168781 132086382733630381)))) (.seq (.seq (.seq (.w4 75367594574286538 153476157466150994 11337418732409486 155171535569225062) (.w4 320533424574370422 337564004873735754 130780658015864598 72975044211447546)) (.seq (.w4 173184306390178730 39344393809891814 38352204922815846 124346645610307266) (.w4 64389666637685654 161642148751543310 113652481961431514 293650725914348646))) (.seq (.seq (.w4 259309168337686058 162630304624479978 63829590143210002 120227657252934126) (.w4 56231784280430454 87891427145882470 130819526555670098 127157766055331918)) (.seq (.w4 156853307602439882 253824391804424558 50173092994551350 40607496544912966) (.seq (.w4 153618896585952718 108580937326595350 160797513372865058 113652481955008078) (.w4 293650725914348646 259309168337686058 162630304624479978 263817350456480274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128954425208017586 130678698610198606 127164534921955170 44967553870398806) (.w4 128848892291392210 110974977823414610 293652083080365862 11339136834540066)) (.seq (.w4 161078962572954726 161641934002655758 270857433401070262 127305182193321054) (.w4 277042916220404866 124349484594041146 168396504483308438 11369240200947066))) (.seq (.seq (.w4 130824504368635325 137007951667594414 127157534116086898 163329168863599770) (.w4 162767812581199402 266635222762328562 39336306488709742 40607492249945446)) (.seq (.w4 155171535590588854 320533424574370422 337564004873735754 127191850989061910) (.w4 167125898477244213 15412238896664094 259313896943066818 134337860681272782)))) (.seq (.seq (.seq (.w4 153616916621890226 228208725858353475 153757263013944542 495899194625462) (.w4 42437337299359050 320116426076915130 263395309773593514 11333480285669122)) (.seq (.w4 320533424392311054 161501235167170122 166008004487614962 127298542165237266) (.w4 38351435913564466 259313896943066818 128743717333701298 134900952229681885))) (.seq (.seq (.w4 263817578188050906 337564004990131730 40009801251753706 46523955518177286) (.w4 218361817566089934 51588327764202826 40603965984277758 166286077951280194)) (.seq (.w4 127587494703073198 15414854762701706 337563828811799962 57918644419531282) (.seq (.w4 69182090014300266 162626061455918878 223709842021093906 212392850162922) (.w4 154886671885993074 38352166058004974 320112491912568514 266627642113203402)))))) (.seq (.seq (.seq (.seq (.w4 173143630024610482 27240750733788918 40606650436355430 168400318308749034) (.w4 269305269580965242 27236816551087706 108580937465929034 168538109554004514)) (.seq (.w4 249177095524913650 10345405987887318 44263273821446826 212392850170762) (.w4 40610902243083378 154886671884681654 166285442182618818 27278190004739274))) (.seq (.seq (.w4 305052777566117017 93664653481549330 108580937312836658 259318591316628002) (.w4 168538109683502826 15414639922582002 44969555591500466 48632346362159583)) (.seq (.w4 157142934143312350 44268767170331866 40039821918806214 161500994653848682) (.w4 277042916242687106 259318591352672570 168400541647048426 87899148475409786)))) (.seq (.seq (.seq (.w4 169381821516553370 320533746680925902 157142934143312350 5848871677002970) (.w4 293650725875424654 64390650301846030 162766798822902798 127301965368070838)) (.seq (.w4 223709842022272586 212392850162922 154886671885993074 38352166058004974) (.w4 320112491912568514 266627642113203402 303190562528105138 223710451874861510))) (.seq (.seq (.w4 211121304182982 162623381160133754 154882806533001710 155171535590589570) (.w4 134341846410531446 337564004996940214 118434507070932063 47641085154100006)) (.seq (.w4 76778834822893082 110698940423280378 135889576348945858 201052403660168106) (.seq (.w4 66505848746737730 241579693605459638 46523521815091938 117875396807951454) (.w4 113649144750999614 64107890953226390 72059914 0))))))))
def a25 : List (Nat × Nat) := [(448,871547570167862402791196074016),(914,34630262931),(549,92580125384470950326244838827769616304837224550976998134976367437356441307372047760475892908420680252919966192331733900281888779)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 163334816757648397 160797483449257514 161504014012846606 266632315063046850) (.w4 270854366794419766 266206683700199590 40607496415546886 134338668094620086)) (.seq (.w4 337564004990128758 189788537147854410 129275532946901430 69177777788620538) (.seq (.w4 293652078785398562 161078962572956194 168538075227034126 266206443387559242) (.w4 128704903437684230 155171535558479290 56511202003193578 69217961534627018)))) (.seq (.seq (.w4 129275533005885149 314763290393124370 43421434465685770 294635445848179934) (.w4 167130468418392374 162622638134724166 38353076672078482 259313896943066818)) (.seq (.w4 269621943177384626 70023194801147573 81561624501096046 48632853246712926) (.seq (.w4 127719388831878662 128427886742151922 38355666458969694 349389042042079010) (.w4 294635445848179934 15412105896857910 311386767634538178 162626267405291050))))) (.seq (.seq (.seq (.w4 167129540798647882 337564004990125638 92960003842417395 136308438749615846) (.w4 204141687599080178 161225455220760046 126320019774837226 4296266643473538)) (.seq (.w4 353181643640386 166145336184341890 44263664672772378 127588035960701366) (.seq (.w4 155171535590590382 337564004990128758 128853753053941482 246645847970618082) (.w4 241583284085919182 44263454362242810 4294604490089106 128706157533926030)))) (.seq (.seq (.w4 134338667874426562 48632926275043766 161501235167171030 259317088114122058) (.w4 129092946493248178 111683780623145470 249184345534305974 64251587764358218)) (.seq (.w4 64389666605042698 161642148751543310 123641704192086490 277049882941002010) (.seq (.w4 128006357188809018 293650725916843338 49333220849421866 259313892548870146) (.w4 337563833101390514 142218640251982955 48485372615136362 215038320510746)))))) (.seq (.seq (.seq (.seq (.w4 58344702206747010 153483325942600134 319967918915129626 263816328345226786) (.w4 42015206332244166 293650725916838994 49333220849421866 196263394792641138)) (.seq (.w4 266628655600436334 259313896943066818 337564005047143886 200061009215786067) (.seq (.w4 123643203027668606 160373690152985146 44833984932287822 110971571854311498) (.w4 263817337662280150 154890614669516306 64247833851925102 293650725916838922)))) (.seq (.seq (.w4 108580937282818574 155031335056249378 168538109589915002 39905067430384114) (.w4 277049882688290818 320537543361368378 295726914390004402 2041391515762810)) (.seq (.w4 75439107674582 38355696627549542 259313896943066818 263078454201488050) (.seq (.w4 136167233184665238 58339870200897922 319828255246979526 153478416617775382) (.w4 40612435550605594 161498533632615302 166004594401549642 293650725916837034))))) (.seq (.seq (.seq (.w4 49333220849421866 196263394792641138 266628655600436334 259313896943066818) (.w4 74284511115420566 133915832680388653 300273148976762606 267053462474137010)) (.seq (.w4 39899763244342602 42015206332244166 166286077951280194 127583517604775718) (.seq (.w4 71874274599094 168538109589914982 270853241417044466 160838066453945546) (.w4 127727248704217885 258191037833744110 160795988583980130 124343836682817114)))) (.seq (.seq (.w4 169241986005934998 270854362499452470 293650725916837034 49333220849421866) (.seq (.w4 196263394792641138 266628655600436334 259313896943066818 50565933411668658) (.w4 154041894768546146 38352513949703578 127583607842479810 154890614811723374))) (.seq (.w4 155031334976557678 166142088914732410 39944563956718794 156861609624405405) (.seq (.w4 57914694358995294 50744001519097290 42015206332244166 166286077951280194) (.w4 49333220849421866 259313892548870146 5140316492466 0)))))))
def a26 : List (Nat × Nat) := [(345,4227219),(1196,9865773133)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : ReplayFast.Good4 f s26) : ReplayFast.Good4 f s27 := ReplayFast.splice4 h ok26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s27 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  have h7 := step6 h6
  have h8 := step7 h7
  have h9 := step8 h8
  have h10 := step9 h9
  have h11 := step10 h10
  have h12 := step11 h11
  have h13 := step12 h12
  have h14 := step13 h13
  have h15 := step14 h14
  have h16 := step15 h15
  have h17 := step16 h16
  have h18 := step17 h17
  have h19 := step18 h18
  have h20 := step19 h19
  have h21 := step20 h20
  have h22 := step21 h21
  have h23 := step22 h22
  have h24 := step23 h23
  have h25 := step24 h24
  have h26 := step25 h25
  have h27 := step26 h26
  exact h27

def outDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 41 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e41912311461d8c0717e62a3c542099a12c824b03e2853c0a701390216042b08100f301e30386066006680cb0014 else 0x2898512ca2514492890511ca2314452888510ca211441288050f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c) else (if page < 3 then 0x2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d else (if page < 4 then 0x2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d else 0x2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd))) else (if page < 7 then (if page < 6 then 0x2a9c5534aa6154b2a945524aa415472a8c5514aa215432a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d else 0x2b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa15532aa45544aa8154f) else (if page < 8 then 0x2b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac89590 else (if page < 9 then 0x2c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc4577caef15dc2bb65768aec95d82bae5758aea95d42ba65748ae895d0 else 0x2ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a9614)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a9654 else 0x2da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a9694) else (if page < 13 then 0x2e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d4 else (if page < 14 then 0x2ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a9714 else 0x2f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa9754))) else (if page < 17 then (if page < 16 then 0x2fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca9794 else 0x30266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d4) else (if page < 18 then 0x30a8614cc29185130a0613cc27184d30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a9814 else (if page < 19 then 0x312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b1855 else 0x31aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d6 else 0x32aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916) else (if page < 23 then 0x3340667cccf199d3338666cccd19993330665cccb19953328664ccc8998d33146620cc3998633086608cc0197e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab9956 else (if page < 24 then 0x33c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599a93350669ccd319a53348668ccd119a1 else 0x34426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e2))) else (if page < 27 then (if page < 26 then 0x34c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a22 else 0x35426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a62) else (if page < 28 then 0x35c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa2 else (if page < 29 then 0x36426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae2 else 0x36c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36966d28da49b48368e6d18da29b4436866d08da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb0d959b2a36526ca0d939b26364a6c90d919b22)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b65 else 0x37d26fa0df39be637ca6f90df19be237c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb9376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7) else (if page < 33 then 0x385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea else (if page < 34 then 0x38d671a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b else 0x395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3d1c7938f071d8e3a9c7438e671c8e389c7038de71b8e369c6c))) else (if page < 38 then (if page < 36 then 0x39e073bce771ced39d673a8e749ce839ce7398e729ce439c67388e709ce039be7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf else (if page < 37 then 0x3a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d153a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf1 else 0x3ae275c0eb79d6e3ada75aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d31)) else (if page < 39 then 0x3b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc1d773aec75d4eba1d73 else (if page < 40 then 0x3be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc87788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db4 else 0x3c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df5)))))) else (if page < 61 then (if page < 51 then (if page < 46 then (if page < 43 then (if page < 42 then 0x3cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3d3c7878ecf1d1e393c7078dcf1b1e35 else 0x3d807afcf5f1ebd3d787aecf5d1eb93d6e7ad8f5a1eb23d627ac0f579eae3d5a7ab0f559eaa3d507a9cf531ea33d447a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d0e7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e77) else (if page < 44 then 0x3e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b0cf611ec1 else (if page < 45 then 0x3e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e0e7c18f829f04 else 0x3f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f45))) else (if page < 48 then (if page < 47 then 0x3f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f85 else 0x4008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc5) else (if page < 49 then 0x408e8119022a0444086810501f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d0032005 else (if page < 50 then 0x4134825d04b20954128824d04920914120823d046a08a41128221043a08641068209040207f40fc81f503e207b40f481e503c207640ea81d1039a07240e281c1037a06d40d681a9034a06840cc8195032205f40bc817502e205b40b4816502c205740a8814d0292051409e8139026a04c40968129024a048 else 0x41da83b1075a0ea41d283a1073a0e641ca839107120e041be837906ea0db41b4836106b20d541a68349068a0cf419c833506620cb4194832506420c6418a830d05fa0be417a82ed05d20b9417082dd05b20b5416682c9058a0af415c82ad05520a94150829d05320a54148828d05120a14140827904e209b)))) else (if page < 56 then (if page < 53 then (if page < 52 then 0x42ac854d0a92150429e85390a5a14a429285150a1a13f427a84e909ca138426e84d909aa132426084b9096a12c424e8491091a1224242848108fa11e423a847108da11a4232846108b211542268449088210f421c8435086210a4210841d083210542088409080a0f841ec83d1079a0f241e283c1077a0ee else 0x433c86750ce219b433486650cc2197432c86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642c8858d0b1216042be85790ada157) else (if page < 54 then 0x43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f else (if page < 55 then 0x443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a2044406880910021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df else 0x44c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888c9118a230445e88b9116a22c445688a9114a228444e8899112a22444468889110a220))) else (if page < 58 then (if page < 57 then 0x45408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d1312261 else 0x45c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a1) else (if page < 59 then 0x46408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e1 else (if page < 60 then 0x46c68d891afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d1912321 else 0x47488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a364))))) else (if page < 71 then (if page < 66 then (if page < 63 then (if page < 62 then 0x47ca8f911f1a3e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a5 else 0x486e90d9219a431486090bd217242d485690a92142427484c9091211a4204838906d20ca418482e905520924114820903d207240c48169029204a408480c9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e6) else (if page < 64 then 0x490c9215242248349049205240247f48fc91f523e247b48f491e123ba47648ea91d1239a47248e291b9236a46b48d491a5234246748cc9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45548a69149228a44d48989121223a446488a910d2212441488090fd21f243d487890ed21ca438 else (if page < 65 then 0x498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b491492252442487 else 0x4a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7))) else (if page < 68 then (if page < 67 then 0x4a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d529a25334a6494c5298252f4a5c94b5296252b4a5494a529425274a4c949529225234a449485290251f4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a1494252842507 else 0x4b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a42547) else (if page < 69 then 0x4b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c42587 else (if page < 70 then 0x4c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e825cf4b9c97352e625cb4b9497252e425c7 else 0x4c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a608)))) else (if page < 76 then (if page < 73 then (if page < 72 then 0x4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a648 else 0x4d9a9b31365a6c94d909b1d36226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b34d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba6964d2a9a51349a6924d229a41347a68e4d1a9a31345a68a) else (if page < 74 then 0x4e289c49388a7104e1e9c35386270b4e149c21383a7064e0a9c11381a7024e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ed4dd89bad37526e94dd09b9d37326e54dc89b89370a6e04dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da49b4536826ce else (if page < 75 then 0x4eb49d653ac27574eac9d553aa27534ea49d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e4e5a9cb1395a72a4e529ca1393a7264e449c85390271f4e3c9c7538e271b4e349c6138ba716 else 0x4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f0e9e193c2a7844f069e093c0a77f4efc9df53be277b4ef49de53bc27774eec9dd53ba27734ee49dc53b8276f4edc9db53b6276b4ed49da53b427674ecc9d953b227634ec49d853b0275f4ebc9d753ae275b))) else (if page < 79 then (if page < 77 then 0x4fe69fc53f827ef4fdc9fb53f627eb4fd49fa53f427e64fc89f8d3f127e14fc09f7d3ef27db4fb29f613eba7d64faa9f4d3e8a7d04f9a9f313e5a7c94f909f153e227c34f849f053e027be4f7a9ef13dd27b94f6e9ed93da27b34f649ec53d827af4f569ea93d4a7a84f4e9e8d3d127a14f409e7d3cf279d else (if page < 78 then 0x5082a10141fa83e507aa0f141da83a5072a0e141b28345066a0c5417a82e505aa0b141528295050a09541228235042a08140fa81e503aa07140da81a5032a06140ba8165028a049408a810501ca035406280b5014a0254042807500ca01540228035004a0053ffa7fe4ffa9ff13fda7fa4fee9fd93faa7f4 else 0x511ca235446288a5112a21d44328855108a20d441288150fea1f943e287b50f4a1e543c287750eca1d543a287250e2a1c1437a86e50daa1ad435286950d0a19d433286550c8a18d431285f50bca17542e285b50b4a16542c285750aaa14d429285150a0a13d427284d5096a1254242846508aa111421a842)) else (if page < 80 then 0x5230a45d48929115220a439486a90a5212a419482290351fea3f147ca8f751eca3d547a28ef51dca3b147528e151bca37146d28d751a8a34946828ca518ea319462a8c25182a30145fa8bb5174a2e545b28b1514ea299452a8a45144a27d44f289d5138a26d44d2898512ea25944aa8945126a249448a890 else (if page < 81 then 0x62ecaea54dbaeea61fec609848b2a865cec4797d9b12861bcc239636b2b358cac1798c8b05d5732bd654f0b3065404a74d70ab29a5564c46d76c31c65c78c8cd8062ada5cc0c7ad7b6aef753f6c255502acda60c8c1097fc2b525282a4d5499a92b5254a4a54942927524ca49549229225242a47d48ea91c else 0x5ca8ac055b42c9b)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10664 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10664)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 4, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5188) : wantedMask i=outRhs i := by
  by_cases he0_41 : i<2624
  · by_cases he0_20 : i<1280
    · by_cases he0_10 : i<640
      · by_cases he0_5 : i<320
        · by_cases he0_2 : i<128
          · by_cases he0_1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · have h := outPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
          · by_cases he2_3 : i<192
            · have h := outPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
            · by_cases he3_4 : i<256
              · have h := outPg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases he5_7 : i<448
          · by_cases he5_6 : i<384
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
          · by_cases he7_8 : i<512
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · by_cases he8_9 : i<576
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := outPg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
      · by_cases he10_15 : i<960
        · by_cases he10_12 : i<768
          · by_cases he10_11 : i<704
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
          · by_cases he12_13 : i<832
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · by_cases he13_14 : i<896
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := outPg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
          · by_cases he17_18 : i<1152
            · have h := outPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · by_cases he18_19 : i<1216
              · have h := outPg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := outPg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
    · by_cases he20_30 : i<1920
      · by_cases he20_25 : i<1600
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases he22_23 : i<1472
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · by_cases he23_24 : i<1536
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_27 : i<1728
          · by_cases he25_26 : i<1664
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
          · by_cases he27_28 : i<1792
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · by_cases he28_29 : i<1856
              · have h := outPg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := outPg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
      · by_cases he30_35 : i<2240
        · by_cases he30_32 : i<2048
          · by_cases he30_31 : i<1984
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
          · by_cases he32_33 : i<2112
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · by_cases he33_34 : i<2176
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := outPg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
        · by_cases he35_38 : i<2432
          · by_cases he35_36 : i<2304
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · by_cases he36_37 : i<2368
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
          · by_cases he38_39 : i<2496
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · by_cases he39_40 : i<2560
              · have h := outPg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := outPg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
  · by_cases he41_61 : i<3904
    · by_cases he41_51 : i<3264
      · by_cases he41_46 : i<2944
        · by_cases he41_43 : i<2752
          · by_cases he41_42 : i<2688
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
          · by_cases he43_44 : i<2816
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · by_cases he44_45 : i<2880
              · have h := outPg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := outPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · by_cases he49_50 : i<3200
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := outPg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
      · by_cases he51_56 : i<3584
        · by_cases he51_53 : i<3392
          · by_cases he51_52 : i<3328
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := outPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
          · by_cases he53_54 : i<3456
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · by_cases he54_55 : i<3520
              · have h := outPg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
          · by_cases he58_59 : i<3776
            · have h := outPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
    · by_cases he61_71 : i<4544
      · by_cases he61_66 : i<4224
        · by_cases he61_63 : i<4032
          · by_cases he61_62 : i<3968
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · by_cases he64_65 : i<4160
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := outPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
        · by_cases he66_68 : i<4352
          · by_cases he66_67 : i<4288
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases he69_70 : i<4480
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
      · by_cases he71_76 : i<4864
        · by_cases he71_73 : i<4672
          · by_cases he71_72 : i<4608
            · have h := outPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
          · by_cases he73_74 : i<4736
            · have h := outPg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases he74_75 : i<4800
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
        · by_cases he76_79 : i<5056
          · by_cases he76_77 : i<4928
            · have h := outPg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases he79_80 : i<5120
            · have h := outPg79 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
            · by_cases he80_81 : i<5184
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
  intro f
  dsimp only
  intro hr hi
  have h := CollectiveLeaf.allReplay (CollectiveLeaf.seedInit f hr hi)
  intro i hiOut
  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)
  rw [CollectiveLeaf.outEq i hiOut]
  unfold CollectiveLeaf.outRhs
  split
  · exact hr _ (by assumption)
  split
  · exact hi _ (by omega)
  exact h _
