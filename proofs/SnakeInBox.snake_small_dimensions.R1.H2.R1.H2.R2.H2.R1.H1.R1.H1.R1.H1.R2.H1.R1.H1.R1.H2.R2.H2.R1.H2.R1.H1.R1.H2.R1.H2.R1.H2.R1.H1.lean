import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4000fc03740dc036c0da03640d8035c0d603540d403440d003380c803180c503100b202bc0ad029c0a2028409a0254094024c09202440900228089021c08601fc07901bc06e01b0065018005d01680570154054013c04c0120045010c04200fc03e00f003b006c01a00640180058014 else 0x7741d507281c907201c707181c207041c006fc1be06ec1ba06bc19a06641970658194064818e063418c062c184060c18105bc16e05b016b05a8164058815e0570157053c14d052c143050013e04e813804d412e04a812704981240484120047c11a043010b042810904201060408101) else (if page < 3 then 0xaac2aa0aa42a80a9c2a20a842a00a7c29d0a602970a582950a5029309c426d09b026b099c2660984256093424008b8229089c2260884220087021b085c216084420f083820b0824208081420207fc1fc07ec1f907d81f507cc1f207c01ee07b41ec07a81e507901e307881e0077c1de else 0x10b042b103040b102840910203fc0fe83f90fe03f70fd83f50fd03f10fc03eb0f783d80f583d50f403cb0f203c70f083c10f003bf0ee03b20ec43af0eb03aa0ea438a0e243880e1c3860d0033d0cdc2df0b642d70b582d50b502d30b482d10b402cf0b382c10af82b70ad82b50ad02ac)) else (if page < 6 then (if page < 5 then 0x13a84e913a04e713984e4138c4e213844e0132c4be12f44bc12ec4ba12e04b712d84b512d04b312c84b112c04ac12ac4961250493123c48e1220486121048311f847d11f047b11e847911e0472117c45b1168458114c44f113044a1120445110c442110043e10f043910d843410c842f else 0x17645d817485d117405cf17385ca17245c817085bb16cc5b116b45aa16a45a6168c5a2168059f16505901614581160057815dc57615a854d1518541150053f14f853d14f053b14e853914e0537148051d146c5171454512143850c1428509141c5061414502140450013b84ed13b04eb) else (if page < 7 then 0x1a9c6a61a546941a446891a0c67c19d06671990662198465e197065b1964658195c65519506531948651193864d193064b19286491920646190864018fc63e18c863118c062f18b862b18a862918a062718986251864618183460c182c60318005fd17e85f917d05f317c85ed17a45dd else 0x1d7c7591d587551d0c7381cc472a1ca47271c987251c907231c847201c7c71e1c7071b1c687191c607161c547141c4c7121c4470b1c247081c087011bfc6fe1bf06f01bbc6ee1bb46ec1ba46e81b946e41b886df1b646d71b486cd1b306cb1b286c51b046bb1ae46b71ad86b31ac46aa))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1fa87e61f907e31f807dc1f6c7da1f647d81f5c7d61f547d41f4c7d11f3c7ce1f307cb1f287c91f207c51f107c31ef87bd1ef07bb1ee47b81ed47b41ecc7ae1eb47a81e787961e547941e4078f1e3878d1e287891e207841e087801df87791de07741dcc7701dbc76a1da47631d84760 else 0x23388cb22f88bd22f08bb22e48ab22a4899225c894224488c2214884220c8812188861218085f211883820dc83620d483420ac82a20a4828209c8262094824208c8222084820207c81d2068818205c816204c811203880c1ff47fc1fe87f91fd47f31fc87f11fc07ef1fb87ed1fb07eb) else (if page < 11 then 0x27809df27749dc276c9da27609d727589d527509d026fc9b926dc9b526d09b226c09a0267c99e267499c266c99a2658995264898d25f097325c897025bc96e25b496b2598965259095b25609562550950253493d24e092e24a891d23e88f823c48ef23b88e523908e323888e0237c8d7 else 0x29aca6a29a4a682994a64298ca622984a60297ca5e2970a5b2968a512938a4c2928a46290ca4128fca3d28eca3928e0a3628d4a3328c8a3128c0a2f28b8a2b28a4a28289ca222884a1d2854a14284ca122844a10283ca0e2834a0c2828a0627e49f427cc9ef27b49ec27a09e6278c9e2)) else (if page < 14 then (if page < 13 then 0x3300cbf32b0ca431d4c7331c4c6f31b4c693124c373090c0f2fe4bdf2f14baf2e54b732d44b2a2ca4b282c98b252c8cb142c3cb0a2c10afe2bdcaf22b88ae12b34ac42af0aa92a3ca8e2a34a8c2a2ca8a2a1ca862a14a842a00a7f29f8a7d29d8a7529cca7229c4a7029bca6e29b4a6c else 0x3b6ced63aa8ea93aa0ea73a98ea53a84e9e3a74e7e39f4e6c39ace58395ce423904e2b38a8e113840df537d0dd53750dd33744dd03738dc136f0db736c8dac369cda23648d9135b4d6c35acd6935a0d663560d533538d48350cd3e34e4d283450cfe33f4cfc33e8cf933dccea3368cd5) else (if page < 15 then 0x41b506b41a906941a1066417d05e417505a4085020407d01d407101a3ff8ffd3ff0ffa3fe4ff73fa8fd83f5cfd43f4cfd13f10fac3eacfa83e9cfa53e5cf913de0f773dd8f743dccf713d88f5c3d5cf3d3cf0f3b3ce4f383cd8f293c90f1f3c68f153c04f003bf4efc3be8eed3ba0ee0 else 0x470d1c246e51b746d51b346a91a846951a34681199465d196462d189462117e45f117945d516c45ad15e457114f4535143450513b44cd13144991244465117443110a43fd0fe43d10f243a50e743990e243710da433d0cd43190c343050ba42cd0ad42a50a642950a2428107341c9071)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x4bed2f84bd12ef4b9d2e34b5d2d34b2d2c44b012b94ac92b14ab52a74a8d2a24a852984a592934a352854a0d27549cd26a498526049612504931242490123948dd222488521e4875219484520f483520b48011fe47f11fa47c11ee47b11eb47851df47751db474d1d1473d1ce471d1c5 else 0x4fdd3f64fd53f14fc13ed4fb13eb4f993b54ec53af4ead3a84e9139d4e713974e513934e4938d4e293884e193824dfd37d4ded3794dd13714dbd36d4da93654d913624d8135c4d593544d493484d1d3444cfd33b4cdd3304cb13284c9d3224c7d31e4c753164c513124c213064c152ff) else (if page < 19 then 0x526d49a5265498525d4965255494524d491523d48e523148b522948952214865211482520147f51f947d51e947851d547351c9461516d45a5165458515d456515545451254435109441510143c50e943950c543050bd42e508d4225085420507d41e507541850193fc4fed3fa4fe53f8 else 0x566958d561557155c156e55715585551553554554f553554c54f153554cd53254bd52b5491523548951e547151a5459514544d5125445510543d50e543550c542d506540550053ed4f853c94e953594d553514d3532d4ca53254c853094bf52e14ad52ad4a9528d4a2528549e527549c)) else (if page < 22 then (if page < 21 then 0x5d497515d3d74e5d197435ced73a5cb97265c8d70a5c1d6f35b456c75ad96ab5a9969e5a6d69a5a616965a3d6895a1d68259fd67e59ed67959d167359b966c599d664598d65e597565b5961655595164c5925647590563e58dd63658cd63158996255891623580d5fd573d5bb56c159b else 0x64859206471917644190b641590463d18f163c18ea63818dd63398c162f98bc62cd8b0628d8a161e987961b18686195864618585f614183f60e180c6029808600d7ff5fb17d45f497c45f097be5eb57ab5e957965e517915e1d7815ded7795de17775dcd7685d8d75e5d7175b5d65753) else (if page < 23 then 0x6a41a8669e5a7369a9a696991a5b6961a546919a3f68eda2f68b5a2c68ada226881a1f6875a176851a0768099f667c19ed67ad9e967a19e667919e167619d567519d0673d9cb66c59ad66a99a9667199b65e596c65ad96965a195c656d95965519506525944650993c64cd9306491923 else 0x6e35b8c6e29b896e1db7c6dddb766d71b596d55b546d49b516d3db4b6d29b496d1db466d15b446d05b3e6cf1b3b6ccdb326cbdb2e6cb5b206c7db1e6c75b186c55b146c25b076c19b056c05b006be5af86bc5af06b95ae06b69ad56b41acb6b11aba6ae1aaf6ab9aa96a9daa66a8daa2))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x7291c9b722dc887211c7c71d1c7171b9c607169c577145c50713dc4e710dc427105c3970e1c3170bdc2d70b1c2a7091c187055c147049c117041c0f7039c0d7025c05700dbfe6fedbf96fddbf46fc1bec6fa5be76f8dbe26f65bd76f55bd46f4dbd26f45bcb6f21bc26e9dba36e71b96 else 0x792de497911e427901e3e78cde3078a5e1a7865e187851e0377f9dfc77d5dee77a9ddf776ddd5774ddd27745dd07731dcb7725db876cddb076bddac7679d9b762dd887605d7075b9d687541d4574b9d197441d0f7439d09741dd057409cfb7399cdb7369cd57321cc372d9cb472cdcb2) else (if page < 27 then 0x80c6030809601f8076019805200b80160048009fff7fe1ff77fc9fee7f99fe47f7dfdc7f41fc27f01fbf7ef1fbb7ea9fa87e89fa07e2df897e1df757dcdf6b7d41f487d1df457ce5f307c49f117c41f0e7be1ef57bbdeec7b71e9f79f5e7579d1e7379c1e6b7979e5b7961e577939e4c else 0x899625d895a251894224e893224b892a24988fa23d88e623088aa20f882a20787f21ed87221b886d21a8869e18f8622186860e17f85ea173858e154852e14384b2122844e0f383920e3838a0e1837a0db836a0d3833e0ce82b60ac829a09f8266096822607b81da060812204480f6038)) else (if page < 30 then (if page < 29 then 0x8d2e3488d1e3418cda3358cc632c8ca63278c9a3258c923238c8231f8c7231b8c6a3188c5e3148c4e3118c4230f8c2a3098c1e3038c0a3008bfa2fb8bde2f18bb22e98ba22e58b6a2d78b2a2c58b0e2c08afa2b88ada2b58ad22ab8a922a28a7229b8a6a2968a522908a3228689ee269 else 0x8fd23f38fca3f18fb63eb8fa63e88f9e3e48f8a3e08f7e3de8f6e3da8f663d78f563cf8f323ca8f263c88f1a3c38f0a3c08ef63bc8eea3b98ede3b68ed63b38ec23ad8eb23ab8e9e3a68e963a48e8a39f8e7639c8e6a3998e5e3958e523928e4638e8e323818daa3648d7a3558d4a34f) else (if page < 31 then 0x91ea47891d647391c246b919e46591924619182458914e44e913244b912a445910a43b90ea43990da43590ce43290c643090be42e90b642c909a425908e421907e41e906e41990624169056412904640f903a40d902a4099022407901a403900a40190023ff8ff63fa8fe63f78fda3f5 else 0x253894ba4d3934a4d193424cf933a4cd93324cb932a4c993224c7931a4c593124c3930a4c193024be92f64bc92ee4ba92da4b392ca4b192c24af92ba4ad92b24ab92a64a3928a4a1928249f927a49d92724999262497925a495923248b9226487921a48191f247b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2043 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 59, refAt (1984+i.val)<9529 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2043) : refAt i<9529 := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := inPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := inPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4475, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2043) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4475, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108160159312060393 4575014367861814 173888303167242242 68333992845185542) (.w4 286192845895305662 48627510302673358 135605833674851682 109287953357541906)) (.seq (.w4 50603848071192450 285354004608655330 253371428633780146 47640273552082022) (.w4 287324346472664542 162349439617802206 279970796751232898 95773946251383558))) (.seq (.seq (.w4 12038666739425247 287355721254898666 20481034927148393 287323337212626246) (.w4 167978952142425198 174449311795319470 173464260931819402 95773568122029670)) (.seq (.w4 97604078887044454 49190563280913750 135605833674851698 233839028692915046) (.w4 122514872140239378 4582676530536390 120548739029992398 194719027631955922)))) (.seq (.seq (.seq (.w4 110692982280265602 91134784549227422 280004150372800510 111960032911099290) (.w4 189792764517483082 47640758851404882 71560865058186 120545397761444482)) (.seq (.w4 286198429384117618 285491323198447546 173745723073044398 64670961370207646) (.w4 97180715370875778 172479102752195958 230431162081283854 119705662726804690))) (.seq (.seq (.w4 219486884207593690 109286055094584110 173182760234979850 48485548742612382) (.w4 233839428104425154 132087422225288662 177373133265900338 192183906017285018)) (.seq (.w4 222303532322982694 129276095520508194 105203138956560354 225817391128057470) (.seq (.w4 172902840004185794 283805196335909922 48626634082421118 48204065163904354) (.w4 162767043644560210 52958663775821742 59324109173753322 107032541385393806)))))) (.seq (.seq (.seq (.seq (.w4 264238659894873066 131098578923096358 190353055903194474 25826954869675362) (.w4 30469681261642278 91275290128089958 52289283457879082 49611444306773674)) (.seq (.w4 48344961529742678 135605833674851674 15132735346250594 127865297574631926) (.w4 124348651215585634 190385912466575878 18090477434508461 26395342156929450))) (.seq (.seq (.w4 106047104120586946 131946998144638098 12319523333934042 25826757210606918) (.w4 351859009590946 35537206051673198 164599560034780142 190495107636333134)) (.seq (.w4 173884502005060898 173182760234979850 48626561064569910 47922581562525026) (.w4 110553435464733522 50322360257547354 233835798716811722 12459169858654738)))) (.seq (.seq (.seq (.w4 71504794943902 162348743849875906 257382342812702334 16962842350915081) (.w4 109003587866134494 170509993508932246 226660746684207850 266912007600675994)) (.seq (.w4 255515977579954226 173466807981900734 90004714134639430 174023384012884642) (.w4 133492881528132390 15132735381512110 127865297574631926 232005751733158374))) (.seq (.seq (.w4 202596568977968590 255200105446053278 108163908800806922 177402930646942702) (.w4 213994737718071878 167973553250437738 162627981243915478 48627892637078330)) (.seq (.w4 48064483180086626 135605833674851666 133494835714919458 162767859643521526) (.seq (.w4 264238660063433534 216383899262190302 33989033461877806 231870821223176906) (.w4 111394729421245482 71345881160850 233842417238081966 127863802898746514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 173464243801494022 194718366158230342 48627725035839362 135605833674851682) (.w4 202594988450058770 130817778400009363 24843493171465222 8655366295323338)) (.seq (.w4 35395940245373742 164599560119979706 226664573424179746 162486384815970034) (.w4 194715600258011662 48626634082420326 48344961531315554 48767032299160922))) (.seq (.seq (.w4 47922581596609670 109286798069535570 33043414795229686 84521380879603485) (.w4 135184729219601154 168256789296515690 47223966615802598 191473728955026526)) (.seq (.w4 70748879522778 263817376268622274 54538454729430430 49190563280913750) (.w4 174728965755700594 107033550882670562 50315518454601058 174023384012883406)))) (.seq (.seq (.seq (.w4 162767043672611986 257585796570223398 125329944087697354 61157132576293802) (.w4 283802099615073686 48626397851747670 135605833674851682 202594988450058770)) (.seq (.w4 32448418896256146 231872079538228366 169380928266770738 162344113940663330) (.w4 359631764823938 30470828232606510 231586988196432898 265790054857120146))) (.seq (.seq (.w4 226664453221321770 105201734449044634 112523042987645430 162343989444936618) (.w4 173182760234979850 95774233976574782 256917764654171950 174023366832490898)) (.seq (.w4 283802112524489510 257379864700980258 21041837303338181 256079601841277930) (.seq (.w4 92817814747546654 37229135165721658 131946590116053966 188379260614941846) (.w4 50598002626469002 133492963224000962 109286561801506390 263817711325745670)))))) (.seq (.seq (.seq (.seq (.w4 47922581780632990 48627725015647694 49048515868689762 162767043644560210) (.w4 257592634056576070 129833543715067850 219340954181640126 50315518332438498)) (.seq (.w4 47922581667515426 174023384012883406 110554264359080742 231870254314855535) (.w4 266489644873093862 112100886338799550 257346342453972098 68336711579406854))) (.seq (.seq (.w4 48485548738808638 174023401193278010 285350224896398118 257379864597957702) (.w4 93950200064055741 133636737118571410 162344487545801874 48627725046322590)) (.seq (.w4 49048515868689762 174023392603081186 110554264359080742 214245487643136866) (.w4 110552632385407918 204253151643109834 170229175624735270 61157132576300194)))) (.seq (.seq (.seq (.w4 194715269486151062 52286586161268054 92114165790082730 172479102752195958) (.w4 235564703488216846 235527668036209829 162346875662965898 103661821156597066)) (.seq (.w4 49190563281438054 48767032299160946 162767043644560210 82267445527551918) (.w4 285491452009715994 119699087333591258 215543408551861934 225817391104854958))) (.seq (.seq (.w4 223987516030258882 173463908744500018 48067794606296118 57633506947695954) (.w4 88736818300782134 86906895901329978 48908993815184734 283800390320850282)) (.seq (.w4 174023384012883346 257378649085776678 109005159958122125 194149094149261614) (.seq (.w4 107032541457876622 67735842453786278 184442201634311198 119556863584830202) (.w4 131947990470432142 162627126496270346 201691958 0))))))))
def a0 : List (Nat × Nat) := [(2039,11115391885067602470110581006409774),(2041,308332454817965321525679546392525342087468959943344145),(2027,425900340396877489202157658142),(2028,289611167062975670955039115923688996012296139750891565),(378,2538116447251772351689038437090720638377286757737344253968),(1826,2687521584121959141898760775814717612801654800),(1832,735049960187784469746395026979441544757321),(1439,40046482348613051675295730407099842576),(1828,328066432821651732823424508184086662684689),(1538,180189210149959298476197123788463977286952163686341468105762381621894858589744227111516999830088399348365136075133500417263436194172090161569172471737884683)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57637295189989385 52567425494091670 106333874793547094 174023384012883346) (.w4 285349331543200550 127867075553857110 162348743849875958 25830618517020546)) (.seq (.w4 109571163426979850 41588655843350539 133352771016529566 111396924167882474) (.w4 108157384903036426 91274869105562746 226662821133619958 162627126496271514))) (.seq (.seq (.w4 95777163124609858 63263015036847462 47922581596609670 109286798069535570) (.w4 233839410777885766 94225292656054802 4577870614695510 232005751740236926)) (.seq (.w4 257343451948191182 283803087621527166 126459095187625995 261003919286534950) (.w4 106893448872270242 259455884314349222 173041704918911970 77759547576619834)))) (.seq (.seq (.seq (.w4 48485548705514898 233839475264000850 17101149037335058 162344487637549058) (.w4 31596602538300830 109991645153395030 28361857555142531 8663320660090474)) (.seq (.w4 109004459700066722 247070951029018278 25825520436448582 35677943288365074) (.w4 164599560034780142 169380928133993310 162627126436108298 77759221266715446))) (.seq (.seq (.w4 110550759584237970 48626333481637986 135605833674851682 1627176397639378) (.w4 127865297574631926 37226111501009054 263816216741740546 285351440485519878)) (.seq (.w4 102920897505072542 91412179187341214 129129521248276182 127863802898751394) (.w4 283803087601472006 92114165790083970 48908993815971190 135605833674851690))))) (.seq (.seq (.seq (.seq (.w4 257343829822214674 126987008015275646 208510317811140350 244956998027512810) (.w4 170367941781162530 109290521856645118 49611938238630562 110550759584237318)) (.seq (.w4 94225292656056822 284927007530878910 283803087472496198 48485548713251334) (.w4 162767043644560210 62280355707067538 261003919211302426 25828999354715162))) (.seq (.seq (.w4 230880113787737986 37088376221270938 171353215837870518 259454728878758686) (.w4 34270714496355318 94225876858372582 1618483339920798 284930181479599722)) (.seq (.w4 162344027979714026 173182760234979850 68329809566962494 110550759584237970) (.w4 50181575499257954 172479102751671654 259492597654425358 59046220552932141)))) (.seq (.seq (.seq (.w4 226805770449652026 226662928552102434 95774951236115610 256917764654171818) (.w4 174023366832490898 109287626963882790 269586285048990638 37231527482824918)) (.seq (.w4 231583539266388942 162627122141141442 4687749835724190 28640201501246718) (.w4 124060699439333430 162062978199522602 171778237309325826 214559624808172570))) (.seq (.seq (.w4 110134268182202958 259452770349290190 173463908804660258 48627892519378818) (.w4 47922581596603746 162767043644560210 202599467934223430 170194726841294766)) (.seq (.w4 211886759335367442 284925834844114538 162344616387219210 103656082962584990) (.seq (.w4 49190563281438054 135605833674851698 183142884968698386 232006713785122818) (.w4 231587211534735862 110134268170669554 269585869510875174 106335026001812686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162345999351748222 283803087517324094 92114165790083970 48908993815971190) (.w4 135605833674851690 35085002917483026 272546386248138754 257378966938518850)) (.seq (.w4 38916348731922673 360242566073674 164592507696907226 47785503593929970) (.w4 212451938230933342 257342592785648534 162626112942965302 194715617438274362))) (.seq (.seq (.w4 48627965558459198 48767032299160930 47922581596609670 48345979590086102) (.w4 263816478680745306 172478759235426578 283801227759782946 213822669576147762)) (.seq (.w4 109710195985815646 230458678877951558 119698168033904858 260719472102014990) (.w4 109286054923672606 109991645153399306 134060508698449310 162345969301264886)))) (.seq (.seq (.seq (.w4 200657107691704850 5143345842421881 39766077844556778 15277974156410894) (.w4 241584598341190990 1624603716946838 81983046767673934 233842576170360198)) (.seq (.w4 132933449151483610 223987516030261138 162345999351747378 194718366217343806) (.w4 101262708131962754 64670707788219794 86203191279160086 48345979436991830))) (.seq (.seq (.w4 48767032299160922 162767043644560210 155871555240106583 97324798738370942) (.w4 159953024009965986 159108616259310014 110835661937644454 162627126432566050)) (.seq (.w4 157419701974012746 155765967764001126 171349079731799941 156188730001001534) (.seq (.w4 126455933992244397 213152168307263366 154886345576485206 152775223119778078) (.w4 151086321718333674 149397411726692534 147989993892024458 146160359297848094)))))) (.seq (.seq (.seq (.seq (.w4 143908490762326058 141797359715422186 140389937585524658 139123261534441358) (.w4 153196976009187178 175012411985039494 56369562518488338 261001673108690018)) (.seq (.w4 26394259907350334 136734718637444918 113223685366811610 173884502066139942) (.w4 136308421570138634 136028033219497758 194715153559260942 155168361736638674))) (.seq (.seq (.w4 133494002549592934 111254219361550690 270571191004630614 25833070891701358) (.w4 13722985299247202 168257880031821830 173600733568242342 275215807155999554)) (.seq (.w4 219199787232854938 34273639350207574 15274980476784938 263816216743448230) (.w4 45709788747207174 52710164563824269 56371692959370266 106327544171662602)))) (.seq (.seq (.seq (.w4 119564036295820562 151931253469418026 34137239834657502 358378691041578) (.w4 109565124845968426 203578321162404846 257345186989540398 173604985584944450)) (.seq (.w4 57633597275573302 50176004900063126 49611444306774978 256917773244369378) (.w4 174023366832490898 109287626963882790 139967493185277490 232005751737615310))) (.seq (.seq (.w4 237217991113379278 283803087621527166 111396997182430063 94651980411509494) (.w4 109571249418209590 48485548746152234 162767043644560210 124348651215586254)) (.seq (.w4 283801223425103262 221979598544769542 24562022503746634 131945370333414090) (.seq (.w4 107037540790501726 103654992139064134 173323184155073014 256391846014684878) (.w4 233976780934546581 31595808990888418 109009008125476914 256392588995532282))))))))
def a1 : List (Nat × Nat) := [(1504,106389051217826064678232081),(596,2821372338699953452717664909518486061118464030),(1439,4888486614820929159581998340710430),(1828,2576173063252060178216364917760034),(1685,39881018475826169307808961151655223369),(1109,39281960167095167145870563937814235753219810205742),(1755,31904960874430441953818468305498349598),(324,187093586348190029811057342655353297987745415432609822),(1821,1881167427060061402836199916022842884087798290398891129078418588997051570926200603754215353224686443778374999142286997046627508407567862604474349308270048534532)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 254107799606729845 173463913041431438 101263979550413638 352631971843794) (.w4 124348707064185838 127860616070107666 192431155461692746 131101886183047790)) (.seq (.w4 82545064524059686 109004549939729382 101267170747812718 133490987366550402) (.w4 169382890972053990 47922581596605474 353173031158494 173180840386429934))) (.seq (.seq (.w4 127860469980402190 162767859643521526 107320088510698302 19919270296099958) (.w4 9503682486928742 39055698859065698 109287828863517862 231584999569820050)) (.seq (.w4 263816216628236870 161114202790760966 82971438900780749 110130879361916430) (.w4 256393473780550266 284927960812293265 212726107453856886 39062192958147110)))) (.seq (.seq (.seq (.w4 133493568812679170 263817376285920718 48627965734491550 49048515868689762) (.w4 174023392603081186 174589821560754982 285351440466776934 52004402662775663)) (.seq (.w4 26394259907350174 106757633617758082 113927372808587194 162484765509358374) (.w4 52292027966493494 49611444306773910 257342459609679190 184022523202044258))) (.seq (.seq (.w4 25833070891703950 203577857090584674 32441032747848206 109991640858559438) (.w4 39061342465235382 233839384923276610 173323184190459370 58337804420292099)) (.seq (.w4 118157464641408538 12176488064418898 132653331358614094 168256793484269802) (.seq (.w4 190495107790081002 231586880750951466 81981131211867182 74330883425366) (.w4 134622487909571730 162344027979714026 194713671818351426 57633463962640258)))))) (.seq (.seq (.seq (.seq (.w4 60027216747759510 89017941046266330 172479102751933806 202598853806460686) (.w4 255481975525547950 79729412998106206 50317687454895438 233138377632587138)) (.seq (.w4 77765513383709694 48485548709840554 256917756063974898 174023366832490898) (.w4 174588189498478350 70749100514158 91276123294865858 230317829554242270))) (.seq (.seq (.w4 283803087566867498 285351440466776870 60031284296457603 172479102751671654) (.w4 264271685074095886 273419200793876565 273386520598744217 226661068843982210)) (.seq (.w4 39062192984888102 202598853870944258 265826592114024366 24848294944905641) (.w4 105061409208343658 79734635678469806 275217151389797710 172480013271110766)))) (.seq (.seq (.seq (.w4 109991645153397794 55944910591696202 89017941046265514 231584527124071790) (.w4 22307972088922846 110132107635392526 233835798762820410 113506650683281938)) (.seq (.w4 276200977213919750 214561604663840430 113506320035023966 48627892606934162) (.w4 174449243099170146 48064483042595534 110134152036943186 171775333844687591))) (.seq (.seq (.w4 94513965899647194 101262708154632122 169382890892756326 47922581596605474) (.w4 162767043644560210 199609372863956374 224411382058650566 275217151586666714)) (.seq (.w4 129409565989084682 162342228325637802 48626634082420326 48767032299160930) (.seq (.w4 86205046822214134 231584527123285334 231872406026911778 12456313582981838) (.w4 270292288689733634 285351440466778990 162767043644560210 35395489062002562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 173185590569538118 3488542250045966 107315747296708161 113506229646597774) (.w4 167971182345263202 110132408465691310 162344028107510478 57635358160130882)) (.seq (.w4 86203191279158674 172479102751147350 270293886353084174 237220116876559310) (.w4 283803087621527166 108299685693922691 187533461396718322 284508462830387422))) (.seq (.seq (.w4 28643920949347710 173182442356539966 62700747996988886 48344961530791286) (.w4 48064483180086618 166988330717742418 224550560368497398 174023384012883626)) (.seq (.w4 50315518376612646 162770041586782726 30469676990403390 127265179998427538) (.w4 231591519386279254 172481654128184362 194717395393250390 127265180047576190)))) (.seq (.seq (.seq (.w4 108300858352803498 112523532551920894 270293886352694658 202598853870944258) (.w4 265826592114024366 286898530490583849 75369027882681998 208506181797223826)) (.seq (.w4 189084163633252038 60027629092150602 63263015036847462 53552111161116406) (.w4 86209552125330782 172479102751147350 34272913608216334 162349353737454758))) (.seq (.seq (.w4 134477223702593635 111395163217797082 62281988749066338 108157384836848534) (.w4 221031882637907066 273386520429004190 170788285836237238 257626889637925614)) (.seq (.w4 263817715620451150 48485548705515902 97182214328092034 53552111161116406) (.seq (.w4 86209552125330782 172479102751147350 174730919801851662 173323184257043546) (.w4 232005751737614466 283803087621131214 60730659376759367 119140264745930259)))))) (.seq (.seq (.seq (.seq (.w4 196015463432915126 180081203474930473 119281002307457810 163610888786609626) (.w4 203863017248850266 50598011301074030 223703683016624410 352631965420878)) (.seq (.w4 167971182375016322 174451184338408110 284923670250851386 162345999351742510) (.w4 173604985594778126 68329809465248822 86203191279160126 49189665632748886))) (.seq (.seq (.w4 135605833674851698 173323184257045350 232005751737615310 20515734039893406) (.w4 62988154334809665 108299359351934210 12036948818332718 221035975841220330)) (.seq (.w4 170367933166062114 194718366295726378 48626634124626302 62700481696302434) (.w4 48344961530791286 48064483180086618 135605833674851666 174730919801852434)))) (.seq (.seq (.seq (.w4 125891227450936270 231410921543635462 107738445022429290 67772825393765418) (.w4 110129968924267078 20902018886339590 222865825190710274 219621475615573314)) (.seq (.w4 39055931018906574 233842417156031438 173041704918913542 283803087517193018) (.w4 48485548696340374 162767043644560210 247073369042655830 69596755192290818))) (.seq (.seq (.w4 219202398460119322 492583393500666 230323494644286298 194717232286472430) (.w4 48626775820142486 135605833674851682 162344444624835090 274614650201769366)) (.seq (.w4 79733827051946550 253121614974229478 81981710916323206 174449221485923758) (.seq (.w4 50315518269395662 101262708180061298 48064482985968998 135605833674851666) (.w4 161923426157531666 118536775709953446 106189778780623834 184516950))))))))
def a2 : List (Nat × Nat) := [(1755,3894648544241997308808583027695646),(1920,41874170842817311000597021257600933918),(1877,10998751299373855985202821857750927213944763020294318111047696),(1942,111225861386506194574188589),(1962,852704997137512738958743753520384745051531261828797693742725168611344),(1888,28581688053440545809193851044493541406),(769,174245675650046617497643346978925688520714),(145,104088559381700879314955689899347361077742435623648691443049152528),(1407,105400324400457283393719511090038907389214812673328465866876726299240649859087)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 18654746021008893 19070851015711782 39476867746693134 222858970555817594) (.w4 194715269545004030 47363106342375998 12033070522728979 221035254286451558)) (.seq (.w4 162344453160766506 60730659376764415 39625339334396898 56368982607469602) (.w4 198093811075191462 106327806164664850 122938007905960518 194715269636103554))) (.seq (.seq (.w4 55944682830765954 89017941046265514 172479102751933806 237218364681424654) (.w4 270329070839338622 257626889688127385 104363339659676282 134760253313059366)) (.seq (.w4 60027629193859590 92114165790083970 48908993815971190 135605833674851690) (.w4 50318984451527186 14429467938227914 20517791216112462 135179600981197977)))) (.seq (.seq (.seq (.w4 74241604332751694 92535394681423834 18226052513333274 56091699759486050) (.w4 173884502065744922 135605872329167670 92677231741967690 48063366294472038)) (.seq (.w4 233835798710912338 135462712478994962 41166795528536098 173182502418579470) (.w4 162344740927246862 231126689034734554 18233315163177710 17950319843677738))) (.seq (.seq (.w4 64249921216252942 107037540727328442 53552587910356298 12460595671270750) (.w4 204283726414414238 61153228326505430 48485548705514902 135462343076680530)) (.seq (.w4 162770041385192446 226663538253042494 1197056938150954 493261994524682) (.seq (.w4 173183636410139634 205272316414464526 270573114946687818 270294457649271918) (.w4 34274532779039598 202598853870944258 109995008132587438 185284281501516287)))))) (.seq (.seq (.seq (.seq (.w4 99153166368445918 17947699993837906 97182399004875830 174730919745750390) (.w4 82268142197343182 60026074424609318 135605880802575718 226660604828783122)) (.seq (.w4 247072772070640682 135465096205766214 237221697575656962 221134327526135422) (.w4 106755859628623290 96483427564062178 102812860719500034 17947429276420974))) (.seq (.seq (.w4 109569948133952122 87751531420391906 48204065132841858 128571806821061474) (.w4 91410796229891758 202598853701732042 174023384012883626 82266029199659814)) (.seq (.w4 162348941568315146 262651886555307906 17947992139433914 283803087506968330) (.w4 48627965526083478 49190717940893026 135605833674851698 237214572325442066)))) (.seq (.seq (.seq (.w4 247066527236822654 231162061248954879 255931880660468854 105066627594387974) (.w4 214558353398893510 224412541632184670 172477058376341606 173604654872334854)) (.seq (.w4 57637943814460234 48485548705515062 256917773244369378 109284122189040018) (.w4 162770041385196598 26428589638882110 277501653170200269 14426084342045177))) (.seq (.seq (.w4 118290411100376606 11892603388755994 26396746706780210 352524497387554) (.w4 35401291770691598 270573437275671618 19921044200950826 173881628789118566)) (.seq (.w4 109991632258273798 54537256399211394 172479102751147350 173323184257044238) (.seq (.w4 41870637602373986 34277333034927510 71560759416522 173467615380838850) (.w4 100702816352633467 104363339648797754 110268502998588718 173745723073042122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48485548705516350 89017958226659898 86209552125855086 172479102751147350) (.w4 174588189498478350 71560632275814 61151974322543042 237220576689724802)) (.seq (.w4 17952690832610942 180503510474850939 31595809027200066 204284138818306098) (.w4 239327425474663766 226662821131392978 233134993292072230 60026246127358470))) (.seq (.seq (.w4 92395825450255718 49048515873409750 256917773244369378 174023366832490898) (.w4 174588189473182502 173323184257045350 194717395393249550 182503204234928002)) (.seq (.w4 257626889688127385 91415490730986106 47785945841600802 194715269405150302) (.w4 48627965526084414 49048515868689762 174023392603081186 174589821560754982)))) (.seq (.seq (.seq (.w4 265784612969190246 202598853884976642 22342624149053358 175293886909978617) (.w4 192607995268501102 254109496214096898 103654755999748614 49190563281438054)) (.seq (.w4 48767032299160946 162767043644560210 39055699005870946 50319594390355970) (.w4 247072909540001482 283805853503396438 212556903928889854 129973581102651622))) (.seq (.seq (.w4 162348554966605142 48626634124629406 49048515868689762 174023392603081186) (.w4 174589821560754982 264271684969370470 276201287387520717 22315003053808982)) (.seq (.w4 103661821126443518 172479102751671654 202598853806460686 17987462852190126) (.seq (.w4 112667276575316449 91415589402249850 113930460820998434 194715269401087102) (.w4 48485548746153858 89017958226659898 172479102751933806 174730919851659022)))))) (.seq (.seq (.seq (.seq (.w4 247073369042655830 224271674185326082 215964555896756522 104363339505403594) (.w4 125330154398485030 194715269401087474 103654992071565186 49190563281438054)) (.seq (.w4 48767032299160946 162767043644560210 202598853817602914 17987462852190126) (.w4 171634519054813961 111396863913823314 94652070609879382 129830455657301406))) (.seq (.seq (.w4 1619114700376614 128567803874975066 87755766227997518 88315937279379114) (.w4 173462310997527502 162770041635408930 79734196478120766 277326405720542514)) (.seq (.w4 162349388189601354 89017958226659898 86209552125855086 172479102751147350) (.w4 174588189498478350 70508429644646 206435372028074434 276592293862382821)))) (.seq (.seq (.seq (.w4 162344805361189454 107317923717942222 94649309058242774 82267553987893146) (.w4 101266565120463694 48485548746147498 89017958226659898 174730919745488238)) (.seq (.w4 79731113690467278 48064483180091342 135605833674851666 265823134585786898) (.w4 235954510294224457 260297384379484378 170506810859527626 256921239477360938))) (.seq (.seq (.w4 109284122189040018 206392572659046902 70508366992142 48633463209662914) (.w4 135605833674851682 247072909309186578 206435419280054870 184409762807226061)) (.seq (.w4 134759819464081750 167971912744898122 206396695828697774 70508366992142) (.seq (.w4 173884502122895810 194715608848208390 48064483037349478 285351440466773330) (.w4 106333875000646510 48626333646914046 171669815065904482 0))))))))
def a3 : List (Nat × Nat) := [(400,1020139065046680646394175455372),(1920,3488975592461004127098858770079774),(127,3488975592461004068542716154462224),(1849,58488628274963936628200208332214575134),(1971,1262775918427199274028866199678),(1219,234141188533784953384536212082092146933764)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 171669518677381901 118579522296290997 210057618489412650 104363339716952654) (.w4 125330485150681638 17947274772942322 174590186736786946 194715269573057110)) (.seq (.w4 92114165790083970 48908993815971190 48064483180086634 135605833674851666) (.w4 285348592946844178 92819236331230847 105203439556170470 162767043585707078))) (.seq (.seq (.w4 92114148609693086 174730919745750390 242563494481271383 275215433596603686) (.w4 32447732921866538 110410683523075114 273389260654582198 237216758256180370)) (.seq (.w4 48626509539903078 135605833674851682 120971922270917138 39055699108892054) (.w4 121811975027097602 194715591658116734 32446452000595842 110134268186529062)))) (.seq (.seq (.seq (.w4 94225876794413798 194713650284661678 92114165790083746 263816134966969718) (.w4 162344410274794850 178780044406100786 109567749077010650 253264177764041046)) (.seq (.w4 121950478935727706 111965367260749314 50174673617885282 172479102751671654) (.w4 120971922270916366 162770041636851094 71560629523262 202595331893959106))) (.seq (.seq (.w4 283803087516799494 233140194410797935 194717232385690666 48485548709840790) (.w4 162767043644560210 120545350461754758 204706363220267526 174450621778824254)) (.seq (.w4 61717110484701902 48485548743924310 232005751717168654 79731401369914394) (.seq (.w4 210053095927775666 49190563399014302 48767032299160946 194715591620367202) (.w4 47922581596609670 109286798069535570 120548794978470806 116745438276555282)))))) (.seq (.seq (.seq (.seq (.w4 171354486172914182 108160107791190830 9080808639891742 12041518600230010) (.w4 5426641890647970 121526874889197206 79307969242795382 212731123989285082)) (.seq (.w4 9507320393173910 233842417156030594 120545393413002086 202595327600168302) (.w4 162345999410995118 194718366217343806 48626775858546582 49048515868689762))) (.seq (.seq (.w4 256917773244369378 174023366832490898 283802112524489510 75792962794523682) (.w4 197669111742273670 162627126435846710 80891338946841086 258611875875067185)) (.seq (.w4 31739578611997298 175714403019462678 257766377235350918 70584946564336570) (.w4 257626889655880138 233702586008276678 162485504126557542 109991632268104206)))) (.seq (.seq (.seq (.w4 60027461592615874 48485548734220078 162767043644560210 44685387387833338) (.w4 194714109959274498 283801201911991386 105666720459985414 230880723680035529)) (.seq (.w4 162484756831866534 233840622020792846 173323184190459342 52993507786524923) (.w4 59324852203100266 162767043689646374 132929248595481442 55385156018049842))) (.seq (.seq (.w4 191617438354181098 129127124530175158 215399514229773186 110127095615396138) (.w4 32447024290530146 133352419047705650 70583249974533442 109286033581345226)) (.seq (.w4 109991645153399306 60027461592614350 92114165790082862 48344961530791286) (.seq (.w4 135605833674851674 34274867818338806 124348651215586470 105629427258953410) (.w4 162349353865120914 168398165539790766 126460525510202702 108016638715827282))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64671553905690470 63262980677241478 256917781834565366 174727054274267538) (.w4 263534595644001370 162767043646000130 172479734277803042 132934419848041194)) (.seq (.w4 206640285971190278 135603905120901190 48626634079015442 47922581562525026) (.w4 8799346466265223 60874734111628862 28362604871355370 178669567942663670))) (.seq (.seq (.w4 131941633704659910 188237041542433778 170789969453715030 3589594085266158) (.w4 218968337219622 261568896363331594 30470591896945710 32447024290530150)) (.seq (.w4 263534595776384050 133068740739664898 50316875563469734 162486736840101010) (.w4 66644503035056962 172479102751671654 233844045049040654 21462679736488466)))) (.seq (.seq (.seq (.w4 232005751737615310 172900958813097422 105667330365660490 131949296026196329) (.w4 124346847453057554 131064989103362566 12174679762869426 173464261001812294)) (.seq (.w4 124348707211120322 173323184190463306 236938795656907774 108157371951684794) (.w4 162767043585710406 48485548705515110 48064482999731586 49048515841295698))) (.seq (.seq (.w4 172900958953606850 227681368273263946 4436531664329885 104926744778445946) (.w4 173884463460844602 174023384012886850 162770041636851470 105626729862730558)) (.seq (.w4 30610418767699098 34272935113070994 226659406692024322 124343007875107898) (.seq (.w4 283801202025764254 227686122864054790 265505246848948029 59042960592277134) (.w4 109705900917588314 131944434106171842 207097325336466286 55105673920972190)))))) (.seq (.seq (.seq (.seq (.w4 50174948427371330 48627849561967102 48064483180086626 109286798070973778) (.w4 173323184257048494 233697822886005850 162486393302225718 170790145715801798)) (.seq (.w4 110134001767881882 352632008023398 47082640746546018 232005751733161014) (.w4 194715591630720462 283805196335910610 119556863779576135 34273652234852678))) (.seq (.seq (.w4 132930352571285506 194718366216819206 104891561478528898 124346538302047290) (.w4 23861220265398790 53974469804625614 218496761122460814 130255747491235230)) (.seq (.w4 19353137777542610 33706643593429338 216389744637969254 90148904888768950) (.w4 170506810859521566 162489292454957802 57635358160130882 48485548705516350)))) (.seq (.seq (.seq (.w4 49048515873409750 47922581596609670 162767043644560210 32023110965333026) (.w4 232005751740236750 194715591630720462 80294128081767514 162348743998377286)) (.seq (.w4 88280792754757550 58201305902156430 207380629778138746 163610914387336866) (.w4 12173803603040002 171493871758412778 253680403123342278 206116092767962010))) (.seq (.seq (.w4 231588560156693158 110129925958734686 119558946734412494 109991640858169870) (.w4 50176004891280998 48485548732254654 47922581596609670 162767043644560210)) (.seq (.w4 27804362096839714 124348651215586254 263817698440580802 105626730122778014) (.seq (.w4 73503356477443158 20901795618686698 35818964278513358 111402120884585750) (.w4 22630038822650498 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1685,7849918987118493359155046463447113),(2027,51989787646097160676122654),(1569,35352546484774190385092237615589170165197927161872),(750,31904758042902835491453368695194370064),(1617,41874576491009384034005500202626654238),(745,31904758042902835491453368695194370076),(160,14285554845922579965273215260664429645347811919882532547893462498857885442250899251361194610344515219313352529515488349759459694006146431637614931374591010326880273)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169097700745216709 131100554586817246 109704887205696822 30472997002484498) (.w4 203436316628419430 231590583157202422 131944721859811730 187960368261564962)) (.seq (.w4 162489292454957806 173604977004712462 101262656641110858 73959729884235434) (.w4 285348549778539894 41870538836476174 188524697009458262 48485548696341474))) (.seq (.seq (.w4 194855190989574994 108161692721417162 173886460421411962 225957978348394998) (.w4 4577213317062346 172900061257203714 124344794486478238 227686732834083334)) (.seq (.w4 110134152036947841 34272801885198662 132930352571285506 194718366216819206) (.w4 47643699724525442 258888235540487222 48204065132845354 71414580319074)))) (.seq (.seq (.seq (.w4 50316441784097218 263398213203332818 49190717940894594 68329882581402994) (.w4 48485548703292706 172900061139504854 172479102806984378 113224827804389134)) (.seq (.w4 283805196335914926 88173490424941479 52709773710270366 8657153099762646) (.w4 109142779094828242 104923158618905014 15554818990214866 263394236109102366))) (.seq (.seq (.w4 109284508935718278 68329809434317646 48485548746147498 92114148609688962) (.w4 174023401193278154 285348549859152678 6971795077405174 232005751742858190)) (.seq (.w4 133633034955984334 132930013099658170 263817698440585090 135606357622687419) (.seq (.w4 162344749595824658 237639249020687154 107319290672122162 130253582714732994) (.w4 78885804014243494 133495999747790746 111394510404126026 231584467205423114)))))) (.seq (.seq (.seq (.seq (.w4 170506810989026762 173604985673423146 103654992071560246 49190563281438054) (.w4 48767032299160946 47922581596609670 109286798069535570 233840669266878382)) (.seq (.w4 71414730134034 91414940889848258 172900061139504854 283798994363288722) (.w4 96588058308320586 99156336040676426 48485548746148138 82579218134403786))) (.seq (.seq (.w4 129129976327642209 192177867334420110 117447042574651046 172477066903098462) (.w4 48626634082424222 233840669266871650 91414288090598862 94367846865503638)) (.seq (.w4 172900958813097686 47647646778236234 174024432176270430 285350224896398118) (.w4 105630565264327630 169384643250687122 172900061222476110 283802099758992846)))) (.seq (.seq (.seq (.w4 179376193370752699 93101909532413022 133497352707577758 110132408406443706) (.w4 173745723134120654 92114165790083902 48908993815971190 48064483180086634)) (.seq (.w4 135605833674851666 285348549834641938 39055789200184162 132930352571285506) (.w4 105627563263464242 227967597830938498 99296979020092721 190948376963254782))) (.seq (.seq (.w4 108158901032259081 225962303460150982 71560627424254 30610418767698370) (.w4 131941878628293010 194717232286472630 233840613393503014 173323184190459342)) (.seq (.w4 129128189787151891 216247151797804562 107312706487782666 48626634266975718) (.seq (.w4 162767043645998434 232005751733165998 105627563167256014 119558177939593550) (.w4 132931821415373098 263817698440585090 131103196124978707 175433138464425614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241300842714565898 12177089340572094 285629599719033834 31881110717924294) (.w4 270852695850681674 173604985544836638 48626634119515190 285349396003489122)) (.seq (.w4 34274867818338806 170510423058087938 133633035024538778 19355199468145594) (.w4 109571163427110926 132931821415373098 263817698440585090 12034023801134611))) (.seq (.seq (.w4 109991645153402386 124348651215586254 226661068878190926 133633034935276958) (.w4 172900958953606850 183142923559050570 109004833408090454 111400132437412654)) (.seq (.w4 270853370358732702 226662928451182026 101265916580797594 49190563281438054) (.w4 48767032299160946 47922581596609670 109286798069535570 233840669266878382)))) (.seq (.seq (.seq (.w4 71414730134034 91414940889848258 283801201963503318 106335223529673222) (.w4 109007473889352014 28084192238701510 162486693999083962 173323184257045302)) (.seq (.w4 206150199064465990 262690583007534373 68331991495017886 48485548746147498) (.w4 49048515873409594 162767043644560210 107316413208136698 71414667090998))) (.seq (.seq (.w4 162344749530290626 283803087601472306 109001856919313707 28083419144848066) (.w4 131941659718255034 207378297678924074 184017540948495626 57635358235106826)) (.seq (.w4 285348549778015590 173325353160479586 232005751733158678 227927607324382622) (.seq (.w4 132929781249018490 109287828863521586 174023366832490898 231588504344662822) (.w4 164593572816159454 173181274277088314 263821082834965006 13444430070911494)))))) (.seq (.seq (.seq (.seq (.w4 74661368743924910 108022917901388818 12182509488244230 54541070446824426) (.w4 172479102751147350 233840613393501966 283802099758992846 285665161998438930)) (.seq (.w4 175431811177580421 108157372069383766 126458451086480506 133073641140721498) (.w4 173882616458841806 48627725015651138 233844044994774370 70813277557566))) (.seq (.seq (.w4 227927607420590530 132929781249018490 174449238721631026 48064483042595534) (.w4 135605833674851666 35395489076679186 124349836729061958 173186140373982538)) (.seq (.w4 213962586678301198 111400140986190058 263817376278191402 174449243125652614) (.w4 283800480562877134 174023366832490898 262726673643279142 210335502998507217)))) (.seq (.seq (.seq (.w4 7959422663986270 107031227322401666 174451184341556522 227932628213763130) (.w4 70658686389178 132930352572996034 263817711325483826 48064483180090782)) (.seq (.w4 135605833674851666 105662004689179154 113367699796858933 66644155082806066) (.w4 86203191279158886 113476556804392278 258608555859975438 79453057625825170))) (.seq (.seq (.w4 66644155082802878 48626775820142182 47922581596603746 226662692252226386) (.w4 257625068573758878 106897219017875330 175711628338993406 119421426287189174)) (.seq (.w4 119845446807262442 261702895104493518 111823573315426802 109286050836843818) (.seq (.w4 173041704918913542 95775217504162618 48627574688384682 109571996777776482) (.w4 270890423010265634 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1864,64306597098091411030429963761868152896),(586,4315541324143909603000608270832913618253897854),(1356,11115391878720151621320119592149149),(750,475417942448002621706745749534),(1619,7849802609571720053509536092487696),(1924,87529549163813990483457093292828974195095847416895406511696574634598928089092)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 172479102958770509 111261645498027790 191617391319227923 113511851811214462) (.w4 175858142561242278 109289405003667510 90003382654407174 48485548705516194)) (.seq (.w4 53552076800330130 135605880802313566 91276123298664978 12596939363648610) (.w4 109571163426979850 107317598534703402 81985331739792263 271136464394456062))) (.seq (.seq (.w4 119845446949735414 231585072604977118 111818363523242486 107317701544578346) (.w4 173323171315391582 64670707764895050 170506759280067942 73154270401270)) (.seq (.w4 493785950913370 226661068842795878 174030612495931726 283803087507361550) (.w4 271415709274444582 218076176530869362 162344028065826282 174592905372569358)))) (.seq (.seq (.seq (.w4 254104810149841442 230317829554242518 196969525099727914 271558685461515330) (.w4 50315453937423046 111823001943611930 107320660775472478 162346059631762486)) (.seq (.w4 173745723083133454 60027461562468198 86203191279160194 48344961529742678) (.w4 91276123294860634 352898163867662 226661068842795874 174030612495931726))) (.seq (.seq (.w4 283803087507361550 218076403051238182 106755413129890978 216384925680861534) (.w4 162344088033363262 109991645153399306 57634035329867082 97604173376324966)) (.seq (.w4 256917781834566346 109284122189040018 217935463787891806 162344027909593142) (.seq (.w4 91273589256949518 235105630642605034 33996429344050282 173463908687086474) (.w4 170511518161113926 109289315001081419 48485548703287142 242879183010335122)))))) (.seq (.seq (.seq (.seq (.w4 242846206280800205 270857622391032810 33289782661422974 352898147091350) (.w4 170506810989020002 257626889634779882 162347648680006502 95773619676976542)) (.seq (.w4 53552093980722858 86209552125330782 172479102751147350 109291320661053198) (.w4 133883492669661102 162345969450683314 213290156999606631 234119223722707314))) (.seq (.seq (.w4 41869787394018938 30188201989702914 261708388435297122 162627126587365874) (.w4 194718366217081654 71425755001850238 86209552126117238 223989023489197398)) (.seq (.w4 162767043644558370 162345969449504214 34099024219016278 30473018451231702) (.w4 173604985647996390 268460737502088246 235665540648605038 104641357111168734)))) (.seq (.seq (.seq (.w4 109852827449497614 263815778695320686 48627965563177342 124628309629666658) (.w4 48345979494143890 111117214312498522 172900958814275874 49190563394818970)) (.seq (.w4 236553194536109426 133771925529368589 164600779811128142 34269580590908390) (.w4 174451798483343938 103659102422241806 86203375962621286 49190563280913750))) (.seq (.seq (.w4 212307764875036018 48204065163906082 31738449017245454 233835579693009186) (.w4 117591460924689878 236549487959023490 235672730423860153 210478641368991142)) (.seq (.w4 236514445317446814 48349269583006990 52567159229842778 89017923865871886) (.seq (.w4 223986979085550958 60032654244645922 172479102751671654 134195705706778382) (.w4 269309844930499078 105625351239439238 99403069946797998 133777616523298990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 35541239026877642 236509712341991438 175855587027918310 173182442359423878) (.w4 223986760076432798 70300241712843810 60032654244650926 172479102751671654)) (.seq (.w4 162343916342415118 133883754828600114 162345969450683306 229338448283600075) (.w4 170229673879342606 86203376098808670 73960361231451478 109289138711758198))) (.seq (.seq (.w4 135602041101683110 172899592946651666 81282764170301958 214979582390634626) (.w4 170508679295863302 11892603594936970 101262128337849398 256919057454270122)) (.seq (.w4 107876747305486738 172477127230163938 134195624102399758 263814288210204850) (.w4 48485548729239502 187717286056497670 74098483045142137 131240201302903826)))) (.seq (.seq (.seq (.w4 173886443329756562 224939689921155590 110977924173203718 170791468532570078) (.w4 196546901292946158 41875130155994158 351845900550342 109287923218711386)) (.seq (.w4 162767043645608770 49331116222385206 107034152042564414 134059245979240662) (.w4 85500169757722314 172900958734452070 233562152461115266 134194511729072530))) (.seq (.seq (.w4 70305593250879666 124626505591758214 162344028021004510 85506685223113526) (.w4 174023384012883626 285350224896398118 132477277541174202 230036127152669382)) (.seq (.w4 83248026200506622 162486384727624626 60030481022390030 111115513424315750) (.seq (.w4 83284735406310806 129408358940088785 44266967424503470 233842404488715534) (.w4 162627126485520914 283802434682032950 5559429332271838 275220346862108674)))))) (.seq (.seq (.seq (.seq (.w4 11895592708148310 30469676998531094 123744788578900370 123502800396295546) (.w4 44266885851450822 258613001159117766 48626775820145158 162767043645998434)) (.seq (.w4 275220346858052762 216947201324419618 230317829554242518 283803087566867498) (.w4 105625630393701158 265505280101818286 218636514955959798 233702586015354542))) (.seq (.seq (.w4 162345660165331382 173182760234979850 11895592702645054 30469676998531094) (.w4 42996064053074322 162204901099897602 188378930001938750 162342228309903642)) (.seq (.w4 48485548705516194 105628452266644306 275220346858052762 34557674183264802) (.seq (.w4 109571163426979850 172482452962351402 70445759587189995 265504735847189642) (.w4 7811757399678454 231590669125622598 188521273813834230 11900995788672114))))) (.seq (.seq (.seq (.w4 162486384753052650 173323502028001806 60027461555521382 174023384012883758) (.w4 105632193208454926 170790145627589602 275220346858052762 230317829554242518)) (.seq (.w4 226660510384593230 265928747994125726 15833841489190803 233842404486086878) (.w4 79590874456854122 162486384791850010 173323502028001806 174023384012883758))) (.seq (.seq (.w4 352631998975758 226661068842795874 67590530784236958 220889070897009526) (.w4 21321757503327174 134615890967600666 135605524435766970 48626887482085906)) (.seq (.w4 49048515841295714 220925968780039014 231550894337628093 83250049248336006) (.seq (.w4 224266989532549830 108018524306609382 61152584254686442 173323171315385750) (.w4 205753150 0 0 0))))))))
def a6 : List (Nat × Nat) := [(1619,38883205020773643344506435454527307792),(89,596749366142404311775695536201),(1249,1262920761497734155419209714783027263158422537157797814301),(1913,316950735426669759746387025950),(306,626459927085253438373274517577),(1889,318538526345033928240024561075333149999120),(2020,318531215530177690510470290247238933528592),(314,1434570740676301000918293663629272034173316814050303746077),(591,1257823553696440466721486512252),(1569,11321834370273113258720813939718053417120962345294951572807674101513507019561645992703147665743542602600694347222393420906500)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48626634119518341 162767043645998434 1339791665597434 493785967689830) (.w4 226661068842795878 184542692117779870 83957271336127490 112100886426622390)) (.seq (.w4 275220347098825318 492591983428566 91275289940919138 265931346396122154) (.w4 283803087601472006 48485548696340326 162767043644560210 227927628812459950))) (.seq (.seq (.w4 134059245979213191 61152584070792510 162345969290780582 48627411683712330) (.w4 135605833674851682 84486356544197138 134478262940272738 162342838330658550)) (.seq (.w4 85503966414704398 226763938508899686 214385121320962002 48064483180087510) (.w4 47362272093766994 11892976184034618 31880505035261642 173463908686955850)))) (.seq (.seq (.seq (.w4 283805196287152966 74522116085746782 84516987172751458 61152584071054986) (.w4 113931105036469654 214420583653510922 34552069415180422 91275289940787210)) (.seq (.w4 257626889638054954 265926883978842978 263817376268622158 95774470282745246) (.w4 53552093980722858 172479102751409502 105632193208454926 172903608801990991))) (.seq (.seq (.w4 162767043635121186 130400427705932715 71646729018830 65517331902694234) (.w4 168258283911185946 95777803075523302 49048515868690430 135605833721388166)) (.seq (.w4 88738343007359506 79452718223528770 47922581596604006 109284139369432934) (.seq (.w4 124631032554915794 265963623025287042 191193933135419193 170790609539106642) (.w4 265928580383707886 86066340802398418 60027461570856314 109989046637103750)))))) (.seq (.seq (.seq (.seq (.w4 174023384012884442 109287626963882790 12598154942550850 172899807881793242) (.w4 119667417373807110 175854766669110666 135605833614563550 172904665362141714)) (.seq (.w4 67909782148977158 262124424869776414 260716199326188250 133778586940808446) (.w4 93240576813631302 132088830922525482 218360829744976794 174449311735814458))) (.seq (.seq (.w4 68329809566965066 48485548742609726 256917781834566202 107876747305486738) (.w4 172477127230163918 111256787890016014 162344345812404438 58870119484429106)) (.seq (.w4 83564986175264978 56230319653460217 221875199679858514 176421419032185150) (.w4 170508679295866338 119703897643487946 66640706202441118 64670707797132902)))) (.seq (.seq (.seq (.w4 86906878720936726 48908993815184734 223987004972008810 162767043644558370) (.w4 175855582730456154 283802421848116174 218392621194088966 225957982558296865)) (.seq (.w4 184444941823445962 12040792638423182 109287923393694690 105627623373214542) (.w4 124630182239079374 162767859688742786 242142792772457278 5004644168571158))) (.seq (.seq (.w4 253542238317379598 218357488152413854 66645142987280098 48485548696340374) (.w4 174023401193278010 285350224896398118 124630001737206714 175891630477877122)) (.seq (.w4 129267754784200057 58482755275918606 216811488943474298 173886490633509186) (.seq (.w4 64670961159574338 47922581596605314 106328669294365242 48204065163909010) (.w4 79451601544878582 99859834585026266 109289495193519462 194715282395566886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 283801240596450390 65908999538807602 222019819656382334 170508679281318230) (.w4 215829607939904202 66645142897500038 99855079838910054 89017941046266754)) (.seq (.w4 285348549778277742 212309336836737998 48204065163906082 162767043644560210) (.w4 162346059504486690 111115470693798706 225961461525815175 184444941823445962))) (.seq (.seq (.w4 283941535637772710 60029832492682274 172479102751671654 233842292700942094) (.w4 82266351347502550 172900958853074662 170195474062319490 129272865703138526)) (.seq (.w4 108160000564338254 188523494464887002 107314188364483914 194715608848736134) (.w4 48626333446244198 49048515868689762 285349396002050898 124630182239079374)))) (.seq (.seq (.seq (.w4 134195705716609554 283802421787038598 40885482950986682 193027733784167578) (.w4 133777878266223870 70442976346181210 204846002119706534 173604977004714162)) (.seq (.w4 124630182127276874 79589560234742290 162344788194036630 129235582145991474) (.w4 277326461567441634 119702986955358350 110834047048948774 104363257946115754))) (.seq (.seq (.w4 283941973787346122 212307867870628130 263817376327863766 68330659851212190) (.w4 92114165790082450 48345979438040438 48064483180086618 135605833674851666)) (.seq (.w4 285348592946844178 175893631870634938 132223757461294741 15695822904951310) (.seq (.w4 12175474432873494 261706988262985310 70024822741735862 173886134093416402) (.w4 173464243801625094 19351862067535746 230317833849340914 217935227480935466)))))) (.seq (.seq (.seq (.seq (.w4 226383442148395110 180924095212756158 85500058088574006 60027461607425426) (.w4 174023384012883758 105632193208454926 91276123348339662 172482452962351402)) (.seq (.w4 180956620927996806 203017467184483569 199079059348194086 220890702780112374) (.w4 15836624706144454 231591523798029270 188521510031268342 221036259253357866))) (.seq (.seq (.w4 180920543146346406 173041704918913542 50174948427109178 48485548705516194) (.w4 73959463629162478 135605880803100022 106330396091159058 257625304798927182)) (.seq (.w4 30469676990401058 230317820964045990 194715681912327210 180956620985147266) (.seq (.w4 4265545707493397 55105622480718790 259598253809929822 162766206030907334) (.w4 106332466150839118 30610418763628686 105730720782424466 221315526632347698))))) (.seq (.seq (.seq (.w4 188525766455138858 263815778490324486 50174673467410278 64670707792022466) (.w4 135605880802575718 91276123235095058 352898386693206 226661068842795874)) (.seq (.w4 190950851072824734 286757788714473017 50601872364866910 12179618966472986) (.w4 180926259937348654 109991640848075810 48627510259550654 162767043645998434))) (.seq (.seq (.w4 91271506144599982 30469676998532598 175858408846858642 227929626138187166) (.w4 220890054383014935 261706988262984706 254105153911069174 269869655201744574)) (.seq (.w4 173464243801363278 48627724998739814 162767043645998434 227927607337623470) (.seq (.w4 30610418754329754 230317829554242518 194715681912327210 134585745654620034) (.w4 177834498 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1569,149916247450673175124779181),(1523,7849926418386576508996902811345069),(1634,76171181991682269598457932),(1619,4746484987887407634827445734195216),(1770,89727575462193223480487863886241407016),(1249,38884097454227774443362373178141253662),(1917,106390195055573521653800977),(391,20690676079804353668576429197029554598599948134570112741244945),(1285,38883205020773643861141392852446158878),(1356,594278020089108965142234529868)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261140091300810061 162343993564399570 230317820964047866 90148216457104426) (.w4 221312009186642878 188525766455138858 85506075194498206 95775092835420990)) (.seq (.w4 256917764654171818 174023366832490898 170506802336173838 194717232269434010) (.w4 83216867347603330 224266989545001670 190912904819579018 101262381811959326))) (.seq (.seq (.w4 174023384012883626 105632193208454926 91276123348339662 172482452962351402) (.w4 223809473578996614 108158896551042258 106332466161062734 131629897475227790)) (.seq (.w4 243835388824590402 223846967616274654 109003596478880246 178671977443036650) (.w4 107739707917015750 107031227289508482 162486384654616094 173323502028001806)))) (.seq (.seq (.seq (.w4 48626634077046630 162767043645998434 106330396091157498 495366735468878) (.w4 352142245167974 226661068842795874 172482452962349958 268323964069057558)) (.seq (.w4 230317829554242518 130815734024019175 79028147935975642 178671977512635678) (.w4 255514070687881926 55102001660233414 70667412905190 30470587499872266))) (.seq (.seq (.w4 109566920185414502 162346059619440938 66647861719143230 174023384012883346) (.w4 285350224896398118 175893631870634938 133775077998663857 47500360505298658)) (.seq (.w4 263817376327868326 48485548729245570 162767043644560210 79452455260752990) (.seq (.w4 12033426880662802 134478782586358050 162342142413702026 180956582331487042) (.w4 12176217439276317 32300308249120090 135466861284360202 248475911082709510)))))) (.seq (.seq (.seq (.seq (.w4 169099332831223770 276056950886964926 135461290760015618 34556574697065962) (.w4 268316036582146190 230323919846048610 220890831690733518 226662924212966134)) (.seq (.w4 222440928415259802 194718366206987298 60027461588426626 63263015036847462) (.w4 49189665632748886 48204065132840306 162767043644560210 227927607337623470))) (.seq (.seq (.w4 186519145876229214 70444599943301878 133775078007183186 47500360505298658) (.w4 162345969267580838 66645142925939522 88736960034704190 49190563281438054)) (.seq (.w4 48204065163904370 47922581596609670 162767043644560210 111397014227459970) (.w4 127018136657368055 223848135859180502 216387713124732658 34552039117882250)))) (.seq (.seq (.seq (.w4 268316036582146190 230323919846048610 220890831690733518 226662924212966134) (.w4 208508342274563226 222438875314718406 227927607403023454 173323175600524322)) (.seq (.w4 194713671818220354 95773392043712386 63263015036847462 172479102751147350) (.w4 105632193208454926 109424314323474767 124067833625378830 62842855740473682))) (.seq (.seq (.w4 221738245881271618 263817698392345034 167268100570289566 50318563539882846) (.w4 218076356782004498 48064482994490482 48485548711675218 162767043644560210)) (.seq (.w4 162344053876395042 20204210327232386 62876974975065727 123748409369234681) (.seq (.w4 124060982968785550 266213018986807818 493498188104230 122657692537396262) (.w4 62843048829853310 218076356909796830 162344113806182350 57634610736209226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54537256399210390 167273396283711406 283800480468374366 174023366832490898) (.w4 160938285190288166 110135165769814526 194998817949849934 195030331037778794)) (.seq (.w4 28643839171304417 124061408120867870 79452928673252890 162064167854605926) (.w4 228489792890642047 30895664807217326 230323932959016130 169097013558320526))) (.seq (.seq (.w4 34269593446974294 12034024020843558 106335554256702762 66644159427188490) (.w4 48485548696340642 225816523704830970 109287828863521426 47922581596610434)) (.seq (.w4 162767043644560210 26113759892020582 217058725600624658 228488620191189982) (.w4 124067124913834158 78776170775410 30052614198992270 112097424536968694)))) (.seq (.seq (.seq (.w4 59610063877639466 207520701549053642 66644159427190118 48485548696340642) (.w4 110130308276751354 227929531547062930 48064483205123106 135605833674851666)) (.seq (.w4 72697369338417682 192184232364280106 91411878652613726 50315797626293598) (.w4 66645142974698278 60026246086723966 169660521873869698 169382891003384674))) (.seq (.seq (.w4 47922581596605474 186266459010014871 179510694331351450 112663823424225722) (.w4 108158862253164486 173463917394596646 112104545663652682 179551140173124102)) (.seq (.w4 40746932432208277 232853552545333438 196259692484433338 84656917178420386) (.seq (.w4 12317788130972626 270573437033972882 351858858597418 34270770306942198) (.w4 6966885790319006 106048959554584734 71328702333938 82263486664349714)))))) (.seq (.seq (.seq (.seq (.w4 111823014967579206 173889574365891754 173041704918913542 109991649448497978) (.w4 57634610855484746 285348549778015590 174451008194022330 283800480522900174)) (.seq (.w4 174023366832490898 111117214312502054 191476961765332746 109285350707370142) (.w4 85499486656991750 169379046897157582 211564886787294614 94367511823583250))) (.seq (.seq (.w4 235667232834259902 263815778511821090 103656392216221086 174590031933015398) (.w4 27099767281125326 129975122899435962 41171580312028814 275212521505887326)) (.seq (.w4 232005751733165098 194715604543019510 167269865778120246 48064483098563422) (.w4 269304450394031442 62845621491532678 283800480520930710 68336758741080398)))) (.seq (.seq (.seq (.w4 172479102751671654 211565548298374926 235667950132332562 94370720258135382) (.w4 70300293253368358 194718366206985622 103654992029354366 105632193102021990)) (.seq (.w4 167273396347933398 109289615565198174 47922581596610434 162767043644560210) (.w4 62874853127034634 112660834048480637 113088436861601182 207378297662015786))) (.seq (.seq (.w4 184015054162168934 35396524146236458 164595282300698626 112100890763794882) (.w4 107031828660160250 173182442407133538 55949093810934590 105624964672194218)) (.seq (.w4 225818628075623126 227929531547062930 48064483205123106 135605833674851666) (.seq (.w4 129373317542253074 4574099578494246 173886134208757762 283803087517323782) (.w4 18225634909326286 39336276427740606 14847807169299162 14890911577080222))))))))
def a8 : List (Nat × Nat) := [(1356,1557190588018238115376819966557485488891214812581959835721),(1201,87400878812315720099169605682198716433),(1849,4503011882746466515321452807921694),(1277,38884097530984288709801493070818844745),(1619,579404905747974564798272184350),(1157,67794948443414160258846171429245050904),(1385,160187394037447115097776201),(1474,26920092179288708825494216342086688798),(1957,2372478964047851978683381157160948453324754595627938332700),(292,10684752679836350132464412198841856706797130773948971845458244453145968656),(88,220529561549948466804050177355124618543120),(1865,179608231313039678652309387638262076774844294343303180),(105,54283174281898826139515242291369890887654965814143725057505326494087070711816)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 262549544784563653 108158862253164486 173745723073041230 14886234341842818) (.w4 132792715847729177 233840291307785838 132196077391516178 126141951473680962)) (.seq (.w4 196123627834906058 128989488053423718 75646513808479678 222722523567168806) (.w4 263817376422889762 174023384012884350 111115539275256614 162770041384929490))) (.seq (.seq (.w4 232005751742862142 3765099592488350 195873901284105185 270573437033971817) (.w4 35396524146236458 231588560053011326 109991632258406850 209593419687859614)) (.seq (.w4 194573320830256242 173745727378757062 162344509046982866 12180842935260999) (.w4 75647020808998138 178528087517891602 125611968677615802 106891799604428906)))) (.seq (.seq (.seq (.w4 79453246603201478 263817715620451150 48626561095507842 135605833674851682) (.w4 213252933522231826 109001998738458706 119416233489538146 52709829450732570)) (.seq (.w4 109849168129627910 203858623509502166 31455874708217334 233842417371643906) (.w4 71430217589002758 169666882720826742 86206880773246010 174590165076477270))) (.seq (.seq (.w4 172478759235426578 3767972925606946 66083550148761753 78186866763696426) (.w4 48485548729239398 107876747305486054 24953020339655374 124060922773963986)) (.seq (.w4 75529171311246 253546803723960334 94364853191515638 162063051209902630) (.seq (.w4 14853558133658114 263817376178441166 174447477675070878 47922581596607182) (.w4 109289551165330274 285348481225662338 174023384012883862 207522393835901734)))))) (.seq (.seq (.seq (.seq (.w4 92963375384789347 173745723073039422 8093730601075111 14854735066759938) (.w4 112101028099723974 232012778418803198 71573506425690 254109272641044494)) (.seq (.w4 12458542688569034 66645142974699274 169382890894329446 195837677527566738) (.w4 227933023294789906 48626887699139514 135605833674851682 275919296046404114))) (.seq (.seq (.w4 218079354708624922 66644155082803410 86203191279158886 12493744228599126) (.w4 223709477159636301 163607710421814618 275212169406120670 32441071276065742)) (.seq (.w4 232012817075732482 173182442407136290 174030565334261066 12495419347505958) (.seq (.w4 3307913190375945 37936993033191426 237218888632176070 161922305125584302) (.w4 162341073072361982 167973553403267902 48064483098563422 109289551165326674))))) (.seq (.seq (.seq (.w4 285348481225662338 174023384012883862 207522393835901734 58899001839747427) (.w4 135461368249387558 162343173340073126 48626634124631370 174449243099170146)) (.seq (.w4 48064483042595534 104360323574367570 109289315001109674 48626561077940742) (.w4 47922581596603746 114076201946088595 232007173367300191 191763235399343158))) (.seq (.seq (.w4 48627892637078022 105632193296139618 169382891004041490 86210372520974670) (.w4 172479102751147350 12461600800313102 39062674061172375 237213038895891490)) (.seq (.w4 125612342384204226 50322059664496302 162341072960815198 55949093870310210) (.seq (.w4 169662334401316522 174449221547658298 47922581596607182 283800480520934846) (.w4 68336758741080398 172479102751671654 12496785172401934 277045415928207377))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129837400586912666 162765291315858922 48627892509413894 167973553403266402) (.w4 283800480468374366 106328634933578130 132230053766136979 162344028111445666)) (.seq (.w4 35395489082835734 162627452854407750 58337460791181407 214842104768432590) (.w4 117307537758689826 79452928576786026 162767043645477382 101262381906463798))) (.seq (.seq (.w4 107883125369801150 109287828863521446 195837677527566738 163608809874589590) (.w4 231584582943446690 275922671700511802 25825700630957378 203858262856372778)) (.seq (.w4 35396326609328002 231588560053011354 173182442407139778 110130376911822154) (.w4 225819276551457742 48626887697697826 135605833674851682 20344943479722514)))) (.seq (.seq (.seq (.w4 124066957293456862 162064159317757358 101265577154777642 169382891004042374) (.w4 195837677527566738 68336711499847954 172479102751671654 120226256930803470)) (.seq (.w4 72045933174474 129837413495675158 162346544827535114 256919375294043550) (.w4 86206880773247654 225819276557747542 48626887697697826 135605833674851682))) (.seq (.seq (.w4 231412609300501010 129834381224903098 106048959759457998 172476216700114962) (.w4 57637282295124486 233837422291389314 351880389530130 173180840386429934)) (.seq (.w4 277467627524428302 270568188838874462 231583539268099114 103659102412151234) (.seq (.w4 225816660923188582 283800480468374366 174023366832490898 163612297469039398) (.w4 277467782039569554 12456524149755378 48485548746150406 225816523704832850)))))) (.seq (.seq (.seq (.seq (.w4 172478759235426638 12496785285123106 100562095993068485 112101028059089494) (.w4 493665841778154 60730092624745710 162347025758751722 101262656699961870)) (.seq (.w4 256917764654171538 167973553262370734 109289615565198174 47922581596610434) (.w4 162767043644560210 218215625431750411 12492838021568802 114071198268725433))) (.seq (.seq (.w4 162344027933972534 48626561095501670 47922581596603746 189509262340952775) (.w4 162767043635119510 41202379377542826 206534413955963037 114071206898767534)) (.seq (.w4 12460428301632658 55945760965071654 97602927835940522 109287828863521426) (.seq (.w4 12491914572663186 91411878554700653 81282808045702902 127126297930434942) (.w4 242420454774473274 129975200232708374 173463908804661778 49190717946008990))))) (.seq (.seq (.seq (.w4 48064483180086642 127194750050698578 108160709233934457 127158831216270126) (.w4 173888247116660866 85503966424666630 172479102751671654 106332500510969614)) (.seq (.w4 82268532003932370 106046953870659038 57634610825337146 172479102751671654) (.w4 41206021616111374 162344367370866205 70442017511936830 175434500025945422))) (.seq (.seq (.w4 94370720183159754 4577848951114278 95777803129126914 167834782867195562) (.w4 12456524176362446 169101269905642942 167271459400784146 283800480468374366)) (.seq (.w4 55944614102370706 172479102751671654 221699635302436622 204286767277871994) (.seq (.w4 95212744247152094 12460428160996694 162342129528669514 97603280030080330) (.w4 12495775859282646 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1391,129968196510638517253415071),(1474,401140632916818683531176255518),(903,159216226463668406218931983740638154079748993078152500111344943121),(88,68141479860025766238457198176490235447717479369441703703829704024185069892076507541282889)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48064483098558817 109289551165326674 48485548713254786 162767043644560210) (.w4 189510047132388446 192183274620388674 50315797626296610 162767043635122982)) (.seq (.w4 57634610736209226 224833242272171574 48485548743920734 169382891004042374) (.w4 47922581596605474 275922642832495883 193447725851807474 106048959554584698))) (.seq (.seq (.w4 120262608520288274 189506505056919242 4574816627917534 232010772518077422) (.w4 12459092508744182 173182442407138126 194718366217343806 110130376784152958)) (.seq (.w4 224830223064569278 48485548743920734 169382891004042374 48064483205123106) (.w4 135605833674851666 25831235778613778 355294753266010 110974535477821710)))) (.seq (.seq (.seq (.w4 92957353724412910 94367627905402834 232012817075735078 113789723330419190) (.w4 111819372724030634 173323502018302470 107878448129840542 109289551165328442)) (.seq (.w4 48626333558179734 135605833674851682 206535920465056274 79029689817828694) (.w4 171777601636076570 91411878558241534 4579597044616194 173888303167242242))) (.seq (.seq (.w4 194715608848208390 97603344499017574 174449238727529174 47922581596607182) (.w4 68331385848927678 48485548696343790 162767043644560210 250163297382077143)) (.seq (.w4 70441949907721030 91411878558242542 169662875587120606 47500356196047194) (.w4 103655193991906618 174451008182355686 48064483042595534 59605601334789458))))) (.seq (.seq (.seq (.seq (.w4 283798998722479814 174023384012883346 61155405946360614 4582430586405218) (.w4 113934077287661570 59606151107775834 224828517808801482 167976168992345182)) (.seq (.w4 227929531594904414 68333992834960314 256917764654172990 174023366832490898) (.w4 283802112524489510 258573175193275426 121389783894399102 120826864136953294))) (.seq (.seq (.w4 214279472661203890 116745468262028522 216955056730742030 109289314870035334) (.w4 57633597141485414 48485548709841570 174023366832490898 41870448761835278)) (.seq (.w4 70302054289047554 285353308669938798 194717232286473370 162343916304274214) (.w4 118402059878863666 121670833653094422 14115890132098378 270427846252626570)))) (.seq (.seq (.seq (.w4 173745735821230654 25830618517019126 173182502418448394 82127988002624014) (.w4 189229805986186650 121530508449487414 122515546522983410 11897323703047454)) (.seq (.w4 174451192990735718 110128053355224718 218079384778773198 162625502940961102) (.w4 77759547576616806 54537256399210038 174023366832490898 107880252080329510))) (.seq (.seq (.w4 14574381074292654 232005751742858190 162343916304272738 111120908039426866) (.w4 220611543003863375 12174404884303210 258893505403748474 85503317884996978)) (.seq (.w4 49189665647035778 170365974614181234 172899721978647286 86203470602243014) (.seq (.w4 48626835938411862 135605833674851682 121669983294001682 181243361582325066) (.w4 108721610353477669 268458019723742570 121251421486652794 73959729988440902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162627452912998898 192743720633044322 49048515873411938 162767043644560210) (.w4 111258261025657702 199113316008662430 12182153144637821 199079566151193690)) (.seq (.w4 107738277683862842 70445854094855090 173323497815608714 48627724998739814) (.w4 48204065132840290 47922581596609670 109287626963882834 5559270539070458))) (.seq (.seq (.w4 79449557063368902 34276534365392166 121671237538742274 257625184642997578) (.w4 6123010604204766 109571163426848774 121813559835302186 283802421787036602)) (.seq (.w4 271555133526283803 121676266842166302 269867748140588362 232005751733164366) (.w4 194717232286472630 120546935257109286 181239655138659258 120826863965902213)))) (.seq (.seq (.seq (.w4 213434386315283850 116747276425300254 199076916284293466 48627725031641922) (.w4 162767043645998434 269867748210312278 232005751733164366 170371437946015106)) (.seq (.w4 109571202293240558 121813559835302186 283800368753742642 105345739324756486) (.w4 121956041104760210 116747341029383786 199076452248394806 230317825259143342))) (.seq (.seq (.w4 173044604081605674 48485548738810686 174023375422686706 285350224896398118) (.w4 5564458942664066 269867748175315142 232005751733164366 194715591620365666)) (.seq (.w4 199111585174855554 108158862253169957 106049260377545494 253688091036156250) (.seq (.w4 231872079590789798 199078346374320990 106335408162539730 50174673489566030) (.w4 86203191279158838 48344961529742678 135605833674851674 121676266829845010)))))) (.seq (.seq (.seq (.seq (.w4 71414731316554 105627202417138114 283803087516799494 236792376982411599) (.w4 191899252822708914 121105959667434046 94788672026512190 49048515841296134)) (.seq (.w4 47922581596609670 104360586543174502 170510010623135114 241157021520304426) (.w4 48485548711676930 162767043644560210 122376522605730970 7810957488525830))) (.seq (.seq (.w4 108017965960727934 118438995361858794 86203470511020074 173325353042380118) (.w4 3588847007761358 164740258862399502 104360586419573738 231584729103930178)) (.seq (.w4 106048126501588010 121957003072445126 120548739029994490 226662928548826030) (.w4 48626835995563422 135605833674851682 121816158374924818 122379297154470706)))) (.seq (.seq (.seq (.w4 162343916455139662 168679031801025099 253963866553780086 188521561583847938) (.w4 106333973759855054 50176004989195046 48485548732254654 86209552139355522)) (.seq (.w4 121811631258273110 162344414521004850 272399592815495027 118434159297108930) (.w4 258326934846245210 238200245697581642 261138596575124166 121952763839185966))) (.seq (.seq (.w4 105204478766943642 214420592439004054 170367933166062634 109994209298420362) (.w4 52566931562235750 48204065132840958 47922581596609670 162767043644560210)) (.seq (.w4 6971833680989218 120548739029992534 79592991913217414 121676266941648278) (.seq (.w4 283802099758992314 196827993972317439 355552651051894 35398495649991658) (.w4 104364589546017902 231872079587382778 110129925958734686 171414222))))))))
def a10 : List (Nat × Nat) := [(750,48967362416596145482047518),(1619,401136703243808638533932490782),(1855,579404905268278154088531173406),(1307,156393698641971669602529380354103844229209058292562048089231636567316353909884820797447804074701717867046977254211614)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122373675100347645 173182442357725518 55946241903889462 48064482985968998) (.w4 135605833674851666 263816135187042834 120548739029992398 172900958787669382)) (.seq (.w4 287287355142903198 20060720649276358 175436922242013462 167976495329122462) (.w4 170229068228661934 70445854049637214 47643378691149194 173884501948958022))) (.seq (.seq (.w4 55945236881544002 86203191279159970 92114148609690326 172479102752195958) (.w4 263816135187042062 173323184257045350 120548739029991554 172900958787669382)) (.seq (.w4 227927762122380702 257625176010296675 120545393324529618 121671276189650014) (.w4 162345969450945466 48064483180092746 135605833674851666 285383777318933010)))) (.seq (.seq (.seq (.w4 133075453705784917 111253983368512450 132929914430231362 162348743849874226) (.w4 131942265301797819 15414081500288698 162344487639259574 117412649634828818)) (.seq (.w4 71285137849392478 57633687492953678 162344551957334178 43283003440536635) (.w4 254246299272282878 133356962988099770 108158922414427658 93944964513209034))) (.seq (.seq (.w4 220472532072992454 93662772127141462 49190563281438054 14570468407838066) (.w4 232005751740236262 110134001922805062 172900061201765790 230317833849340454)) (.seq (.w4 231587439080834062 162767859643521526 109142687870718782 108157011081758598) (.seq (.w4 38921897849853950 188380016653049138 91129922549908890 173745723020218070) (.w4 64671798688156726 135605880802575718 31739694602978390 172477153002462362)))))) (.seq (.seq (.seq (.seq (.w4 230317829554242270 231587439080834062 71414758835070 194715591630723522) (.w4 263816216743452590 173323184303575558 1618839995058363 124348707151878670)) (.seq (.w4 173323184190463306 24706535235689531 70865394986194570 88179400264846234) (.w4 233138858687138882 173182438122917462 13867919094125382 230317833849340454))) (.seq (.seq (.w4 231584007546409706 173323184155073014 255054703510097162 262975979311530750) (.w4 104503334005706438 10203783595622566 91128556759096938 78605965417842382)) (.seq (.w4 173462856612514746 48627725054448454 162767043645998434 39054865624662146) (.w4 31739952302326950 231586898111700122 71414758835070 194714110008957378)))) (.seq (.seq (.seq (.w4 162349353743225638 133035335560270642 129134546411259862 231586897930161478) (.w4 71414758835070 194715591630723522 162348743849877422 14252070607331202)) (.seq (.w4 22729802401781466 24984879195161378 260717303173683666 209914024875067614) (.w4 78605183698146538 131941646603453646 109285904602045930 57634035310334798))) (.seq (.seq (.w4 86203191279159970 135605880802051414 14571619448592886 111115595025154658) (.w4 226665586963451206 13867906301103162 352631875895310 204140686999094114)) (.seq (.w4 124348651215586254 263817698440580802 107883993134863774 268460827696532410) (.seq (.w4 162344066709258842 62284087811738626 21185052908523018 130255876246277774) (.w4 108018910801107410 257768640681412830 108159996183385934 184436613883429794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2744739834168258 173884502156057102 66642557414871874 48485548746147430) (.w4 48064482999731586 135605833674851666 4579257775364598 31739952237838946)) (.seq (.w4 110134946734740202 34275808293886390 285351199943753730 172900958813097422) (.w4 105626777367420234 271555137831607787 66644464338933254 110134946691483438))) (.seq (.seq (.w4 263817698440580802 109008968351457154 69035764631274702 10203787946564934) (.w4 49752572701253226 48485548713248614 162767043644560210 31739952205332638)) (.seq (.w4 110134946734740206 107881514703722934 33848364653808570 34274872212655082) (.w4 132930352571285506 109991645173191474 263817376431153070 126454534046779087)))) (.seq (.seq (.seq (.w4 131097616919495250 43284562399134498 108018910801104502 257768640681412830) (.w4 267615634888787786 61298338218185850 33850718201908950 105626777354046442)) (.seq (.w4 257625171651138294 31458477437815866 173464260931814278 103655193943151430) (.w4 63263015036847462 172479102751147350 173323184257044238 204141004632162434))) (.seq (.seq (.w4 124348651215586254 263817698440580802 105667377693267358 172481048340791321) (.w4 269482395232180726 191476185503438141 173743764519717322 48626397851747670)) (.seq (.w4 50457634585904482 53130013605726846 54291141893622742 185987036857306741) (.seq (.w4 208224973249905226 183734446805419390 133073984903646298 129128185399805890) (.w4 211142752542186 106046777692848138 166988390916756038 214137901981962926)))))) (.seq (.seq (.seq (.seq (.w4 109564390487166218 255515513721258314 162627126496267234 57635358160261946) (.w4 87751531324443454 48063516618327398 48204065132840274 174023392603081186)) (.seq (.w4 174588125048673062 14571619448592886 204143074822783886 254245496211178446) (.w4 124348651215585410 263817698440580802 69920008407815582 16396623937209493))) (.seq (.seq (.w4 109005254402184950 170506540390747022 257626464401430094 15414833285759986) (.w4 278872331756440634 7388772082064422 106329305015058758 173182442375027770)) (.seq (.w4 48627892617548614 49048515868689762 256917773244369378 174023366832490898) (.w4 174588189473182502 173323184257045350 17100002128494722 34275808366757030)))) (.seq (.seq (.seq (.w4 132930352571285506 133498215932564274 283805196335909818 190489708926371779) (.w4 107312693602749586 107033310411036678 48626561197216266 135605833674851682)) (.seq (.w4 32023055091962386 162344766626272938 113194257413643594 918030140644630) (.w4 187533572974251606 133070634740030730 104219436594039290 100704199243930494))) (.seq (.seq (.w4 226664216998122830 110131162710744218 278874685428531214 275213122916523046) (.w4 200906413212631250 109708095670257602 71414605092522 174590186724465090)) (.seq (.w4 162345969308995022 173323502028001806 101266565204610102 48485548701714942) (.seq (.w4 89017958226659898 86209552125855086 172479102751147350 109291320661053198) (.w4 98405350 0 0 0))))))))
def a11 : List (Nat × Nat) := [(2027,5977402668106163757086),(1806,673501043672245511615056027679),(1914,362087358232208208995045407167943958282252),(385,4549904674957623442974431860423015671710924824),(750,475417941968306210997004738591)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134161235319791533 162344637861404090 43284741861774130 132085463576281854) (.w4 267756466973253518 129274639618739930 174023384012884350 225816523496426446)) (.seq (.w4 25832396643310070 271841487500673034 135605833614563550 283800948727812626) (.w4 54227289789109042 167131838529471918 109287983478411950 48627725004113510))) (.seq (.seq (.w4 48064482991605090 49048515868689746 107032330965550578 48908993951635398) (.w4 135605833674851690 208332739250950674 284257933007717490 234119228021348157)) (.seq (.w4 198937651997773434 32722498993065230 173604985584685874 48627411600739382) (.w4 48064483180086626 61575921935123794 162767043694237918 12598129170912038)))) (.seq (.seq (.seq (.w4 215828399836602242 134196392955546226 194715269545394534 48627965563177342) (.w4 223985591869179234 48204065163909010 162767043694236498 12639850483225382)) (.seq (.w4 78326869824444433 167133320351784402 57637943731229414 61575814484264854) (.w4 135605833614563550 162344788145672722 40043793880421170 133915038101996694))) (.seq (.seq (.w4 102811769735420570 166991929962862462 110411065846078310 261566323802440266) (.w4 12600087817952498 45107419471355322 492591946728546 231584471272457050)) (.seq (.w4 271841680848001426 128007224827649494 109287936283839958 173464239506657798) (.seq (.w4 194713671818351430 85499529642057602 48627965563177574 47922581596603746) (.w4 86906895901329978 172479102751409502 285348528409612046 267791479398403158)))))) (.seq (.seq (.seq (.seq (.w4 263957095849465981 29203907263794766 46096460217130418 32728598032352194) (.w4 173041704918913542 109991645153399610 30610418783292474 41025907716326706)) (.seq (.w4 15417783717134342 233841566781741494 40709747818566162 43700259335635618) (.w4 148975173568764974 172196833298944126 146301178389925982 145175304251838622))) (.seq (.seq (.w4 144049438703685818 142923564565598426 141938423620899054 140953291266396426) (.w4 140390367081992482 139686713999429950 139123802700058970 138560887105851778)) (.seq (.w4 137857234023289254 137294305544049086 136731372769972686 160796710278468526) (.w4 156574765838569070 173041704801599926 136591034747654970 135886200514875174)))) (.seq (.seq (.seq (.w4 162345247757374234 229481135746257306 174023384012884350 111115470555779878) (.w4 139968721573190134 30610418783295926 230317825259144334 36143058371543934)) (.seq (.w4 237776465492514221 151927220457246282 110413921964463462 214277402397445042) (.w4 71008713851079114 173463908744498246 95779911844434758 97180698190481898))) (.seq (.seq (.w4 106330395871085942 155168361736638674 173325353159037798 41870057784148338) (.w4 93664189597549814 230317833849340454 155590252072079554 220470577885680362)) (.seq (.w4 204140687000276026 194717395393250254 48626776029994882 135605833674851682) (.seq (.w4 267334807424569874 111253983368512450 109991645153399302 55242494350495939) (.w4 76951543991306418 26952549749038329 134758492422996202 10485974927904350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117312661571837546 128987417766331134 20620389361064530 260724179496012802) (.w4 162345299349804742 109991649448497986 48485548722036610 62700013543425798)) (.seq (.w4 172479102752195958 233838603323379470 499648739349010 30469676990399334) (.w4 285351487519791506 127305345476104387 162347421029044418 174023384012883758))) (.seq (.seq (.w4 105625364210454286 257621164294340766 31461896118671658 232005751733163690) (.w4 172482452962353070 28788780452388282 250868608122815230 162486384654621170)) (.seq (.w4 109991632268104206 162770041428450634 72834000762147646 99293491445959354) (.w4 211461398484026914 94648024852011626 134758926168039190 194715269545004542)))) (.seq (.seq (.seq (.w4 103655133783590806 111119469206770530 50456513537313382 95780521867285738) (.w4 26954560010227199 216106465905017066 162344028020612058 263815778590592782)) (.seq (.w4 68329646256493982 61575698494982654 188379986567830086 250902680355019930) (.w4 197245804088724153 216105443692189562 91130030084261762 261566323780295642))) (.seq (.seq (.w4 173182442373324046 68330659950957378 48485548746147630 49189665678624130) (.w4 48064483180086642 109286798070973778 233840669266872022 493773224088082)) (.seq (.w4 231586898111693670 30469676990403366 34275808293886354 283803087571845122) (.seq (.w4 105625608972607406 250907928681317786 244679435755132793 280000516648409086) (.w4 21325098972547358 261709316197649994 50460138622750266 226662331449280442)))))) (.seq (.seq (.seq (.seq (.w4 30613764529659034 204140686999099830 232005751721231310 173464239506657798) (.w4 283803087601472330 64671798688156030 62700030723820418 172479102752195958)) (.seq (.w4 106335880650231566 267758403896280790 49469826419036355 110410138124091926) (.w4 258050016975323466 93663721274416282 49190563281438054 135605833674851698))) (.seq (.seq (.w4 162064129235292690 105625651936170490 283800905539717578 124032787775164934) (.w4 106890382453311666 230317859658597230 78492702933874 33847381013758806)) (.seq (.w4 122657692537134118 183876765026288174 174449251605615270 17663149881889486) (.w4 109283658469408786 57635358160130882 54537256399210038 174023366832490898)))) (.seq (.seq (.seq (.w4 107176564638552870 267756295026319278 107034620393623006 122939107524152270) (.w4 162349353760002558 208086572140108967 42013883453084182 216806107272120522)) (.seq (.w4 28506743982464194 198514013494641406 125611406047778946 124906687808478374) (.w4 85501359332728438 48627725004113510 47922581567112546 162767043644560210))) (.seq (.seq (.w4 106330439040830438 161785914138101462 162064232365363714 162345299284791802) (.w4 249040398528126850 208227730578936578 244258670797593326 94229072224391826)) (.seq (.w4 109286033486845162 91692558923797918 48627725033735734 47922581596603746) (.seq (.w4 174023401193278010 61577618411426598 69597984541840226 28781590696658330) (.w4 162203741368288454 40079870 0 0))))))))
def a12 : List (Nat × Nat) := [(750,58034416744178004272095305),(2019,940873120169152688260206993453),(1902,280421252030901782680136874706166145097801),(1105,180356520151366714900211619730971601514762745269526562),(546,133595711893288549493325981),(1369,181844023134912172123344928427490886059895482956244291905525112843),(895,123947580276757640082112264042220278395552726123764400445191232729821519036447),(1072,234141188493220137502295510131825525202978),(1150,236865109065021659356824924954899814031433),(1221,2687544723821613729809912033876540431740837961),(305,6369181751302389596338312479793183)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 241723948502551485 194991809467974854 263815778590198874 249072293935516758) (.w4 96759971807173313 211461106578426954 226664320003409442 241051021708825442)) (.seq (.w4 16396851585679857 183879243088992658 168256772053861118 169384291169406406) (.w4 280000121511418562 249038819164490014 50459635994264594 122939137538852794))) (.seq (.seq (.w4 150945893479027198 162344027917327802 283803087601470518 77759547576617342) (.w4 103655133763275714 48064482985968998 49048515873408338 162767043644560210)) (.seq (.w4 111115470695238630 11760064161221602 128004205473103950 162345969336782294) (.w4 267334296319136574 111253983156306254 109991645153399302 129979765763641851)))) (.seq (.seq (.seq (.w4 232541116334805510 113082823174193962 233841279140831138 278000420270314002) (.w4 284926483299238222 162345634409678986 174023384012884130 162770041469472526)) (.seq (.w4 231586898111697726 71414758835070 283803087621528002 104785980497433382) (.w4 184437477170286154 271553342530716610 220470216987053182 173604985584685902))) (.seq (.seq (.w4 105625458637343798 257620112182286838 31461896118671942 232005751733163690) (.w4 285351199977050306 48627660791811158 135605833674851682 28787912879215122)) (.seq (.w4 220046514057446142 32722499082191182 109991645153399302 109710161576794614) (.seq (.w4 277998440319091582 162770041373655374 28218632225133374 187289863642743550) (.w4 211464095753636537 62279785482881798 108157389118446642 212024490341375242)))))) (.seq (.seq (.seq (.seq (.w4 114070240513559070 162341163321727910 233840669266875806 25832396643308050) (.w4 31461857389772810 108021234414196394 197246968011724911 48627965562656634)) (.seq (.w4 49048515873408354 117132205451580258 26669932403169086 28218633077197850) (.w4 62280232089751086 261561260028271666 213430907292421690 109846608341962314))) (.seq (.seq (.w4 267613367219065322 112519705702897058 170367941747742830 226664946994315998) (.w4 30473027041172634 204140686999099830 70508362531926 162345999467747778)) (.seq (.w4 109991645153399614 93663721279395230 97181166343359362 86209552126117238) (.w4 107174932469318998 50179616998624186 172479102751671654 267757678100025102)))) (.seq (.seq (.seq (.w4 226627483322097582 30194915238022186 34270375131022534 32727416751325202) (.w4 194713671818220354 174023384012883862 285350224896398118 162349353734179770)) (.seq (.w4 242562807269590215 167271631181255786 212026349977801390 94225876650233330) (.w4 39480625904291294 210895141431738450 112097768319556646 150946288613789094))) (.seq (.seq (.w4 109285926279911522 57640662464401926 95773568122029974 48064482985968998) (.w4 49048515868689746 162767043644560210 267791479606807526 172480627670322505)) (.seq (.w4 135605524376916786 33817124275294738 235105249322271650 223709352465731910) (.seq (.w4 173604985584684066 31739527086279734 31461896118671942 232005751733163690) (.w4 285351199977050618 48627660791811158 135605833674851682 112385478508646930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82128869377645878 20621716491406638 119845957998155862 108018146221036778) (.w4 95773946183620822 174023384012883758 39057876543147790 110134001922802566)) (.seq (.w4 34275808293886390 283803087571845122 285353428966511398 34275808294145330) (.w4 162345634393817090 267761779906516382 96477431720614103 199361345999143066))) (.seq (.seq (.w4 76774681621237174 217090717652681954 235105172003427078 124062975877122314) (.w4 42855890318597926 190212670492970066 109565128976701738 31033984138418578)) (.seq (.w4 70375434552154 34411232914375778 253545205964669902 118571684004823942) (.w4 223707252231179686 52289919162454834 103656082951047330 49189931921245542)))) (.seq (.seq (.seq (.w4 285348528420095346 267758949362240442 283802408902528782 118860408964815063) (.w4 71414758835078 267759013834463682 283805853523054786 30188485688721627)) (.seq (.w4 34270628534091782 112101027986742774 223702471931010502 283802426082008506) (.w4 61579292498042798 278596470426081323 240591056394325594 32728868673883878))) (.seq (.seq (.w4 198656352959532082 174449311636587458 357296377365462 267613264068807622) (.w4 230606524625523834 271834542521129362 212309392564624286 162345999410993374)) (.seq (.w4 194713671818220354 103654708561512342 86906895901329978 285348528302916958) (.seq (.w4 109284693577632738 86203191279158886 172479102751147350 105631656259948302) (.w4 173323184257048450 162770161879259831 285345616513928282 25122455672757683)))))) (.seq (.seq (.seq (.seq (.w4 113088960665027378 107742710026280250 113508192480729714 261702392547311946) (.w4 162486384581482994 173464239516357134 256917816250929990 109284693577632762)) (.seq (.w4 86203191279158886 172479102751147350 105631656259948302 25830618517019126) (.w4 170791970861547530 31461896118672538 232005751733163690 283804487780865438))) (.seq (.seq (.w4 114068093190969971 220892940532255686 178637447083788242 205687974623513542) (.w4 129411584655294798 283802438966907726 174023384012883814 10525094510531366)) (.seq (.w4 11757032837415037 184580654200062030 162345999259735750 66647861699613506) (.seq (.w4 172479102751671654 173323184257044238 223737780991858703 113794452159007877) (.w4 252274892144838670 106188498889808682 94646611787451378 184585490317379870))))) (.seq (.seq (.seq (.w4 223705701738155150 68899034452659142 209349709222317054 226657765957507698) (.w4 30613764529659034 204140686999099830 21463512835097766 174732672046792834)) (.seq (.w4 173323171372145334 194718366158230338 95774538784638870 62700748034607578) (.w4 285353098148906358 109284693577632762 86203191279158886 172479102751147350))) (.seq (.seq (.w4 267755496256638734 124032255197776826 30899543071066370 109565094649731370) (.w4 71290043570578 173459953009361870 68333992786203462 30055577855528406)) (.seq (.w4 268034634734308298 230606112054247498 285348524112937294 109284693577632882) (.seq (.w4 86203191279158886 172479102751147350 267755496256638734 162349353843493818) (.w4 251182523008189295 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1712,7741251510852925196541242964756670855386862875694082346695383974043705702244464705600),(1072,510092957748705561727449243679),(2024,154914425750944214593551050156473787247963166254317599),(1769,356561189279045673916171542545),(798,4315541324143909570810842149912190086788071550),(1150,34230907028093357793347507275165876255),(1902,425900340396891006049494769737),(1546,75110063653282364701527168511785541777),(1900,1962686104705466990558002685691500787656835105),(74,203556489099502074030390081566311191304723896375459871),(1589,673482906279750126311435239435),(1709,3286139113094421563515239649583138),(219,3286139113094421572528487359324233),(1784,4301139)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124067124933107337 257626889724431402 108157702663379918 106186523242728878) (.w4 492660915772638 112097768319556646 217657868137991638 109287936174917842)) (.seq (.w4 194715608837985102 68329809447690114 86203191279158674 172479102751147350) (.w4 105632193208454926 118965705602042874 33851023363216618 173463908673199374))) (.seq (.seq (.w4 48627725054448454 135605833674851682 110134946605240850 34275808293886390) (.w4 161924422656131074 70307036500794038 119107263429151674 120127639127656646)) (.seq (.w4 251431081424656498 162344027959918922 283805196336303886 10631608501897166) (.w4 109003171370172474 231586829332321062 230317833849339942 173323184257040618)))) (.seq (.seq (.seq (.w4 24840980806272827 106051626687994322 2604676534834134 67631829963049998) (.w4 82128869392977218 110413595510906182 271136472996446814 119844231421304074)) (.seq (.w4 70306538130971162 173182442407136206 109991649448497986 52286586178706762) (.w4 48485548738807702 62700013543425410 172479102752195958 267756363786817294))) (.seq (.seq (.w4 174730881196956150 41870594659123266 30610418750915462 22448559253422814) (.w4 170510495885099026 31461896118672538 232005751733163690 285352600037823902)) (.seq (.w4 62284087794179970 28218504328973614 213432045587205454 198375225877793818) (.seq (.w4 33850666662302678 2744739834173142 170785013161725034 110134946734346990) (.w4 204140695403829686 232005751705502670 162345999467745786 109991645153399614)))))) (.seq (.seq (.seq (.seq (.w4 50174948530001310 48485548709841570 47922581575239042 162767043644560210) (.w4 240598907617091502 125615885726683643 190212670524294354 230320243355883818)) (.seq (.w4 78492702933874 216946853364040534 124626664459279398 172904175843873274) (.w4 77766123299213830 174023384012883510 107176564638552870 216779088786694062))) (.seq (.seq (.w4 226241661042755706 133773149590722386 162767043604323474 57634610720082318) (.w4 48485548737890978 47922581596609670 134054890814770210 94825278102246194)) (.seq (.w4 194716725603539037 48485548742609278 47922581596609670 203718143786785499) (.w4 108722005536738830 162345969408350334 174412938639902422 269167062978860990)))) (.seq (.seq (.seq (.w4 172477823010675438 109567405483559970 173323184257040622 172900095500557954) (.w4 273387593138672134 253538600337605730 126597375942132042 69602068990987994)) (.seq (.w4 162625502940301958 57634610919838522 48627849558166334 47922581596603746) (.w4 61575917734005802 162345969310042330 174449320378534679 242569275507280942))) (.seq (.seq (.w4 104363257946115754 43138473372880614 225817906543396566 57636955887308342) (.w4 48485548701715262 47922581596609670 283801283630142290 109567358157392930)) (.seq (.w4 173323184257040622 285353428915396226 219202007709156555 54258251031053734) (.seq (.w4 117307129843227170 162344028110917226 48485548731337534 53552076800329230) (.w4 172479102751409502 174588125073968910 128109879803187886 262831144520718026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162344027969228358 219624211552211778 174023384012883346 117344848172225318) (.w4 132645548805659753 216809427337809478 50457273851124462 183736371003721658)) (.seq (.w4 68331407264648282 89022996275857966 233835592498349422 39055789200053054) (.w4 219621204945214986 78166357251178 55944910510168514 50178727993610918))) (.seq (.seq (.w4 135605880802575718 35395489059901970 43142957328306758 109569398431356318) (.w4 267761779741892226 129798197140198202 183739497759055338 91695428010052870)) (.seq (.w4 48767032299165638 183876765005189986 55944910510164962 135605880802575718) (.w4 190493325278777874 134583804350108454 216808534030096470 94513635329252078)))) (.seq (.seq (.seq (.w4 108018146221036310 1197443417574662 35401089696471138 164600749806125386) (.w4 34270714469751902 75503534017594 43143120611907882 109991632258404870)) (.seq (.w4 68329809649931678 48485548701713810 107175735744205650 233835592554974138) (.w4 107039245979292178 133737116056624570 129272771109787626 106053057127715558))) (.seq (.seq (.w4 184443305441823746 492583361387586 2744739888831582 134055917336992670) (.w4 173884502066141458 194713671818088966 50737949820788610 48485548732254882)) (.seq (.w4 174023401193278010 107176564638552870 50779220197842862 216809577766001389) (.seq (.w4 167977989965152590 232011563003084802 43138464892650914 194715604543019510) (.w4 55946241903888230 86209552125592934 172479102751147350 109291320661053198)))))) (.seq (.seq (.seq (.seq (.w4 274793289744190438 43179395994029026 180813095937709073 123217794963413109) (.w4 197950642637837330 216809337295145722 173464217937712234 124627991744154594)) (.seq (.w4 162344517560505138 38884249273832110 498622117514302 20766182144674554) (.w4 219624271704949070 173464217994859538 274793289745634122 124908345657986018))) (.seq (.seq (.w4 106193527197241862 11752458606417694 112100104682541834 93104490892561194) (.w4 167974025781515282 79734343625546274 125332061464762666 274793289685994966)) (.seq (.w4 162486384712027106 194713671818220354 101262708131956582 87751531324442002) (.w4 256917764654172634 174023366832490898 283802112524489510 105632193156680738)))) (.seq (.seq (.seq (.w4 232717401021324730 162770041397648874 272682965197886270 82126807895182402) (.w4 275215510917549658 30469676990399446 109003579412647594 105624964672195458)) (.seq (.w4 48204065163909010 267757162762670930 173325352999387346 223991888312737526) (.w4 162767043644558370 11477842685001766 88740262926552394 170193292386312066))) (.seq (.seq (.w4 224691345245543290 255090045672686378 98731378933046754 104363331064237138) (.w4 11470331036241638 225816953076387554 162345969393798710 48485548743923102)) (.seq (.w4 256917781834566202 174023366832490898 109291320635757350 88743157681692590) (.seq (.w4 212483712448272886 162344659437293301 129837447746460539 80575284245533190) (.w4 194717868026304414 92114165790083902 43173941165491574 0))))))))
def a14 : List (Nat × Nat) := [(1902,48966882720191484196036681),(1718,2372494682407164044282234980708307650139988259350416162880),(630,48967288629627548366282825),(1653,1925013461150310869504992528470295622624896450294601433100),(1509,4178602278692640998333134804688930),(1758,42207857149608084316278976447401795618),(1424,41875550150661855274266048387493503010),(306,1022763261417090829991054051452386524834730478085051175450837350986507383438942242)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 256917773244368073 174023366832490898 109287626963882790 212727172611605707) (.w4 214876902553488970 261568896618270397 162344826849396918 206674587771175842)) (.seq (.w4 62278904923234046 112381837309839374 216108866620955242 219764094441032322) (.w4 106471206393021850 109007741236217034 68329646279299910 48627965530409790))) (.seq (.seq (.w4 89299600707487074 89017958226659898 86209552125855086 192604542284270626) (.w4 9505112828479962 170508563223348310 106330524685113782 275213157157117090)) (.seq (.w4 32024695747713030 34274532849422858 285351199943753730 48070023646485658) (.w4 135605833674851666 213821986789462546 194717868026304414 92114165790083902)))) (.seq (.seq (.seq (.w4 48908993815971190 135605833674851690 274231047518786066 213858596005153534) (.w4 109706064152563446 216392287185344950 204144685428968490 126981716381733382)) (.seq (.w4 134617308377842250 216109004059905146 43138546555095682 247490169725060506) (.w4 103655133805479830 49190563281438054 48767032299160946 109706064189133666))) (.seq (.seq (.w4 32724689655761970 226661068829826702 162346922819257230 194717395393250254) (.w4 267759555089080238 172479102751147350 214844436927549198 128710925143153531)) (.seq (.w4 101267179369729606 49190563281438054 48767032299160946 174589821560755026) (.w4 32729328082424678 226661068829826702 162489601511330598 71414719911594))))) (.seq (.seq (.seq (.seq (.w4 283803087553632706 104359919790956462 271274989981996958 11478504139986906) (.w4 226662928451180550 101265581562600602 49190563281438054 48767032299160946)) (.seq (.w4 47922581596609670 162767043644560210 174593025578437666 109705849282302822) (.w4 232005751733163690 285353918623324054 12744986997069787 185991997547545034))) (.seq (.seq (.w4 173323523581349174 13726859471426378 110132107635130374 35290554569265978) (.w4 120403925714799405 20619229705208810 237220718283525422 11751934716611826)) (.seq (.w4 253682949972364266 231872079611233154 214840945070117726 34270770458070062) (.w4 212450318926021022 194715617438274054 48626509570574498 86209552131229026)))) (.seq (.seq (.seq (.w4 172479102751147350 109291320661053198 267756295234718694 82124268506941914) (.w4 176561443601714026 174449311703962254 224692603614857818 98731379158748206)) (.seq (.w4 495765964265298 267896238124502758 119701324813238482 172902840082700562) (.w4 109991649448366598 103655958439204254 49190563281438054 48204065163904370))) (.seq (.seq (.w4 47922581596609670 283801283630142290 105632193156680738 162770041453747642) (.w4 239716228586476350 171493871679374746 119845992370345674 237220718274480726)) (.seq (.w4 116606822551717838 11613271695363178 120268569823215950 173463908899029954) (.seq (.w4 68331407275266886 54537256399211326 49189665632748886 135605833674851698) (.w4 267756295234720274 174732075146742234 71560632271822 283803087511427522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84095990254437411 90003219479464442 175045139554438018 135179600981066905) (.w4 173182760180976462 162344826885706566 61721658713344847 67629704041405418)) (.seq (.w4 50462934500969414 10629642498015258 255087365613093674 247631658782622406) (.w4 109003596428152454 52286586362334242 48485548701714326 49048515841295746))) (.seq (.seq (.w4 174728883968216038 109706149945737414 32024382119939122 233836382917038602) (.w4 492622222529342 352631857814566 30328935221232482 212445384107563410)) (.seq (.w4 271136404409749258 105631355689438962 267756432647848866 172479102751147350) (.w4 32587796074532622 71560863351842 283803087511427522 26532330337502351)))) (.seq (.seq (.seq (.w4 24842230664076074 82123212921048762 10629642498022062 107734575352184918) (.w4 41030430516775878 134623389980499482 66647251754225418 62700030723819414)) (.seq (.w4 107877992846919030 7389910012072806 204144685428971526 194717395393250254) (.w4 1342295609381382 25825670799228942 634003773259786 170790145686569834))) (.seq (.seq (.w4 257907930729745358 110134946606156730 285346393689627062 47922581765689998) (.w4 162767043644560210 23997001301991298 255087507282794922 21321757413016258)) (.seq (.w4 108020152095677978 105063771415449334 110974518316440758 191902108979763166) (.seq (.w4 257902699468228926 173604654820034510 101262656784372554 256917764654171950) (.w4 174023366832490898 88738209882771214 39055308198972410 32724814008616062)))))) (.seq (.seq (.seq (.seq (.w4 267754048902594770 71414758838794 162770041522297282 172479734277804862) (.w4 11196367708291110 22448559253422814 170510495885099026 231586898140533494)) (.seq (.w4 167134475502814110 98593109989891970 40470306557856934 110134946786775790) (.w4 32721807708198918 34275808299254686 232005751705502606 162486384748860046))) (.seq (.seq (.w4 48485548743923102 47922581596609670 162767043644560210 105632193158651778) (.w4 212731123011919290 49190563417623446 48767032299160946 47922581596609670)) (.seq (.w4 167976044360537939 109569948133957278 34269580590127506 210054534659120782) (.w4 48627892637075670 48064483180086626 135605833674851666 125329956855157266)))) (.seq (.seq (.seq (.w4 124628378303143354 493498432688946 88738604928670758 212451946982871558) (.w4 30470956898751819 109567482826135210 101268485020391322 104365555706824038)) (.seq (.w4 174730919898188730 49190563397307862 48767032299160946 162767043644560210) (.w4 267758026038644202 275604288183539102 110271634114025162 174449221583576278))) (.seq (.seq (.w4 104363339614196430 173745723023625714 48485548743923102 92114148609690002) (.w4 48908993815971190 135605833674851690 125331747853111826 124628378303143354)) (.seq (.w4 493785983554354 88738604928670758 162346544825311150 205236295625152406) (.seq (.w4 197951037731966014 124062490655529266 190495107790605394 233557205734724894) (.w4 71290043570578 191755826720342990 493498221534606 266243762116828198))))))))
def a15 : List (Nat × Nat) := [(1509,48966882720185435741036578),(1492,4315541325971435785926697903147475825748754556),(1891,34726293588687516507674778632273529411786859877945985199625360567663003013307334409109141568513925151)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 212447042113834473 172899228066843098 173464235211426850 77766123299214154) (.w4 48485548701715262 162767043644560210 237321814451620838 238030449499376310)) (.seq (.w4 132645566180459298 79026485677854342 75089958069438674 132650608472034950) (.w4 49048515849426334 47922581596609670 162767043644560210 71464414079814690))) (.seq (.seq (.w4 113930602506164829 260160503782252294 214979801326754478 85501290509172946) (.w4 11334579914214394 135186528863193562 95778601902343502 257625171537495398)) (.seq (.w4 256919508469354250 48064830934944146 25829467476264274 231590565831049226) (.w4 172479734277803050 285350547044243958 65621034866515842 184443305440906182)))) (.seq (.seq (.seq (.w4 120266826207920462 267757089620559854 30473791545344734 134622436541531470) (.w4 170508679291014186 173889029011739370 95773619676975938 256919263597626726)) (.seq (.w4 174023366832490898 285348592808825638 162770041469471838 4579300736045886) (.w4 135465774845329410 71462752069161478 66049577972866805 74241286467295386))) (.seq (.seq (.w4 56511605697878766 108159996160573610 184443305350201654 217658434926346574) (.w4 11337878402304210 32580984137777162 231588560209646246 169380928210016702)) (.seq (.w4 173884502005581806 173464239506657798 57634610736209226 62137080770397750) (.seq (.w4 174023366832490898 285348528384316198 162770041469471838 4579300736045886) (.w4 283803087571845122 280004682904930287 257905555734075874 109571996741997350)))))) (.seq (.seq (.seq (.seq (.w4 257941586154162718 134655546460671141 48067794600794409 103655133774808402) (.w4 172479102751671654 279688445487025934 171772168365347698 69597194365896090)) (.seq (.w4 135462712480304746 81419219623186950 141656592089155762 143767714616905670) (.w4 141093771059859462 140530855462375478 139827202379812950 139264265310638882))) (.seq (.seq (.w4 138701332536561786 138138408352419982 137294009191305378 151226784314757310) (.w4 151785980478820142 127017140213974438 137719313955229926 153059837684420846)) (.seq (.w4 163334370151170378 108023278674058730 183878216591810318 353722912538658) (.w4 35399148514775262 168256789233729774 231588560312668470 110131802822089150)))) (.seq (.seq (.seq (.w4 128567803989005006 156434479422965742 158967822934937966 160375253655032242) (.w4 109287558244275114 136591030452556302 135886200514875174 149260157443707674)) (.seq (.w4 85505027267695110 55945236881540558 48485548746147630 48064482991605122) (.w4 49048515841295698 174023375422686706 285348528384316198 162770041469471838))) (.seq (.seq (.w4 174589477967434558 173182811767640886 194717395393249438 170511328155901826) (.w4 86209552280263318 172479102751147350 214592820563480334 237216955825065529)) (.seq (.w4 223846868721802682 7389201330936430 118856706717581638 86209552171340294) (.seq (.w4 109291320554095958 173323184257043550 7388771834170919 280000863522881862) (.w4 162347932096862690 119030210438039446 127582164820888681 212731201299353126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49190563330593286 48767032299160946 174590143774793646 232005751710094182) (.w4 216104833657932826 48485548709841110 78466117014066002 170365953130829778)) (.seq (.w4 352632063073434 226661068842795874 127478243824571806 106188318372076441) (.w4 81564811418471594 131807669489045102 238057627126006710 7396498473553450))) (.seq (.seq (.w4 132789816744673606 6125969956212062 211147045274334 30470591794839562) (.w4 109571163614282598 173041696388749310 48626775827876222 49048515841295714)) (.seq (.w4 107175735744205650 173323184257048494 232005751710094182 79589482865431966) (.w4 111400269784746166 62738634108898234 119275882542470181 118714371473476278)))) (.seq (.seq (.seq (.w4 110269280502353238 43566179101904206 358335578178270 118856483371814202) (.w4 278876455081018350 110132408465953350 78463570030564046 214557627524122838)) (.seq (.w4 173182442407137746 97602927835941694 89017958226659898 86209552125855086) (.w4 172479102751147350 111402430181216014 173323184257043386 70890745434978))) (.seq (.seq (.w4 160554950824237506 131099248972995161 25826787476311758 113226893532405026) (.w4 230323730844025698 9078051341402374 278876656890224362 213149999170912582)) (.seq (.w4 66221014914371190 101263030275606754 256919263597626726 174023366832490898) (.seq (.w4 285348592808825638 162770041469471838 133490553538417470 109009845778452998) (.w4 90146254790756547 257626889677245486 48485548743923102 162767043644560210)))))) (.seq (.seq (.seq (.seq (.w4 162344766794173466 67732668535610698 129129976360142774 33570879837641978) (.w4 33605101884474270 11614426985596421 126453657896815594 131945370339580918)) (.seq (.w4 256777993498723038 119559861624307722 168256789275804654 174451184338411254) (.w4 90147530387294842 254245517801098950 212728040174718514 160515179370190802))) (.seq (.seq (.w4 173182442407136290 48627892519378250 48064482991605090 49048515868689746) (.w4 89017932456068594 172479102751933806 111402430179249934 173323184257043386)) (.seq (.w4 9499920213152610 194717395393249766 228494713796796290 120263420131481102) (.w4 92957469941110998 174449311795317926 107877434661213454 55944910472416290)))) (.seq (.seq (.seq (.w4 86203191279159970 49190563280913750 135605833674851698 233838736634743782) (.w4 4579300734865938 47364107134894082 283800368790968714 13306703216087558)) (.seq (.w4 10772755101057354 106186896700408366 11329954081476202 351863208351518) (.w4 35680623507082778 177405954188837870 183739858569862902 170229068226955882))) (.seq (.seq (.w4 134617574504994762 230039550138977862 173041704918780962 283803087458210618) (.w4 87752622205371734 92114165790083746 172479102752195958 233838736468807438)) (.seq (.w4 174730919861490194 47226135419882586 230073832611317058 226770823311072113) (.seq (.w4 247209334756804542 33991451562806354 173463908653407986 170504465824813894) (.w4 230880728210771715 135181984776388842 4126390158046 0))))))))
def a16 : List (Nat × Nat) := [(750,5977402675803886198857),(1902,1247920940261079661420574417079),(1691,777482561898794420710383280157),(630,3501560034694393004754763848695519684348600331),(1981,34458297005649856215375901),(1832,1569464024010695024172051288117498428548574590758044639266),(1524,633901772310076210248355561545),(906,5760590594049177035851826670575627),(1140,4198859924659065794915720483119138),(1634,41874880803906627939106636628140564514),(1756,52175971677217873386031597508108722187),(960,19654934804997692287900054915067456663795765345376032413497034397170689288211505073827773593204427899687194058763)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 230323967188075361 162348554966600746 173182760234979850 48485548738808638) (.w4 285349396002050898 34274867818338806 47364107134894082 79589482865430994)) (.seq (.w4 105626884677109942 111784876730294146 118856466301655974 79591175083597558) (.w4 162347713141737690 135605833674858370 47361564563935762 271243345728967122))) (.seq (.seq (.w4 80297899076026702 263817376268623138 188384989102317442 278879839461379670) (.w4 48485548738806086 285349396002050898 133072584643779062 162348743832438082)) (.seq (.w4 110132106747158402 109564149928100850 187540668464825058 131941646803731250) (.w4 254249434683219074 214557627524648498 160512550939987666 162347773071523970)))) (.seq (.seq (.seq (.w4 173182760234979850 174030565334261066 111402430205727526 173323184257043386) (.w4 167973540363145683 93244073058834674 57634035250956502 48485548734221118)) (.seq (.w4 47922581596609670 263816478727279442 172478759235426578 285065240929700898) (.w4 162345969449503838 94089532969097491 9081512957511966 1337794274990550))) (.seq (.seq (.w4 30611333578162186 109003579412647594 48627965555575862 212309336724276578) (.w4 48204065163906082 132930696113230674 134194653412793674 107034259626329406)) (.seq (.w4 1767926657515846 105627576177331766 172900958838792066 86945872835320310) (.seq (.w4 61720443132644621 22450212838774422 109142783384551702 30756864249888786) (.w4 132082951249920866 86912170178710262 7397228617990582 162625502936367430)))))) (.seq (.seq (.seq (.seq (.w4 48485548729242426 233839475264000850 47221522755949074 225817906484678198) (.w4 47784459928800994 132929781228314534 172900958953607634 216811423468854602)) (.seq (.w4 221875775206790646 61575084443244674 150943123191303498 47221509834610962) (.w4 132930648973444430 109287936224729310 85506685223113222 48627725004113510))) (.seq (.seq (.w4 47922581596603746 162767043644560210 105626884743039974 132227794711515603) (.w4 79026485574307454 9112977956473882 7389544946145745 130574494225471990)) (.seq (.w4 28924798770288045 129408440620620390 130538055795153514 131378722605304822) (.w4 220891600530120122 103656083144643078 256919263597626726 174023366832490898)))) (.seq (.seq (.seq (.w4 47641076576620302 7397241521242242 162770041470779662 173600729223205694) (.w4 226661081542890306 170790145630737190 19359915229125786 352631875895310)) (.seq (.w4 11478603108254562 285070862917370830 105626884626777414 19395297331451294) (.w4 128148022487878781 279296906692985382 107031209940950774 47922581667515426))) (.seq (.seq (.w4 285349396002050898 47644929212094966 232005751710089346 111398620487688102) (.w4 19395250003839930 111819295321169657 119844712462357222 48627725133353478)) (.seq (.w4 49048515868689762 162767043644560210 174726564647608238 111398620487688102) (.seq (.w4 21498242168589242 68897827499217877 162347433778810010 48627725014081410) (.w4 135605833674851682 10525416658377206 111682599451695893 11751934842178714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 167973553423846378 174449311795319470 21464891685929258 57634035299716130) (.w4 86203191279158838 49190563280913750 48204065132840306 162767043644560210)) (.seq (.w4 31878495224663014 70508493345634 160512555286206914 283803087454145630) (.w4 162348292866605667 96478801754492011 116609356441657086 279015345587820634))) (.seq (.seq (.w4 171071551885610042 88179211382365310 118855675910883298 120404587154183522) (.w4 95773456557345826 48485548746148454 92114148609689102 48344961530791286)) (.seq (.w4 135605833674851674 47085398000865810 285069110600336714 105626884626777414) (.w4 120436760660615042 128145329496069477 77762416721729482 109285290614654766)))) (.seq (.seq (.seq (.w4 257625261838244342 249038448579551106 184405205910228538 113545262439792974) (.w4 114071172504952737 69742153652046974 126034331601144834 231584466949440222)) (.seq (.w4 226664947085810066 47922581667519642 93662772127140002 49190717900260710) (.w4 135605833674851698 173323184257048494 4575422261824598 47507601992253442))) (.seq (.seq (.w4 194713538616299986 126069279558803330 251711302341563465 162344805374299410) (.w4 256919263638521358 86205046822212258 28499816168722167 206539520627641850)) (.seq (.w4 128708352377165954 48485548729242118 174023366832491222 162770041497391910) (.seq (.w4 22871187376149310 43418015713919686 126280631761699250 130118110863103110) (.w4 79168756480937554 220754152914357274 162770041522557446 168257278802334526)))))) (.seq (.seq (.seq (.seq (.w4 54223162330780454 183736401161815462 110273047073984182 71004753832383410) (.w4 19217369582471786 11610853697979102 167970447935605738 207948153974362786)) (.seq (.w4 174451192990732870 120404767588944954 109287936093258338 109991632258404870) (.w4 91692004873013630 48485548731336246 48064830913447438 48204065132840274))) (.seq (.seq (.w4 107175735744205650 173323184257048494 174585827159246138 44684674403472230) (.w4 47507601992253442 194713538616299986 197814400829071234 113513299231968314)) (.seq (.w4 48485548738806094 285349396002050898 31882330516298230 194717395393249410) (.w4 133068732030978670 162348743778437566 111398620487688102 128393811666734010)))) (.seq (.seq (.seq (.w4 233840299859968766 162344594957079058 143064001404767911 19637189758095286) (.w4 131949107067158958 145315874235027442 147849217746997298 148693685628375842)) (.seq (.w4 150382578439622798 151789682741809342 152493353004634014 153619231437426574) (.w4 154463639188606842 171352120612294506 177403824022031422 156431275361112402))) (.seq (.seq (.w4 156995904568758090 183877112925061854 107312689206071686 8374960852767094) (.w4 164601003302919930 110131721197394358 126457768076972710 154605454728829374)) (.seq (.w4 127864584683198234 197809995428989386 133634314798828142 17100968569016410) (.seq (.w4 155163083064410482 174590186722758866 47500356196048806 233839608396842298) (.w4 173041704869368626 263817719925773114 158440061652897938 0))))))))
def a17 : List (Nat × Nat) := [(927,2535583477988940301402618303078429),(806,82210534730934246690660363),(912,1280726653864239363838194035948167794672466146203162752650519114776587),(1125,1604855511177529021919184147701037847151545679326328058782921979270651540141809442676312705689644827721732)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194715153584951701 137155685474443138 136308421570137906 136028033219497758) (.w4 55945236881543998 54537256399211170 92114148609690002 48344961530791286)) (.seq (.w4 135605833674851674 111402430179250706 79593596395555770 20055180141302555) (.w4 230603728580185518 206532622905448606 189649089329302642 125049070392903634))) (.seq (.seq (.w4 47078139450691058 173884502065352170 95773946213765954 97604078887044454) (.w4 49190563280913750 135605833674851698 105626884743041554 124628378386238926)) (.seq (.w4 162345969449504538 238057472314479887 267760100425270114 257626889637923882) (.w4 86209552171341214 172479102751147350 162062553034854158 78464935846022442)))) (.seq (.seq (.seq (.w4 124629593690148278 123184256741741362 46655260262899478 28499854664335846) (.w4 110273051364360758 123502315187410858 47784210671409054 109289898991617346)) (.seq (.w4 48627892519376286 47922581596603746 89017958226659898 172479102751933806) (.w4 162204892546010894 122939528442876414 124060325867492622 214556734207101110))) (.seq (.seq (.w4 105626884638313942 136030833527426538 162243848012108294 275353396433585181) (.w4 492733696902186 112097467694252902 124060446032073218 109003617903250730)) (.seq (.w4 285350220591863762 164315954818124894 124631096970646014 162346480400798514) (.seq (.w4 2151262409789210 16818638837713862 14707073977876970 122656498543697106) (.w4 208088208508916486 106329339345574426 162064129286935058 172899807725555110)))))) (.seq (.seq (.seq (.seq (.w4 175153423300137478 170227234332940166 123218177365972402 230604810777591890) (.w4 93947219236421966 47643473183051230 122939210496542022 124345374318204174)) (.seq (.w4 285348481117130522 95774719223073338 49048498648844182 172901268089013602) (.w4 263817389178032646 86597449094862238 238622174752998766 277644989275113174))) (.seq (.seq (.w4 35543549568946757 28780831508204754 11759493991039810 109287923448876130) (.w4 263815950398984718 173322359566568666 114638859842163218 162349401128374942)) (.seq (.w4 37683611664817355 279155284406503297 89441742773360734 62560912485975570) (.w4 48907778339571610 56789339689387618 11614190819151022 39343925698566230)))) (.seq (.seq (.seq (.w4 35114014082139094 170645353687876590 162625503076618990 194713671782830906) (.w4 182189744744632938 116324501416775442 167696892952118998 50462440599259066)) (.seq (.w4 257342008754506970 114634238592355522 100034124357640110 34552786512713385) (.w4 35396962232895078 110132408403298714 109284538849235662 166145666783711758))) (.seq (.seq (.w4 114357260312580758 167692215734705598 100034124359081858 114915211048324193) (.w4 285348811832630474 90250967207059330 100985846095612974 167413184570395410)) (.seq (.w4 279156292649456286 273247384964759890 54678341817927322 166145666724858914) (.seq (.w4 50317051660407406 114491813101374682 54719749665524950 75227703210347693) (.w4 260716813612943438 267057121791377422 114638735289291374 20203785185759750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 75225121788198926 11900609306761618 85223741375447306 186128839541327190) (.w4 257626670511626926 166143961622188838 263815950393873006 116324810600811706)) (.seq (.w4 283800635036077294 174416125592018862 48345962431976142 277606841223546386) (.w4 61153992931740706 105204809544305846 116322718918970282 162349400971742302))) (.seq (.seq (.w4 114315694849465674 203866650793412174 32441071250506710 169378716355072582) (.w4 48345081824613214 115055398722274982 61152107392212114 165864415135468578)) (.seq (.w4 114635793283617394 173322359566568666 99997479540822546 80575418374491358) (.w4 263815950346029974 162349353885174878 219483199079876115 81986920725939846)))) (.seq (.seq (.seq (.w4 271134011976523374 277331658420722954 4997265352627618 114349576744534030) (.w4 162627474328458022 166143961681957690 263815950393873006 162768194661584058)) (.seq (.w4 257623376302640362 172900958955048154 239890567808917378 109142787762621630) (.w4 203583578213387266 35537420790865178 253546382785708034 263815950399246862))) (.seq (.seq (.w4 170367684007234746 196125783053275894 179934702120667510 166004937800353182) (.w4 225538698293511870 12177278291348678 115760082525559902 107034263763751730)) (.seq (.w4 162344221240133310 100136455148379466 59885276670007590 115477589762970794) (.seq (.w4 274089524951194718 166145666724205350 116182350877626990 105204809544305846) (.w4 116322718918970282 54679913938357462 162349400971877530 56760757966148402)))))) (.seq (.seq (.seq (.seq (.w4 203859727306131042 186128818043160230 107312702091101082 253265066938009882) (.w4 257339131000458438 166145666877689026 172899537161884270 116465238905130770)) (.seq (.w4 105204809544305846 116322718918970282 111537859233909974 283805853465904658) (.w4 253541860240039535 495083074815658 86484271180744038 110132408403302658))) (.seq (.seq (.w4 54679918242894542 116463808612732086 104359306582231978 173182442357722346) (.w4 115620955702104690 285348790357794122 111398998664876550 79172175258749171)) (.seq (.w4 115165788975598618 108721992568079474 57914977629181878 114912788561725006) (.seq (.w4 173603026985754322 114354279652070218 66746015650352358 199500842258467498) (.w4 249041812602293190 116186134627421282 116463572372884382 36247859922013382))))) (.seq (.seq (.seq (.w4 263815950492704014 114354176579800850 268741582157192666 30610418786435214) (.w4 41870332646458626 271841487500410882 162344191172481694 95634209338590215)) (.seq (.w4 115056412336659838 267339533036096686 33850872801198410 116463817140018378) (.w4 36243440254651314 257621349003629298 231584467051675658 268887267338688914))) (.seq (.seq (.w4 109991645153397794 263815950393873014 162349400971873466 80575611711070082) (.w4 24566841424380935 279156293529829530 173883578565201098 115620912752300870)) (.seq (.w4 41345036916691462 220192130632060077 94653294638599378 135603905233095678) (.seq (.w4 115762144253119702 135746584150348294 54366575578911550 101967795919848878) (.w4 272259993452347730 71799990 0 0))))))))
def a18 : List (Nat × Nat) := [(1222,5192923318764144336878575285321801),(2027,729663411634053193),(1972,61662596367265418106265745),(1842,428376219811374470297666789407),(267,38882515339609285230042327666921938955),(1934,2274927843628805908161187429909307227210235933),(1393,20463331312487756408969599253529669036725200207896),(572,9482356105203715678281),(1708,4237419290203685045161763156713092419213426764),(257,9482356099705016492063),(293,37271157691733899766654789067393084258981453045789),(1564,1449270746896866374407658495308177108574531583566378333975279957155852),(547,42987355120532371745923300074398122353128250544982964276537391344019117756502917573183767623390104945134200811019435053662114054403761881117)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 106052417023839429 41311901164701522 107883756712823986 82266136602153578) (.w4 54538377402191078 62559903147820842 181905039843330498 170506823756876266)) (.seq (.w4 174449285979116278 135607740523022738 109285449449804306 59885276697662102) (.w4 115761654428014254 80580198683579186 114491813047110750 263817376274514950))) (.seq (.seq (.w4 6369633260478338 11892483145145766 209496270591823022 165864428020110158) (.w4 272087143650366062 272296809947012666 114774937203710601 11895803202046034)) (.seq (.w4 173599745768496698 135749358542590794 36665661363655486 115026022197562562) (.w4 203019717518761750 115200229401103534 172476207971502414 115760082577724010)))) (.seq (.seq (.seq (.w4 104641868191437618 90391210774170818 114351766994619438 169382779216928314) (.w4 68476628710134834 86204436858734378 48908027453442046 59885637438473566)) (.seq (.w4 50315518440577558 135603905233095630 166145666724860434 91412389719642774) (.w4 172899537088875702 80580198683577246 285348786062822494 41350298251629062))) (.seq (.seq (.w4 114917182308948653 276479429414816966 253545635464675342 181771114138766546) (.w4 162627474328458022 263815950399247162 135746583993846970 80575611701629758)) (.seq (.w4 285350211923676258 79448044125921154 273102056185727498 182050050885754402) (.seq (.w4 87895885172118222 86345109922712022 48344794026935906 186127155914147502) (.w4 111534582034663102 261704913758782614 109991640798661702 167412308467323498)))))) (.seq (.seq (.seq (.seq (.w4 114638735289291422 111115646684171482 285346363701135602 95315725786488706) (.w4 95387755513978282 11895833266556077 31744423468537666 111120298080408222)) (.seq (.w4 162627452912998898 45392798685531322 71677406935711762 114920833035864266) (.w4 181910043541184210 48626475183835634 109284525953321622 166004937878473782))) (.seq (.seq (.w4 115764635196134006 116182333649523506 45392794346134886 266031948459343890) (.w4 217939170143469910 57352019050695334 189084163585279594 230458567042597846)) (.seq (.w4 231026533765811250 173463913099629350 135746377882078990 114351062718681918) (.w4 170787852063409686 257625171651138290 172899537301736506 104782614232239026)))) (.seq (.seq (.seq (.w4 111396180940491998 36243397363567802 263817376432590038 109707630864080770) (.w4 165860880310273614 90604875738190450 109143337449101881 90566040543630506)) (.seq (.w4 115054058729570750 266627543310210502 166004937826437330 111117214347628306) (.w4 173182760301169894 19492569637786126 60734176903103798 95353052173372594))) (.seq (.seq (.w4 170367933165933302 115764665255795866 116462442818114354 80573472764267426) (.w4 114495064337353822 162349400971740166 59716017588346186 50600618263776122)) (.seq (.w4 15419484603091994 266630678531480942 111536132517856958 170508674949384854) (.seq (.w4 13159494221894378 194995150928813210 105345564227607910 41309989835442150) (.w4 80575602993859766 166143961671863390 263815950393873006 283802099621104826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 173326925082202930 51305167910965778 64108814511310234 65941069085215734) (.w4 87893183627991750 86063012151626166 224690494777918830 352898325482542)) (.seq (.w4 109846604160762722 80577286742020902 170649408233213166 278874694227923702) (.w4 79590341918395610 114635801969364202 162349400971741134 77443898829512010))) (.seq (.seq (.w4 214275310884947286 269168428783832286 30195220183716926 109283692679462914) (.w4 173464239516357134 166286412803150662 172899537300819158 162768194661581010)) (.seq (.w4 116468477257391862 162345810378169790 11477842685002850 82123337599195631) (.w4 274230507298950354 261568896622075462 173322359651241174 110135290281398802)))) (.seq (.seq (.seq (.w4 114638859844132598 493786098766494 109708224405642278 30469676998530730) (.w4 115025695659202962 50457776180495146 115481463693443834 48351537249585974)) (.seq (.w4 95633487798012346 88174903564240214 109712854477641674 352631879571114) (.w4 230320406562668982 233557214177987394 116468133710467826 278879508754664506))) (.seq (.seq (.w4 166143940052458970 263815950393873014 283802099621104826 173326925082202930) (.w4 216075405616550418 48345296564854238 50460941772851578 241472851847219130)) (.seq (.w4 224689167623850821 34698020831823438 115053504711163918 165864393583434446) (.seq (.w4 115760082577986162 114914038365360946 115624022260653778 285350211986988362) (.w4 170649408141467522 267755698060040687 28220445650520458 116179047916308574)))))) (.seq (.seq (.seq (.seq (.w4 109003575104441554 91833828084649174 240451732074333806 25826705669426366) (.w4 492592100220146 15419076550526906 109708383337251682 273805902648777142)) (.seq (.w4 233557411969310166 165864299178562290 135744805925753458 61575110175822654) (.w4 267897299003837634 162344028105673942 204111671323598766 79728841620655150))) (.seq (.seq (.w4 271835539050921994 48631869748741734 174451978834611258 165864415135468578) (.w4 114635801874862706 114351088497921242 162349400971746750 115026035195583818)) (.seq (.w4 271841556218322710 56790903077801194 216102664875871278 57493886276275410) (.w4 64389477584275854 235103441117973170 172480919585626058 114635801873683050)))) (.seq (.seq (.seq (.w4 173322359566568666 109291131605946898 115624022260647638 283805196335914926) (.w4 233597367955690190 224689167623850821 34557283343468110 164594925763493898)) (.seq (.w4 162630154321333482 115620917047268154 173322359512309066 164914106331632146) (.w4 204147554480751565 241719984278932678 79735116567873894 166145666803764458))) (.seq (.seq (.w4 114638735289291422 57496218346392754 204710835122772695 109004421232525782) (.w4 56789313882096234 109705342505910290 241724837736945062 48345953676102026)) (.seq (.w4 71008984304126642 233557416164658398 272684052840387314 114357681169042626) (.seq (.w4 165862465167891902 263815950393873010 283802099621104826 173326925082202930) (.w4 115448101442490898 109713086382153182 91023733762627110 0))))))))
def a19 : List (Nat × Nat) := [(643,10953125175459074877356073546833948),(572,1157514172327272521),(1715,12857067688862058274102884395959304345676942520717347709337664),(1903,48966845826697288321933343),(646,8378578537054615812313172496740996419365585113613875356769291002633256042078650228762)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48063344846637593 257625424957212522 106048998260672722 113510730894085298) (.w4 35539770147805398 114912174516011150 111534818383305766 173182442417888702)) (.seq (.w4 166286412803150658 263815950393873046 283802099621104826 173326925082202930) (.w4 238060980454527506 355346290776738 82122448335865562 115061445969249122))) (.seq (.seq (.w4 278309493732351046 115478624627917238 79589444183067842 11478156324834330) (.w4 162768194661581010 162344191175237366 224690748170338743 186233637845928758)) (.seq (.w4 75368427578917242 72943590640658 28925060934862798 271978707613589222) (.w4 173322359651241174 114639194753798674 278456148610486790 70379509711830)))) (.seq (.seq (.seq (.w4 7142777580355786 5849193655107769 278310266672190958 89441656953965774) (.w4 15413510241454458 47641098058009830 109991645153791010 263815950393873046)) (.seq (.w4 162344182485418310 74381646017626551 243831218407672086 352631856503406) (.w4 115193688143102818 79589469893758146 269022464320277530 167412317057256502))) (.seq (.seq (.w4 11478156324835998 162768194661581010 162344191175237366 114914042806442771) (.w4 9789856372821166 115478620331639106 130537261049381730 32584248473885074)) (.seq (.w4 116187277299616818 243831248410313610 48911832823696102 87048810209937806) (.seq (.w4 95634063331887258 88174903564240214 15414292080035810 263815950393871394) (.w4 7389068339514586 110132051929141010 162344191175237366 170790149925835498)))))) (.seq (.seq (.seq (.seq (.w4 182049548461310391 50457046094252586 115055587572255350 47366671122241482) (.w4 110134946590035182 109286149379530486 115620964293479478 162344225535237450)) (.seq (.w4 285349400297414530 107174056402948926 91834308911406526 115480553288566382) (.w4 216730709461958 29767170677080066 172474902416393266 173182760234979850))) (.seq (.seq (.w4 170508636297433922 114637798952997618 173322359419638278 86063350507868690) (.w4 109149195972053834 166149094016355538 170649408083530358 114637798886546318)) (.seq (.w4 162768194661585414 85360372675019059 70723824234992590 229754355721376966) (.w4 185005087080121422 114635965079159594 135741769458845398 115053504619942718)))) (.seq (.seq (.seq (.w4 109286188282088642 86063350492271110 238341421393709898 114210776222600402) (.w4 19210858296574282 351863048307010 164593572849058790 233132643753334374)) (.seq (.w4 79735155276848014 47641098058009830 166145890112181030 172899537161884278) (.w4 80577179374522130 277608202679033278 109290710731784630 169386228302942726))) (.seq (.seq (.w4 31286022632968942 32581529733890070 255656745054700366 267756591347991150) (.w4 115195083799989478 109003617903906026 114638735289291422 135746261871034602)) (.seq (.w4 205371960644408126 208222666845127214 90431410639932258 109708383409999054) (.seq (.w4 56794128690252054 15270797210748502 63545971937709266 57494032193620362) (.w4 48345953668109366 95914503213222330 235103441117973170 214274992914106990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170649416790772958 109991516301497070 167693826393707114 173322359566568666) (.w4 107039035439518226 15419226904921814 162344028105673942 184971360022372270)) (.seq (.w4 278168000175474786 269028009123056838 47783927195306202 114635758924006730) (.w4 115624318613915350 272015334965321034 26952554229861953 92819897699337098))) (.seq (.seq (.w4 115904496609070142 31173544808881714 25826705668112878 351863048307010) (.w4 8374960774644710 85500397234488222 110128568764928582 233136973312493978)) (.seq (.w4 167693826400260622 135746583993846970 267896268104733502 15419226904921814) (.w4 162344028105673942 197496996485996462 98172011183147106 48913606645189110)))) (.seq (.seq (.seq (.w4 96337737844459918 170508675001551518 257446673883009770 86486049235339938) (.w4 96900382972648602 88178094550747702 116182333617145826 47078130860494058)) (.seq (.w4 15412634240224494 167553922076707874 263815950393873046 162349400971875386) (.w4 267896268114173826 109711913980171323 57498477443615686 68897565486941534))) (.seq (.seq (.w4 11754936896391454 48627788503156946 109708392128388538 215266490542129974) (.w4 109991610832456902 263815950392431210 162768194661580878 111542059573248334)) (.seq (.w4 170367684005399738 70580471698162 28218044893298874 173884484794649806) (.seq (.w4 263815950399377930 135741558925495470 182720208636023614 48627536064615918) (.w4 115482872579819902 109287923266820782 172899537211034678 162768194661580878)))))) (.seq (.seq (.seq (.seq (.w4 47643189830683842 61437121473614542 80573670333028322 280282197966261462) (.w4 114634088276492622 162349401128375354 226520073532905443 115478629013200314)) (.seq (.w4 278590728031896374 170367937502317766 166286412861346510 2746840137403606) (.w4 173322359575219298 116180250592088594 162349401113560398 109712565733531522))) (.seq (.seq (.w4 93099332718103358 174451978834611258 109284113662679010 115764635196134038) (.w4 114912518121394994 182188177030716326 215161096390513158 230742662051207409)) (.seq (.w4 178669477933291930 95632598720645942 109991550661499014 173322359566568666) (.w4 115617996325982738 111542059573255498 116287432617561274 101263970828360702)))) (.seq (.seq (.seq (.w4 110129921509236474 100984471746840986 167410577641114846 79448771206384858) (.w4 267894167975169202 249038492731247830 162346252759796834 223673619564273582)) (.seq (.w4 56506112410845322 279013829486513198 86486547451548230 115900403462118554) (.w4 79452877142558018 249043539179146418 267899369023406414 165864415135468578))) (.seq (.seq (.w4 263815950393610866 283802099621104826 173326925082202930 236060128963006994) (.w4 45247375259927182 106046172078867170 186830598594297870 181625098287647362)) (.seq (.w4 115481695635178706 218220384251349190 173464239506655182 114635801900290890) (.seq (.w4 50316897019955490 115617713008217306 173322359412952298 226416388742910482) (.w4 253544840892449889 79064586382286098 280000374922222329 70748090))))))))
def a20 : List (Nat × Nat) := [(641,737774711912513521894461434080231679295644),(50,10367583633113501392925),(1903,729645818306961439),(1608,114447519969122503404791113342917033883317128223880418930097003557332900716608),(561,95792482023463796952670452446611978022773484301713419),(539,944964778513533520685833996686859437121403444004465758421543281423881064438825006)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111256281020434541 39196762962298991 204992469007794742 15169766668964666) (.w4 15132791204681685 269308092529836082 135744805877908358 82264457266926398)) (.seq (.w4 59885276709324490 103936471294478234 50321793253705078 172899537161751078) (.w4 166007918538986098 279965221769120946 18231596340186110 1204525964007510))) (.seq (.seq (.w4 211117001999450 19919377779852270 15278562431147586 7955175134134322) (.w4 260297508835363030 103938026249062918 109991632258403506 135744805925753494)) (.seq (.w4 169380962482328382 52145840197276398 234962703634467062 172475658294333198) (.w4 68470615638476586 50321793253573998 172899537161751078 162344221288242622)))) (.seq (.seq (.seq (.w4 285350323818667338 271413206399486199 280000602591926630 115481695729161258) (.w4 90565692697151666 173464239506656490 114635801900289078 110551807615109362)) (.seq (.w4 162767043702752598 99714479902885578 48908366760838494 91410534386042542) (.w4 267899085559499958 114915425719358066 109290710731792082 181665574161945094))) (.seq (.seq (.w4 229056951710057561 15276019957173314 108158329718770630 277189035454565586) (.w4 114917701971679862 173180814538514130 80577501462072506 85221757005793570)) (.seq (.w4 234962703634466398 172475658294333198 59885276697662518 114492736405183902) (.seq (.w4 166148780634737882 166007918582500566 80756842254373582 280000744244846265) (.w4 90285527690975230 167693826341407922 48345296650308794 60166768836806310)))))) (.seq (.seq (.seq (.seq (.w4 115480175264210334 100839864361359990 116186967920022254 48064830908335438) (.w4 162767043530791446 114492736518948554 115621123159039422 170367937377017162)) (.seq (.w4 276800409731932078 197531067218729809 178391215571273142 116187242764771014) (.w4 80714403462712554 97604525599691830 48345927906167274 266775079681197398))) (.seq (.seq (.w4 109287923237193418 166143961671995150 82263520968381038 114492736604015830) (.w4 162349400971877822 170367898808295298 114879701259457262 276479429488876206)) (.seq (.w4 12036579490206842 173884502065749878 114638735289291586 172904665397267674) (.w4 162768194800914194 273104606479484234 88315198638460098 88597012812993590)))) (.seq (.seq (.seq (.w4 48344794026936750 59181941417641646 116328182148826814 166143961681955874) (.w4 115618357199049326 267897303125400906 169380941093473498 285350211968371810)) (.seq (.w4 7816592708312962 268321018762822074 98735802831539410 266771051044996510) (.w4 173460782002937258 135744805924180594 82264457190380050 114492736604015830))) (.seq (.seq (.w4 283380209278590398 111534826902721582 283805853465905642 270709669332945791) (.w4 184436622560395270 79590556763095630 103513898090695706 173884656693215574)) (.seq (.w4 109991649448366906 263815950393873046 162768194661584058 170506840942905586) (.seq (.w4 162343418078499570 103556255238397870 116182174673601689 782227429459134) (.w4 193449946254085326 115059676546793914 115478427164677690 84800588141235142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73962994252321846 88597227537762754 57493632748816758 48344794026935670) (.w4 59744899961523202 79729593445189286 111543107534653118 169382766452476394)) (.seq (.w4 173604985595431970 166143961646699338 135744805924442734 82263520964055870) (.w4 114492736604015830 162349400971877822 89336494591385474 4858933267467361))) (.seq (.seq (.w4 353697056230346 60025619141172638 86486547451548230 162625502999157914) (.w4 167412308467323706 263815950314310842 115764759749134886 172904665397272494)) (.seq (.w4 214275980893265783 109287923237193418 96166060592008974 60308142115325302) (.w4 106193330782538950 114635750334075410 162344225535101478 240316606890742578)))) (.seq (.seq (.seq (.w4 48344819858344454 95634050459179338 4580709494751234 114920347750044190) (.w4 12041540220296906 109287923296834606 194713671818089294 135744805925753494)) (.seq (.w4 82264457266926398 60308880809857742 114492736577145954 115902598135744754) (.w4 283380132020161002 263817376274521534 90390493627752366 178386503878904878))) (.seq (.seq (.w4 90707912075712610 48344794034931086 60730032314844834 115904492164680674) (.w4 82263851788863978 166145666724860710 115620964293349998 80577488558562634)) (.seq (.w4 283805853564210358 31603856760345094 48345155007061547 79595448557571122) (.seq (.w4 37647288979489750 271700750199620450 166004937826438322 263815950393873046) (.w4 114494914068156178 116324741932323534 162344191112846606 81981711086422507)))))) (.seq (.seq (.seq (.seq (.w4 79731294233758918 261704909470375634 166004937825781058 172899537101982906) (.w4 162344221240133322 47084765523320138 109003613709864170 114354524476473566)) (.seq (.w4 263815950393873190 170508434433576722 162488476298842870 162344191230022454) (.w4 79735115603481102 277608202839985386 115478620505051990 81278401405584782))) (.seq (.seq (.w4 95636803476720670 226806311717373734 71004753717040010 60309550865390102) (.w4 172477036874106570 166004937905343522 263815950393873046 135746583993846970)) (.seq (.w4 114492405797425982 285353905665547710 170508636286820226 225676072695993074) (.w4 89306227842947510 115760082579295410 267897303115305778 116461716926696546)))) (.seq (.seq (.seq (.w4 162349353885179766 81981689611586027 70018367435086095 114214152152745634) (.w4 193165726799694086 115059770844584202 166004937826441486 115760082668817622)) (.seq (.w4 162768194661585714 110554251451763894 48069945275286850 277184306635802546) (.w4 81981131175297370 265079692932095006 60730659534081218 47366151431588330))) (.seq (.seq (.w4 115620912752561206 172899537161887050 80577179374522130 283378487138389174) (.w4 162342533315236558 266031763858464686 216108376105780538 48345953682655138)) (.seq (.w4 69742346908928690 278030419480611098 79589444216233646 115764635196134182) (.seq (.w4 267897303115305778 89301473425822414 111534826989096170 114639332290528946) (.w4 285350212149514910 241299769120431839 59886719974316082 95669063039354535))))))))
def a21 : List (Nat × Nat) := [(539,1718880918840174709995761071104216981247180937557460278960673281679424),(107,174245343363429131188075407245938914328587),(1989,129968934380401465635455121),(1669,23386713748826408006774102154009074042521147482142),(2013,1148506973072531529),(1930,4421882244633722277083353564069917),(428,8449338448620852879433),(1603,2854777171283169223812207256173680716119801886),(634,8449338431578355540041),(1890,4421879768149180796505590956556317),(1975,69217976771843200769400861),(425,740496970604454967391313668361172850442270),(679,49511222792124555158423092794405424126763306287180)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 12041540210068125 167693826341407922 170512115167595706 48345167747420914) (.w4 114492672041748134 172899537130167742 283805196335910102 111578352094614126)) (.seq (.w4 219626629559158353 172477118505618626 116322800603042410 109707630722781702) (.w4 634703931573838 116320971038856614 167412312762027062 114638735289291422))) (.seq (.seq (.w4 277150806957953542 81281768802551606 79735116681120790 111536312907009110) (.w4 57492790926314002 89301473322796382 169382770747442866 166004937905345318)) (.seq (.w4 263815950393873014 114492405806861530 285353905665547710 187361990245818242) (.w4 50320345880008194 234824049219275754 211740987941258182 172477281893417858)))) (.seq (.seq (.seq (.w4 109991645153397794 115764635196134046 34558120790135602 110132107635261450) (.w4 162627452903034042 248051264295963827 115196982230057930 24843493167269454)) (.seq (.w4 230880324248863434 81701636118088910 186128659172755738 34554543151843006) (.w4 35403632317104862 60027311252374426 52285735759841954 48626303533519430))) (.seq (.seq (.w4 257622611772640314 283378487047820126 135743766636989622 167692245797768410) (.w4 166145671072256662 172900971839951466 162627126485519394 173464243811455798)) (.seq (.w4 283805196287152966 63692327158325167 104644883278009290 236092902811173634) (.seq (.w4 211117011698862 189084730500121558 165441957809561414 48485548895309514) (.w4 135605833620853586 31741515725738514 285348919110733566 44791650479837702)))))) (.seq (.seq (.seq (.seq (.w4 189088020445070590 184687831941059158 134341107483869262 173464260984505674) (.w4 172903162253217482 48485548738808866 135605833620853586 119978934319383430)) (.seq (.w4 164458891495674374 166181078779371438 71708037486285657 175713496619485178) (.w4 130681318592944746 27092801999015602 91132594020483854 90009674843492890))) (.seq (.seq (.w4 256918481917381506 119980171304044946 169384484439528174 109287936293672350) (.w4 48627574861270782 285348799003034978 162767043644559878 63687070262039178)) (.seq (.w4 132370941575464723 280428089432542782 63689153087341882 133213326436139334) (.w4 109287936293674314 173323184192428534 162344813996739922 41976900712734638)))) (.seq (.seq (.seq (.w4 236092902751405310 165160396933499806 32870601526973022 70388102398942) (.w4 172903209293776138 165441957857661750 175714182700172166 55383231850945490)) (.seq (.w4 27092802002816642 90003996924515742 111255769876333926 225962615729522978) (.w4 113649436832894562 234967977982498698 33145132479220334 164455150366433058))) (.seq (.seq (.w4 103656083144642250 135605880802575718 122092556464099858 162344234176157994) (.w4 285352415364060574 55418721346327346 131523222292075521 50319306435402546)) (.seq (.w4 44687620848680962 236090411639832914 165582703937917546 164458891477061322) (.seq (.w4 48485548705518398 135605833620853586 122092556464099858 172904712709149190) (.w4 180250974979432322 91269796706196273 34692999917509427 223849871050473598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129556333527499094 27095881494370990 178245465836421902 250303566626358822) (.w4 173464243812110078 263816487261768758 48485548734219946 119983676078887762)) (.seq (.w4 116043228353204874 234544288007918086 109291320670494638 9501204269535883) (.w4 128285568681710518 213012676275408562 104363339654175350 233843387942639006))) (.seq (.seq (.w4 174730919861490242 48627892616763914 49048515868689762 256917773244369378) (.w4 174023366832490898 162767043644558562 162349400975805474 166988420969078658)) (.seq (.w4 78464356150968591 283242770340582650 116046110189228570 283802421854278150) (.w4 178245027685403682 2747848397004718 128288759846870838 239470087159220406)))) (.seq (.seq (.seq (.w4 178252604007974210 263816487119290638 164458891392391690 48064483180090174) (.w4 172477333342061906 119982044016611086 169386228188389294 113610628614394606)) (.seq (.w4 281127086564120854 128287600170572006 213012779451092658 82264246860061302) (.w4 174730919853231194 48627965526084414 49048515868689762 256917773244369378))) (.seq (.seq (.w4 174023366832490898 111117450560999182 169384484394175010 172479734217903330) (.w4 238377456104970762 3169838347001697 492583360077306 177543582137254618)) (.seq (.w4 78465064744066870 133213042968692950 233843997855128906 173323184305017410) (.seq (.w4 24807412244483158 214981987498919194 7816348824444206 173745723082477234) (.w4 233840390085481018 119983998226731586 12038824569573894 244956667342425134)))))) (.seq (.seq (.seq (.seq (.w4 34559452300118782 352627587220578 42150879910101006 188941355908924598) (.w4 47360593835396010 83954011572212682 166988420819127694 169382770747578666)) (.seq (.w4 234547075384415646 48626634124628786 48064483180086626 172477333342061906) (.w4 119982044016611086 167028875258437550 128283047651380913 263816487370953322))) (.seq (.seq (.w4 172903162247448738 119979058988516230 174449221484877086 48064483042595466) (.w4 48485548701713746 116043026404938578 172482452932206510 279293564977840399)) (.seq (.w4 92958457650414858 165441957860543550 172903162163043482 7389068208049186) (.w4 162767924170001746 9501234435527486 283805853465906942 128289898013163791)))) (.seq (.seq (.seq (.w4 133208322664235778 257623633966472522 190210836694374922 166990353701342182) (.w4 47922581596605474 174023384012883510 285348798992551694 9540228582806022)) (.seq (.w4 63967548608417409 132366934275853978 165862460801093182 47084410320920434) (.w4 190207005588521890 55945524690485574 234546886326945126 166990353701344050))) (.seq (.seq (.w4 47922581596605474 135605833620853586 119982829873598994 9543625788825518) (.w4 99152079611037841 128286260174325530 109002024422540042 48485548722034078)) (.seq (.w4 225959673691737178 113649475371598166 134341107626217138 47644860501003010) (.seq (.w4 71292095605181294 111255495038405242 263816487270159182 174590143710173686) (.w4 103656082962584422 116043369921185126 257624939690398502 66425482))))))))
def a22 : List (Nat × Nat) := [(2027,89068093055049),(1178,316950433232108344235371495456),(235,36888673343459355961861723860486045725),(1740,125131902936369642654130321),(1996,628950010492385398909466574879),(565,5131917620024904167349859352035357),(1186,1031413385579470921),(67,9297888682057665159199),(506,190832564222252193202636462136071360804607670387720221)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109287936141629961 122093432733631366 283802099779043598 205970922795730923) (.w4 71904218914642 11893681523985686 165866334934335830 132369472583303938)) (.seq (.w4 133213085911421526 233840613488139594 60026246194467394 174449221430216038) (.w4 48064483042595466 172477333342061906 119979677489630990 178245465677434254))) (.seq (.seq (.w4 285350212010969066 12742417684471682 134337804739084874 251709412401808482) (.w4 70383823427674 44685533490646294 130678032861692242 165866334953870542)) (.seq (.w4 173884493387991210 173745723083264826 133213081616192066 52289253509766474) (.w4 54537256399209874 86205046815265630 116043369920660822 31741270880097062)))) (.seq (.seq (.seq (.w4 47076979878858066 162344813905384394 109044978629549998 105345925158604521) (.w4 213571726519504482 212388456237154 11893685818952982 165866334934335830)) (.seq (.w4 263816487262687830 174023384012884350 162767043644558562 285350212010967942) (.w4 20199700638179202 36950151429687010 37367007938153534 34691797322499322))) (.seq (.seq (.w4 164175243161830354 128286341811081814 74950002224239110 107312697901518102) (.w4 129550226180218358 128286208695404314 109008389564465930 178245465931319558)) (.seq (.w4 31736593648125930 85506075216121598 174023384012883862 162767043644558562) (.seq (.w4 166992892022426962 109287936340990474 280001185535467394 281123216744451230) (.w4 122093686170521266 277470819701299858 194713710408439710 174590143710173686)))))) (.seq (.seq (.seq (.seq (.w4 68333327182271334 48485548746148670 89017958226659898 86209552125855086) (.w4 116043369920660822 162767043644559878 104395423020682274 237221615822638237)) (.seq (.w4 239328198613995186 280985795012139254 173323235796648262 256917764654172990) (.w4 104362287295042214 172903162247446798 86205046815265630 116043369920660822))) (.seq (.seq (.w4 119983676078887718 283802099758993098 37937322906984366 105064488699761914) (.w4 164175530946399150 68331385799645706 116043369921185126 162767043644559878)) (.seq (.w4 75511195755842646 92257020829566662 130678857489259094 242426871443556566) (.w4 42720036267035562 26247560906342686 1760036961059558 174590796653596222)))) (.seq (.seq (.seq (.w4 97603112520455014 256917781834566346 9502965348242082 174449393402191002) (.w4 48064483042595466 172477333342061906 122097822188506894 164458891238645554)) (.seq (.w4 285348919261467154 129514493188313606 171773572971960598 128290147218956086) (.w4 111395167499128554 68333069447135994 256917764654172990 178247420035142290))) (.seq (.seq (.w4 234546886290639766 109287755849077554 174023366832490898 162767043644558562) (.w4 122097822188506450 283802099779051314 129550402217217363 42432367808288458)) (.seq (.w4 100562701526176506 98872185219648426 81278294180829842 280986121497284274) (.seq (.w4 257625098486746198 173745723077366622 172903162253217482 48485548743919510) (.w4 47922581596609670 162349400972137298 283802112524489510 108158762423913506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 233842163858607046 170790145633489474 79452954449349626 109284122189040018) (.w4 48626835947457342 172477333342061922 263816487260196622 170828834688671618)) (.seq (.w4 43840202473280489 134334793799631554 104646493973188250 39900381661435130) (.w4 774840053203938 170785081710542850 165441927802852162 234547075384414818))) (.seq (.seq (.w4 48485548738810674 48064483180088022 172477333342061906 8236538342215438) (.w4 233840291411463858 173323184305017410 4999643691193066 214272841154104478)) (.seq (.w4 134334725154216238 26951695287386822 165442120951729726 234547075384414818) (.w4 47922581618103090 174023384012884642 8237281430408418 233840291411463858)))) (.seq (.seq (.seq (.w4 173323184305017410 74522602638578415 15555506230855958 273945549098385574) (.w4 42714049149342970 493493890777250 4996182984294422 117867786088415382)) (.seq (.w4 107314209626724566 198652697938693062 133211367844419626 57634610736209226) (.w4 48064482985968998 162344234180478290 107034998255853442 164458891239033662))) (.seq (.seq (.w4 168256956732612526 1625306898207398 172617894776999070 492604836218126) (.w4 24985003753538282 128283043136348006 167269384911782050 8238346584136858)) (.seq (.w4 133213085911420594 109287936293674314 55948441026632182 86203191279159970) (.seq (.w4 116043369920660822 172482452932206510 170541922283753230 252556770944289273) (.w4 775123525113514 91129209577210006 194718177288327926 109287936293671450)))))) (.seq (.seq (.seq (.seq (.w4 48485548746148350 135605833620853586 133210517461209618 283802099758997422) (.w4 42433561777048063 104642422314440678 205237012771572642 134337297742496866)) (.seq (.w4 33852938755703770 215261130310357886 99157212090142306 113645880560519802) (.w4 173745727378364458 165301190334024758 66642535939381770 48627965556491878))) (.seq (.seq (.w4 47922581596603746 135605833620853586 78323734530560530 285349322902801214) (.w4 92719481406823754 36666103619064617 112382984231395114 99297026189105030)) (.seq (.w4 226660506059212322 172903162160420254 103655133783591970 116043369921185126) (.w4 111257951800857382 162344607756389398 200770099786582559 38351423027610186)))) (.seq (.seq (.seq (.w4 70383894728346 42434635583261974 188945526464251046 173462147919580922) (.w4 48485548729242170 47922581596609670 135605833620853586 128285615909310994)) (.seq (.w4 133211123014635138 283802099758997422 75085711427803507 61579645605710186) (.w4 263816487262557598 172903162170250082 48627965549808674 49048515873408354))) (.seq (.seq (.w4 135605833620853586 130678153203880466 229234845226045958 113645605609742189) (.w4 36667383519320434 164458891384266538 81419027266474814 172903162095406654)) (.seq (.w4 169382891004300034 101265826310851102 86205046905441994 116043369920660822) (.seq (.w4 172482452932206510 202697999905263374 19779081574909654 202735820172886062) (.w4 176173526427831906 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1995,344404805534455363220825734880007210033225),(719,89070911627337),(1211,631405641063477629815362232351),(658,631405943700914027130864082975),(647,2843663551007321309558029810261991351015858249),(193,631398386254167827632112607263),(1440,1109271353112901101641811599505),(1251,3738415307304518996526298622947317601336199126272973180538623544983655118418389613848975489720328)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 104782201951425421 94367511772073706 81419465368996382 173884562193451186) (.w4 133211389406942018 109287936293674314 85503313581251062 48485548746147734)) (.seq (.w4 162349400972137298 162767043644563330 218076652154358590 107312693514931358) (.w4 109286699388444494 164458891477061322 48626561077941054 47922581596603746))) (.seq (.seq (.w4 283802099621368658 101265590127629094 283278087899382690 113506684901068309) (.w4 131522066943253366 34692682309107726 282250066071850594 217653993938558826)) (.seq (.w4 234542381022778178 164458891333145394 68329809447686974 48064482985968998) (.w4 172477333342061906 178245027733507854 285349323090757810 101269283824409930)))) (.seq (.seq (.seq (.w4 84655907889127255 129550981967977114 85501380795768642 174023384012884930) (.w4 162767043644558562 128290864330511306 61576772335378262 263821130092317502)) (.seq (.w4 84345533317059078 41875168849628082 29345177262161922 71002417330720022) (.w4 281549445264642838 165441962103211734 85501359378995722 116043369921185126))) (.seq (.seq (.w4 107176564638552870 283236585630401442 285349322952741614 101269283824409930) (.w4 11760219867881331 128290864363405390 233838878261714774 135042909480751682)) (.seq (.w4 170547312581874182 24982267878638297 110268644626859238 61579306426240574) (.seq (.w4 234544077527257686 164458891333145394 132367728980726290 78070848131590) (.w4 4574838116909626 106053340578385506 126881612658316154 257625077195414254)))))) (.seq (.seq (.seq (.seq (.w4 79453053193360222 2744739916746302 132363859207589022 133213085911421498) (.w4 109287936293674314 66644490141637110 95773568138937958 97604078887044454)) (.seq (.w4 116043369920660822 107035827150197542 31880440678910782 47643739398411210) (.w4 135042823474056954 55987044190723970 63968025450055505 220889637844751366))) (.seq (.seq (.w4 226628045771443194 109852887666854658 5277679468217286 11757084397737834) (.w4 81422824019787854 134899749531355314 47641089525747434 170506866638783802)) (.seq (.w4 194713671818220354 172903162253217482 173323235796651042 103656082978572134) (.w4 48063748546561382 172477333342061906 135040710457495310 62179446548271622)))) (.seq (.seq (.seq (.w4 188944091861425593 774638193809062 126874985343680514 20338703912337530) (.w4 258894613600076218 170369475108343394 173464261069969706 233840613488137630)) (.seq (.w4 97603280139391554 113649561320234118 47922581596608554 66640959627135186) (.w4 116043369921185126 162345660073841446 1063483295437547 4292632981341010))) (.seq (.seq (.w4 225954658276019166 129556861904552378 170367898829656926 172903162169070414) (.w4 68333340001901046 217653994050881214 79447774657710482 48626835947457570)) (.seq (.w4 172477333342061922 170402868422577934 170366829266016441 48485548729239762) (.seq (.w4 135605833620853586 162344758060978706 280702039524414187 46655260409041466) (.w4 106898190525202562 167978324925681250 113652224303370926 284650274045763286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 280705020168571502 170366644541915570 165582703965441714 57637290886896118) (.w4 48627965516908438 172477333342061922 135040886551154446 133210543240316606)) (.seq (.w4 172903162092655110 72979265187318818 197387757042209486 176275248381498206) (.w4 54964670226306218 194713650283088050 60026911806657378 48485548746147630))) (.seq (.seq (.w4 174023366832490898 60733193481294630 64706849929235546 266490387744366425) (.w4 285209762282146974 244818880585338430 134338049448812442 170366129165108550)) (.seq (.w4 82263851585179314 85501359378995722 48485548746147734 135605833620853586) (.w4 122091624552403474 285349322921281254 103697005498539338 39056068210394409)))) (.seq (.seq (.seq (.w4 129549732264477750 165299536693237942 60731458267845214 178245465726455182) (.w4 217653994053372802 79447774657710482 66640959619664930 116043369921185126)) (.seq (.w4 133212999984288550 285350212149517642 226664470420163523 60029815369307550) (.w4 47078586196625086 217654646859174858 79447774657710482 66640959619664930))) (.seq (.seq (.w4 116043369921185126 133212999984288550 283802099758997422 1344958272148787) (.w4 24840959116641110 15552366699547614 195841538779060242 209913200317633230)) (.seq (.w4 113648753934927826 165582703858096170 233838672105511434 57634035309941314) (.seq (.w4 86203191279159190 116043369920660822 60733193481294630 133211123015159182) (.w4 132366771207609674 105948852556865410 129550921820868249 28362475917347906)))))) (.seq (.seq (.seq (.seq (.w4 16543344484486174 17523022062230046 70383823422170 282531871567580318) (.w4 282813101839160106 165582703945913154 26954564223179274 164458891350835634)) (.seq (.w4 162344732396032530 19633285688500071 28644092645409450 129554512533851898) (.w4 91276943577648050 226665557068682474 47922581697666202 93662630393218510))) (.seq (.seq (.w4 49190563281438054 48204065132840306 135605833620853586 233839251779290814) (.w4 106332461856264770 88174203379320214 134337267838294538 108024746509963782)) (.seq (.w4 48626397889238738 52322406190744930 172620295564106769 26247565242991806) (.w4 52287930468074194 71004753717168746 172903162161730142 15270840061987874)))) (.seq (.seq (.seq (.w4 173323235796651582 122098402010140338 174023384012883862 162767043644558562) (.w4 92260820669272582 202175168134187954 774479254193342 24981696628981774)) (.seq (.w4 207238367621877378 221034760432194522 165582703965441022 172903162170250082) (.w4 48626634077046374 49190717946004834 48767032299160946 47922581596609670))) (.seq (.seq (.w4 135605833620853586 15271870864624674 162344161005473458 173323184192428534) (.w4 129549732319888747 48206058152330602 128283043385511658 263816487231884226)) (.seq (.w4 48485548696340374 135605833620853586 62139327087317522 135040783486354746) (.seq (.w4 50216760038068742 12177806630391061 5138333708256058 39758342608454954) (.w4 222858970323289174 207589098 0 0))))))))
def a24 : List (Nat × Nat) := [(441,1134996173049372703),(1994,316950735832579205705020964909),(736,1148556454317006921),(2009,585319570190860758224012509721691721441353),(356,1135009371551178825),(1583,6283790331626510080296020575041374327063227468171230750722253479777270070206168965134)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129552098786875581 244960343937715358 54964605775582046 178245465715312818) (.w4 62139327049567106 165441962182119166 234544352496783050 95773619716690738)) (.seq (.w4 86203191279158954 116043369920660822 172482452932206510 47959389537636110) (.w4 226663989411909217 173462246751935790 60029549044241226 210056140991563110))) (.seq (.seq (.w4 162767043644560210 134337323674571618 42010146751318958 188941373050127458) (.w4 79734334934682538 116041394352101898 15270774509376006 195558002303504050)) (.seq (.w4 37930155539236254 109846750094628950 216390118228168078 25685573061641174) (.w4 211121265249258 42433639324385282 134339698667750570 111396932619146186)))) (.seq (.seq (.seq (.w4 111114680355329874 60027629112198482 174590186551838054 116045216929747794) (.w4 164456804031467210 172482453046759962 162486384652784434 135605868034069310)) (.seq (.w4 283840380659241490 34417344617055069 107461278084434986 204253486613995394) (.w4 60172622865172822 68470263451682354 50598015658559378 170086312159680110))) (.seq (.seq (.w4 201854438197102882 11895743111431574 34558791026150378 28077139664768450) (.w4 164600294472614898 55524703947915706 162627431392674562 124484818961634106)) (.seq (.w4 125752628865080650 7955011885141466 107461059101400550 229899641590055814) (.seq (.w4 283803280780890942 268460505374755874 75507958277803494 117025367091382354) (.w4 107312697900207166 41877140420630218 70383808742494 35396549948801034)))))) (.seq (.seq (.seq (.seq (.w4 246224000669389382 162625459938724014 124769085725676346 120684906776040242) (.w4 125752281074834906 124485587774676238 55561078018744194 182749950246591745)) (.seq (.w4 251710649506534354 52002864981022790 269725520538178902 88316018847717458) (.w4 88037017901536826 97604409610406790 52144903817988674 50033880146053494))) (.seq (.seq (.w4 48063336230094198 68330140162000222 202030208638322574 123074987267919282) (.w4 190774787370714666 120690614769749034 172479927369801178 165721749216889890)) (.seq (.w4 229899877854548690 263816220972225342 110554573586633570 107456901566369270) (.w4 231553535819587458 273848324079160362 16396679771391213 352378468369666)))) (.seq (.seq (.seq (.w4 30470987046518798 230323967135908710 242569357008508946 168256772053865578) (.w4 57492967028101982 61581196056397150 166708612382659366 36665386433843922)) (.seq (.w4 173325232752885994 123078723900477970 261705197226498906 263816220981661146) (.w4 273808548237087450 162349353736276974 162348292866999315 122763886930758638))) (.seq (.seq (.w4 500537655363330 230323254126118318 271840564247858006 104644496805925822) (.w4 87188804709976518 48063353525307550 68612847803368798 50455508477872014)) (.seq (.w4 183875407649251094 82123213050285482 165723475887197618 170086346516402810) (.seq (.w4 124769111579626962 261705197252973362 162349353719500270 96055372737778394) (.w4 106052631761716842 4861707738221630 245938771742884958 109569157826544622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 246364738157616678 173884502005582034 173745723083133454 169523392267752038) (.w4 162768194749272802 110554573586633570 82266243878292450 261705197197004134)) (.seq (.w4 283800944267169262 51974837140397386 218502275790608114 177825061449569234) (.w4 196964810273527382 58905225395510530 88038147477935490 53694313243544454))) (.seq (.seq (.w4 49611556013148738 87189586400840054 48907778348090930 68611000939251046) (.w4 68189389788481434 202030208662966930 173462289600682186 169943873857589006)) (.seq (.w4 170086342221173350 124484818915234658 125752628865080650 283802421787037146) (.w4 39056076832937583 123364695873753670 50461908030264942 162625541735125722)))) (.seq (.seq (.seq (.w4 107458374657971002 173780568255827438 94227143710676869 28365280545642375) (.w4 107312698012273918 211884126520024618 215826803178013442 165723578872040906)) (.seq (.w4 173325232838742754 99714213501407762 68470280682669742 48345962374959762) (.w4 268882654685497234 204426289341732434 124771834459132746 169521639927124486))) (.seq (.seq (.w4 217375344062340994 103796283701532210 99715111264916114 48344794053675414) (.w4 81987719551059854 172899812090909314 109288795319111014 204423351567715822)) (.seq (.w4 263821082839552842 88179914595078662 12038691565701742 229899980937566698) (.seq (.w4 198831853965090690 87471031406238889 269304527824160110 104781927047825958) (.w4 124768974053248090 124487610777801522 268882654466874698 199957741089918446)))))) (.seq (.seq (.seq (.seq (.w4 28640098231976649 199921439979672998 27092441287429238 162627126449995998) (.w4 229897966597247798 201044470782300990 162349353736277026 87896667014332859)) (.seq (.w4 85640237031033262 4404681364277626 233413491658398118 173463908804660342) (.w4 162768194799475078 217372394647624103 124771834459130970 162349353731822386))) (.seq (.seq (.w4 202876244197938739 125157003946955614 122797240406841450 54543458492160058) (.w4 11893784606345590 202878194280635194 125754896523265210 231022122643035698)) (.seq (.w4 15554814696163502 170083404405214642 204426478319635438 31744354656260938) (.seq (.w4 109288795319111014 103834036543229422 185844903534592273 229894929905294838) (.w4 15591644126453634 185844903534592273 283804161105009706 219304435120673598))))) (.seq (.seq (.seq (.w4 49928215325906126 87048810351236893 61153129533867350 109564609383040406) (.w4 111255851520695782 124771834459132710 268882654466872114 162768194749268018)) (.seq (.w4 201048456474985230 45358375546986370 264803535194095634 123075773407366646) (.w4 109288795098254214 173746667931503598 162348743998377426 86486178101101447))) (.seq (.seq (.w4 245940279334340438 169523392267749078 122765780821019642 80996668687583294) (.w4 5848098452606386 61435485103136362 198656069593798326 73678714465227614)) (.seq (.w4 48907907195406222 66641238742992230 205691075550709598 230606524625518718) (.seq (.w4 245942186139910478 109285951874336722 166566955831071566 166849379989000806) (.w4 135641043868783314 0 0 0))))))))
def a25 : List (Nat × Nat) := [(2016,10872430665),(1910,38690238427150249711886365),(1945,2596457948735790419400861967204383),(1306,61660529976103004994379807),(1234,76169853483827143553851465),(1505,1262775918316545831184373244063),(1834,139640341090448584756945041),(1412,3164296086345269295922152355348497),(1544,42374030966163100068112758416417742993),(110,25922542375749456565545443581130579980),(56,25922542375749456565545443581332004876),(354,735049959741564027500501789178475924537482),(225,76169853609935629768728649),(1747,505139989440651824722577957009),(963,812256438237860842934839129238182266155477933182245069109546581196804)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 263816220972224269 172900958805496674 135639025119731586 68053797652073053) (.seq (.w4 166568003870070098 271805136024965762 109607979958340650 8233965581572561) (.w4 162768194749271022 95918304380485867 85640237031033442 8236933583014266))) (.seq (.w4 104781927150063026 172899812090909406 162344448957156846 265645781383087830) (.seq (.w4 72130598009248902 68190527936204262 123359980037281106 32727910890013002) (.w4 45107419489701366 230323967090556938 135604326150507562 109991645153397794)))) (.seq (.seq (.w4 107458164198281854 204425030960483802 263821082839552842 215789111641051654) (.seq (.w4 223003874006864530 77619359883266934 85359887335228758 93944783970703546) (.w4 169523491000617890 70441537487442658 58341802924608603 94930753951831710))) (.seq (.w4 56793681908795762 85218801999874502 125188025317657006 49192886969373350) (.seq (.w4 105343485399991654 68048660890327238 94231881204041618 166708633832064414) (.w4 107036136377750370 70441537531348670 283800983067495890 98026268858880518))))) (.seq (.seq (.seq (.w4 123644083471320842 40610867960679910 28641494292043214 263816220982054346) (.seq (.w4 173182760200641010 123361367183266318 174409807808238086 48063602552805394) (.w4 28641756272724122 123357570549481918 26108103361235962 194991809456701994))) (.seq (.w4 112241542252141926 109285084282559310 173325232838742738 125472747352298002) (.seq (.w4 120684249704896178 283800944196652086 258150163749739850 48908946607511094) (.w4 86488510362098362 169523491162621286 82263928931947234 167273137679206950)))) (.seq (.seq (.w4 285248408348335178 68473892699052729 166708741378087114 82263928931947234) (.seq (.w4 36527744541100582 227361556319640502 104782824836760114 173181269744091902) (.w4 125472747352296430 229899641587826734 174412131272823614 48063602552805394))) (.seq (.w4 78322089662154906 112205353870889682 172899812198648738 78322836940592818) (.seq (.w4 124483277067849062 109291320660663626 106054427113326107 162624858761927698) (.w4 162344500394134510 24947849105969970 206814239601394314 112244849261348434)))))) (.seq (.seq (.seq (.seq (.w4 52146153745090494 168253421869533794 223142635759404374 189368649344681870) (.seq (.w4 26108189263994262 637083248689654 233700550309512206 26952906321894758) (.w4 123077323831706034 109990030140704978 173746667844209634 162627126436107046))) (.seq (.w4 166708741291184950 173325232838742738 124771834459132434 162349353736278834) (.seq (.w4 240734826312536787 48063344959361682 82127812794189722 166708638208953378) (.w4 31880440679174882 88173473238289006 47645878409301466 283800944283947730)))) (.seq (.seq (.w4 278416443677285706 231309159545504718 15835473668277034 162344521896887042) (.seq (.w4 7389068278570742 162768194799475078 77622529706983875 249881491531564594) (.w4 166708612436007742 103374048658166406 108865551999899146 117031822354847351))) (.seq (.w4 353727133450562 85217479265814894 199777859050084754 123363519050227418) (.seq (.w4 108862833173009030 124769046991536578 125749918759326514 70440562589893946) (.w4 125472644201256626 107176551873056210 7389068278570742 283804161199380050))))) (.seq (.seq (.seq (.w4 267580421578494782 230601645392330794 162768194749268294 283803280780496366) (.seq (.w4 168961115610254370 257199226890947002 109287936231020042 88173902664764014) (.w4 87896666967806611 48913622752790966 167273138568759470 170086440897284554))) (.seq (.w4 82267300449290862 172900958805494310 24981580667849255 25685495931279818) (.seq (.w4 184723543516708866 124201071869498898 173464239516357454 162768194749271022) (.w4 112238514259690378 125755983261796902 111397551040955706 162348743850005202)))) (.seq (.seq (.w4 82299581622195794 4440182331211905 78187176056658410 112238514184456482) (.seq (.w4 173888204279319078 173325232838742850 124771834459132434 125750399795663666) (.w4 162344521939092794 109321179386418770 127579463093911829 1759568651164742))) (.seq (.w4 162768194799475078 87615192037626387 167268027520977322 172475327487215586) (.seq (.w4 204426478354632154 164593658890327731 35115100744522130 276343648285688666) (.w4 120688634809221462 840765477394 0 0)))))))
def a26 : List (Nat × Nat) := [(1364,42540407629087096527646816774690840688),(778,38690238427150250920189983),(58,3306342284862750225917537484644383),(437,23295492516558762639249225540048434345019726962719),(790,2843688057485703093465511169010210512200507456),(2026,23295492566922879741669467496494751027799138639936),(744,23295492566922381058029873844581434403403747368977),(556,61662596367273115090411677),(1204,9298077817849992978505),(621,11155914608570545280072432389218446),(776,76169853686512216596815945),(1156,3164338177818463308198529412096029),(1452,348491517007496086769873928286723625582665),(195,17500133684037034928627372127330709271536530359830611437018842379709948742311209059687680751907725320)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 34 then (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c23aa87540ea61d3c39f87360e2b1c2237d46c90ae2151e29f453a8a6a14ca29684ea899d12da259441b07d60e4a1c4437786ee0dda1ba429e053a0a70147428d8512097c0efc1d7833705a20aac15101f5032404e806d801b else 0x286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f2) else (if page < 3 then 0x28e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432 else 0x296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a399472)) else (if page < 6 then (if page < 5 then 0x29e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2 else 0x2a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f2) else (if page < 7 then 0x2ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a999532 else 0x2b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab99572))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b2 else 0x2c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f2) else (if page < 11 then 0x2ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b199632 else 0x2d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b399672)) else (if page < 14 then (if page < 13 then 0x2de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b2 else 0x2e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f2) else (if page < 15 then 0x2ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b999732 else (if page < 16 then 0x2f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb99772 else 0x2fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b2))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f2 else 0x30e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832) else (if page < 20 then 0x316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c399872 else 0x31e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2)) else (if page < 23 then (if page < 22 then 0x326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f2 else 0x32e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932) else (if page < 24 then 0x336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb99972 else 0x33e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f2 else 0x34e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32) else (if page < 28 then 0x35626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a72 else 0x35e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab2)) else (if page < 31 then (if page < 30 then 0x36646cc4d981b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af2 else 0x36e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b33) else (if page < 32 then 0x37646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b73 else (if page < 33 then 0x37e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb3 else 0x386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf4)))))) else (if page < 51 then (if page < 42 then (if page < 38 then (if page < 36 then (if page < 35 then 0x38e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35 else 0x396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c75) else (if page < 37 then 0x39e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5 else 0x3a6e74d8e9a9d343a6674c8e989d303a5e74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0e3a1a7430e859d0a3a127420e831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf5)) else (if page < 40 then (if page < 39 then 0x3af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d38 else 0x3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d79) else (if page < 41 then 0x3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba else 0x3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa))) else (if page < 46 then (if page < 44 then (if page < 43 then 0x3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cac7954f2a1e533ca47944f281e4f3c9c7934f261e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a else 0x3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d) else (if page < 45 then 0x3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd else 0x3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd)) else (if page < 48 then (if page < 47 then 0x3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d else 0x3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e) else (if page < 49 then 0x3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fdf9fbe else (if page < 50 then 0x407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff else 0x40fe81f903ea07c40f681e903ca07840ee81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f))))) else (if page < 60 then (if page < 55 then (if page < 53 then (if page < 52 then 0x418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a080 else 0x4208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e941d0839d07320e541c8838507020df41bc837506e20da41b2836106ba0d641aa8351069a0d241a28341067a0cd4198832d06520c94190831d06320c54188830d06120c1) else (if page < 54 then 0x4288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d0832105 else 0x4308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a32145)) else (if page < 57 then (if page < 56 then 0x4388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c32185 else 0x4408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c5) else (if page < 58 then 0x4488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d1032205 else (if page < 59 then 0x450c8a15142228345048a05140227f44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935125a2494490891d1232245 else 0x458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287)))) else (if page < 64 then (if page < 62 then (if page < 61 then 0x46108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d164a2c8 else 0x46a68d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd1199a33246628cc1197a32e465a8cad195232946508c99192a32346448c8518fa31e463a8c6918ca318462e8c5918aa31446248c41187a30e461a8c31185a30a) else (if page < 63 then 0x472c8e511c9a39247228e411c7a38d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa354 else 0x47c28f811efa3de47ba8f711eca3d847ac8f551ea23d347a48f451e823ce479a8f311e5a3ca47928f1d1e323c547888f091e0a3c0477e8ef91dea3bb47748ee51dc23b7476c8ed51da23b347648ec51d7a3ae475a8eb11d523a947508e9d1d323a547488e8d1d0a3a0473e8e791cea39c47368e651cc2397)) else (if page < 66 then (if page < 65 then 0x485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120d2418482e905920a241348249045208240e481a9031205a40a48129021203a406480a9011201240148008ffd1ff23fc47f68fe51fc23f747e68fc91f8a3f047de8fb91f623eb47d48fa51f423e747cc8f951f1a3e2 else 0x48e891cd239247148e091bd237246d48d891ad235246948d0919d233246548c8918d231246148c0917d22f245d48b8916d22d245948b0915d22b245548a8914d229245148a0913d226a44c48929121223a446488a9111221a4424882910121fa43e487a90f121da43a487290e121ba435486890c9218242f) else (if page < 67 then 0x49a2932d262a4c4498092e525c24b7496a92d1259a4b1495e92b9256a4ac495692a9254a4a8494e9299252a4a44944928524f249d4938926d24d2497492c925524a249349249245248248f491c9235245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba476 else (if page < 68 then 0x54a6b349657ad195a24b40d56cac054c48a74d69226e256f8b30d67f25a44ea89da92b5a7ba57d89ef13222ced53fea32542fa8d8582aa30d596ac6159ec9ebd5ea2ca7561aab255f7ab6e5686a15d6112be94eb6b47135d2cb35550aa896392cb65846ad693c42cb24f06af3967626c95074b175359ad30 else 0x25fc55caa6f5420a7a653da9d95410ad23509e9bb92b9a843551ab03134da5714b4ead05631ab1a)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9529 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9529)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 21, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4373) : wantedMask i=outRhs i := by
  by_cases he0_34 : i<2176
  · by_cases he0_17 : i<1088
    · by_cases he0_8 : i<512
      · by_cases he0_4 : i<256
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
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases he4_6 : i<384
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
          · by_cases he6_7 : i<448
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
          · by_cases he10_11 : i<704
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
        · by_cases he12_14 : i<896
          · by_cases he12_13 : i<832
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := outPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
          · by_cases he14_15 : i<960
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · by_cases he15_16 : i<1024
              · have h := outPg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
    · by_cases he17_25 : i<1600
      · by_cases he17_21 : i<1344
        · by_cases he17_19 : i<1216
          · by_cases he17_18 : i<1152
            · have h := outPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
          · by_cases he19_20 : i<1280
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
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
      · by_cases he25_29 : i<1856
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
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases he29_31 : i<1984
          · by_cases he29_30 : i<1920
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
          · by_cases he31_32 : i<2048
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases he32_33 : i<2112
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
  · by_cases he34_51 : i<3264
    · by_cases he34_42 : i<2688
      · by_cases he34_38 : i<2432
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_46 : i<2944
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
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
    · by_cases he51_60 : i<3840
      · by_cases he51_55 : i<3520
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
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
          · by_cases he57_58 : i<3712
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · by_cases he58_59 : i<3776
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
      · by_cases he60_64 : i<4096
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
          · by_cases he62_63 : i<4032
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
        · by_cases he64_66 : i<4224
          · by_cases he64_65 : i<4160
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
          · by_cases he66_67 : i<4288
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases he67_68 : i<4352
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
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
