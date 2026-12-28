import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3740dc036c0da03640d8035c0d603540d403300c302fc0bb02e80b502c40af02b40ab029c0a2028409a0254094024c0920244090023408a0224088021c06f01a00620170057013004a011c0460114044010c04000fc03e00f403c00ec02f00b00280094024006c01a00640180058014 else 0x62c1880618185061018105dc17605b816b0598164057c15d055c150053414c052c14a0514144050c142050414004fc13e04f413c04ec13a04e413804dc13604d413404cc13104c012f04b812d04b01290498124048c10c042c10a0424108041810404040ff03f80fa03d40ee03a00e6) else (if page < 3 then 0x87421b084420e082c208080420007f81fd07e81f807dc1f607d41f407cc1f207c41f007bc1ee07b41ec07ac1ea079c1e507901e207741da07601d407481cf07381cb07281c907201c707181c006fc1be06e01aa069c1a606941a4068c1a20668199066019706581940648191063818c else 0xb442ce0b342cc0b2c2ca0b242c80b1c2c60b142c40af42b60ad42b20ac42b00abc2ae0ab42ac0aac2aa0aa42a60a942a40a8c2a20a842a00a7c29e0a742980a5c2960a542940a4c28709c026f09b826a09a4268098c262098425f0978259095824908f423c08ec23808cc23108c022f)) else (if page < 6 then (if page < 5 then 0xedc3b60ed43b40ecc3b20ec43b00ebc3ae0eb43ac0eac3aa0ea439e0e7439b0e683990e603950e5038a0e243880e1c3860da03670d983650d8c3610d803520d443500d3c34e0d343300c5c3160c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be42f00b982d60b542d3 else 0x11e847911e047411cc472117445c116c45a11644581144450113844d112c4491110443110843f10f443b10e443810dc43510cc432107c41c105840c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f20fc43e80f883de0f343ca0f243c60f083c10f003bf0ef03ba0ee43b8) else (if page < 7 then 0x145c5161454513144850f143850d142c50a1418505141050013f44f913dc4f013b84ed13b04eb13a84e913a04e713984e4138c4e2135c4d213404cd132c4ca13244c613044c012f84bd12ec4ba12dc4b512d04b212c04af12ac4a212604971258494124048f123848311f847d11f047b else 0x17c45ee17b45eb16d85b516d05b316c85b116c05ad16b05ab16a85a916a059d166859916605971658594164c591164058f163458b162457f15ec57815dc57615cc56d15b056b15a8552154054d151854014f853c14e853814bc52b14a8528148c522148051f147851d147051b1464518))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1acc6b11aac6a81a886961a546931a246861a146841a0868119f067719d066e19b0668199c66519906631988661197c65e197465b19686591960657195865519506531948651194064d193064b191c63c18cc63218c463018bc62e18b062b18a862918a062617dc5f617d45f417cc5f2 else 0x1df477c1de47761dd07631d8075f1d7875d1d3c7351cd07331cc872a1ca47261c947241c8c7221c8071f1c7871d1c687191c587151c507131c2c7091c006f81bc86f11bc06ee1bb46eb1ba46e71b986e51b906e31b646d71b586d41b446cf1b346cb1b206c51b046be1aec6b91adc6b6) else (if page < 11 then 0x1fe87f91fe07f71fd87f51fd07f31fc87f11fc07ed1fb07eb1f947e21f807dc1f6c7da1f647d81f5c7d61f507d31f487d11f407cf1f387cd1f2c7ca1f207c71f187c51f107c31f087c11ef87bc1ee87ad1e907991e5c7961e507901e3c78e1e3078b1e247861e0c7821e047801dfc77e else 0x23e88f923e08f523b48e723908e323808db23688d923608be22f48bc22ec8b622b48ab22a88a922648982250890223c88e223487321c486f2188860217c84a2124848211c846211483820dc83520ac82a20a4828209c826209482420848202064811203880b2028809200c8011ff47fc)) else (if page < 14 then (if page < 13 then 0x27489ce27349c026f09b926d89b526b89ab26a89a826949a0267c99e267499c266c99a266099726589952650993263897c25b8966258c95d257095b25689562554954254494f253493d24e092f24b892d24b092b24a891e247491c246c91a2464918245c916245091324489032404900 else 0x298ca622980a5c296ca5a2960a532934a462914a432908a3f28f4a3c28eca3928e0a3628cca3128c0a2f28b8a2c28aca2928a0a272888a1e2860a152844a0f2838a0d2830a0a2824a07280ca0027fc9fa27dc9f627d49f227bc9ed27b09eb27989e2277c9dd276c9d927609d727589d4) else (if page < 15 then 0x2db4b6b2da4b672d8cb602d78b5c2d64b552d44b4f2d34b4b2d1cb412cfcab72ad4ab32ac4aad2aa4aa72a94aa32a84a9f2a74a992a54a932a44a8f2a38a8d2a30a8b2a1ca862a14a842a0ca812a00a7f29f8a7c29dca7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64 else (if page < 16 then 0x318cc61317cc5d3164c553144c4d3124c473114c4330fcc3b30dcc3530ccc3130b0c283090c223068c17304cc0f3034c073014c012ff4bf92fdcbf52fccbef2f44bcf2f34bc92f14bc32f04bbc2e8cba12e7cb9d2e64b952e4cb912e3cb8d2e24b852e04b7f2df4b7b2ddcb732dc4b6f else 0x48051f647b91df47451c546dd1a84681197462517b45b115f4579158453d14d450d14144ed13444cd13144b51264491119445d10d442d10643f90fd43cd0f243c10ee439d0e443890d9433d0b342b50a942990a54288c9f326cc973254c8b3224c873214c7531ccc7131bcc6b319cc65))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x50a9429509d4265095424508d420507d41d507141b503940d503140b502940950213fd4fe93f84fdd3f64fd53f44fcd3f24fb538d4e293824df53714d9535c4d5534e4d1533f4cd13274c793144c192f84b9d2d64b192b94ad12a74a8d2974a1d2764999258494d24649092394885211 else 0x53a14e753994e353894d8535d4d653294c953154c153014b752cd4b252b14a752954a1527d49952594955215484520947f51ed47951e147751d947551cd47251ad469519d4625185460517d4545149450513944d512d44751154445109441510143f50f943d50f143950d143350c542b) else (if page < 20 then 0x58f163b58e963458b9625589161e5871614584d60457f55f357a55e157595cc57215c357055ba56e55b356c95ac56ad59d564158b561958255ed57155bd56a559555e555d5565539543550553e54e953954dd53454c95295499525549152354515135449511544150854154ff53f94ea else 0x5e4d7925e4178e5de176c5da17665d957645d3174a5d1d7425cc17275c7571b5c657135c297095c217055bf56f85bdd6f55bd16f15ba16e35b7d6dd5b4d6ca5b016be5ac96b15aa56a75a696985a4d68d5a2d68a5a256815a0167359596555949651594164d59316495921646590963e)) else (if page < 23 then (if page < 22 then 0x637d8d463418cf63398ca63258c862fd8bb62d98ae628989a625988f6235888621987c61d587061bd863618985e6159853614184e611183260b182a60a5825608581f6065816604d80e60158005fa17e35f817de5f517cd5f0d7c05efd7b85ed17b05e8d7a05e7979c5e657985e59795 else 0x69ada6a69a5a68699da636985a58695da546949a1e6855a106825a0567f19ee679d9e467899df67699ca66dd9b466c59ae669599d663598465dd97065b996c6599965655595465319496521947650193a64d993564c192c64a9929649591c6449910643d90e6431904640d8f963b58e5) else (if page < 24 then 0x6ea5ba76e81b9f6e29b816df5b736dc1b6a6da5b666d91b616d81b586d59b556d25b466d15b426cf1b236c71b1a6c59b156c51b126c3db0e6c31b0b6c25b076c19b056c09aef6bb9aeb6b7dad46b4dac56b01abd6ac9aaf6ab5aa26a61a976a59a956a19a7f69f5a7c69e5a7669c5a6f else (if page < 25 then 0x751dd457505d4074e1d3774d9d3474cdd3274bdd2c74add2974a1d247489d217481d197429d077419cef73a5ce572f1cb272adca27285c9e7251c927239c8771e1c687171c4f710dc3a70c5c307099c137045c0b7029c09701dbfb6fe9bf96fd5be46f89bd16f41bce6f25bbd6ed9bab else 0x79c9e7079b9e6b7999e637931e497915e4178e9e3278b1e24788de1a7859e0d7821e0777f1df977e1df577b5de37785dd67735dcb7729dc97701dbd76f1dbb76e9db776d9dab7699da0767dd9d7671d937645d8b7625d8075f9d7c75e9d7975c9d6b759dd667595d627585d607529d48)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x807a01b806a0178011ff87f79fda7f65fd77f59fd57f51fd37f49fd17f29fc67f11fc27ef9fbb7ec9fab7e59f947e3df8c7e25f837de9f797dc9f6f7db5f567d55f4e7d2df457cedf337ca1f257c91f227c39f057c09ed97ae9ead7a8de9d7a55e927a35e8b7a29e877a19e8379e9e73 else 0x862a187860a17685ce171858615f854a151853e14e851e14484f613984d612f84ba12d8466118844610d8426107840e10284020f883d60f483b60ec83aa0d2832e0c783060af82b20ab82920a3828609f821e0858212083820606b818605b816604d812a04880fe03680d202b808a021) else (if page < 29 then 0x8d4a3518cfe33d8cee33a8cca3308ca63278c8231f8c523138c3a30d8c2a3098c1a3038c0a2fd8bde2f68bc22e58b922e18b7a2d28b1e2bf8aba2a88a662958a0226a89a624a892223a88e623788d2231889e222888221c886a21687ee1f987ba1d3874a1c186fe1bb86be1a9864a18b else 0x92ce4ab927a492922648291e247491c647091ae464918245f917a45b916a4599162454914e451913a44b911243c90e243790d643390c64199056412903e40d902240390023fc8fbe3db8f6a3d88eb639e8e563938e323858e0a3818e0237f8dfa37b8dbe36e8dae3658d7e35b8d62356)) else (if page < 32 then (if page < 31 then 0x96ca5b096b65a996a25a4968a59a9642589960e57c95e657195ae564957e55e9576558952654294fe53e94f653c94c652b948651d9466518944650c942e509941e4f993da4f493ce4f193c24ee93b64ea93a24e5937a4dc936a4d993624d693564d4934e4d293464cf93264c692f24b4 else 0x990663998de63498ce62c989e624988e621987661b986a618985e614984e611983e60e982e607981a604980e5ff97f65fc97ee5f997de5f697d65f397ca5f197c25ef97a25e6978e5e297865e0977e5de976a5d8975e5d397425cc972e5c8971e5c597125c397065bc96de5b596d25b3) else (if page < 33 then 0x9a7669a9a626959a526929a466909a2a6889a1e6849a0e6829a0267f99f667b99e667899de67699d667499ce67099be66d99b266b99aa66999a2667999a664998e6629986660997a65d997265b996a6599962657995a6559952653994a651993e64e993664c992e64a9926648991a644 else (if page < 34 then 0x9be26f79bda6f59bd26f39bca6f19bbe6ee9bb66eb9baa6e99ba26e79b9a6e59b926e39b8a6e19b826df9b766db9b666d79b526d39b4a6d09b3e6cc9b2e6c99b1a6c59b0e6c19b026bf9afa6bb9aea6b99ae26b59ad26b39ac26af9aba6ac9aae6aa9aa66a89a9e6a69a966a39a8a6a1 else 0x9d8e7449c726fd9bf26fb9bea6f9))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2184 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 8, refAt (2176+i.val)<10084 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2184) : refAt i<10084 := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := inPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := inPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases he24_25 : i<1600
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5030, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2184) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5030, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164879007871476253 165582699642819166 143912845880267418 130115650116980534) (.w4 306746729760886314 301393353611873854 275045616024493806 235527350190934326)) (.seq (.w4 254949664629658626 264945496780638202 274655678963714130 117312159136549458) (.w4 75514950436850630 103797164092492650 110411280563768186 65233825220593474))) (.seq (.seq (.w4 101122980001286974 165159340482824826 165019732509921870 167553084609860186) (.w4 137012336785429150 125893598351139298 87329645315826190 278599055994589146)) (.seq (.w4 123787040433217622 254954466506247798 72412674086475730 118714375778017738) (.w4 101262613649622850 164879007846566710 167553024479793758 137012336785429150)))) (.seq (.seq (.seq (.w4 94408172482798050 223987490168180733 107736834566201074 165439221895596894) (.w4 137012989506425494 28965240397570530 279441749991033353 116605229023036210)) (.seq (.w4 71854268199932930 28923540346571710 100841479249661846 165301220432480890) (.w4 127587894359559990 131805015170420434 95534458915463542 240170411572271805))) (.seq (.seq (.w4 46374744252417746 139545551313241538 128003728604596962 307019275509238426) (.w4 170089563546395166 143912970545599210 130115650116980534 301393714460952338)) (.seq (.w4 128291581803175662 24708309258641951 98027919231750150 143912390548589262) (.seq (.w4 291010983197482734 203296773006099969 65798695092553034 65374773168643150) (.w4 144334822014125350 291260254542172758 143623859133812534 278593932243308534)))))) (.seq (.seq (.seq (.seq (.w4 54255952309625206 138276036344874330 71854268199931458 143626994329653846) (.w4 230143893301563090 139548278506068290 75789433256216450 165439831764436802)) (.seq (.w4 143909281154798170 305193424920448674 45108308758037646 301393718669152242) (.w4 123784119729364718 123223451585809806 65656239587003242 76074107927332678))) (.seq (.seq (.w4 165157729725384814 137012989506425438 130261047641317858 102814093375344063) (.w4 175009383965723014 51866022981994910 222720852865911450 164738339137593422)) (.seq (.w4 291260254655681114 63688779678945078 133493401226642690 50599042212110874) (.seq (.w4 278599056005734942 142778626740101659 143912846010294810 306741739004039158) (.w4 294748864382443894 175575262238179742 75929874354867050 139543283516770394))))) (.seq (.seq (.seq (.w4 165301207488467550 305193424920448674 53799549809402230 231307360200230566) (.w4 307163925850818974 143912390489343390 287176097256247094 278599056005728018)) (.seq (.w4 9360848221734146 228916540682732742 160093783096761510 45110335968711322) (.w4 91697518697743562 33992435043076814 291544723203228586 48767363053064154))) (.seq (.seq (.w4 492591959835038 53981771053727750 272258309803542018 305193424783217382) (.w4 63687684445504654 307167915646455798 278599056157511666 101263699192155710)) (.seq (.w4 138282534526322498 97322616798385810 142782513541745074 127861041141187526) (.seq (.w4 287179880991625806 137016833471483894 260619146230440418 46375809289490437) (.w4 203302214807916106 272259314824052842 143767727407304698 226560936020222326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141938161548467053 97745155723956094 240027788748459574 137013144225388942) (.w4 45110335869755874 14570687302274770 273524951686259222 128291594440214290)) (.seq (.w4 287183733557891062 301397833486372850 267471598822267559 141938161548465942) (.w4 278593764562766562 121534970015223410 100560073170160146 94368263427000138))) (.seq (.seq (.w4 230886646500231186 138276590291978234 51868033153044054 240034132284870170) (.w4 14570403954231730 165163395002859922 131805049603035738 166009181279297622)) (.seq (.w4 63687684445504654 307167915646455798 278599056157511666 17629014365376062) (.w4 141093551904981458 133496553683749430 239895860034080706 158686403809321078)))) (.seq (.seq (.seq (.w4 41028819862229394 307301682420190834 306741739170635358 49187767259041342) (.w4 49047025439278422 291539195334296062 301393723050886650 272265435262689006)) (.seq (.w4 55908516011904570 92116906068084094 133493912309271094 185703547648935206) (.w4 160378393277829610 41028892872868350 307309666838841106 353310498689566))) (.seq (.seq (.w4 49328509032269170 291539195334297154 301393723050886650 272265435262689006) (.w4 144333121386095135 97322964772392898 305193424935389914 143624550460493374)) (.seq (.w4 353675570913806 49328509032269170 143908469202559070 287180040011456886) (.seq (.w4 33856734397046330 307161211293467038 143767736230289378 301398692327919166) (.w4 294784038043754222 126173514233086914 143767736226488858 305193424920448674)))))) (.seq (.seq (.seq (.seq (.w4 301398692327919166 55389415732518638 219339390691247162 144327872752066670) (.w4 278594249961971258 222824500030538894 139545551227126482 272258541774113530)) (.seq (.w4 278594245568434170 161785608080428598 139545551451921558 143912390550031098) (.w4 162485336638948494 76917111219750330 291260254460121050 143772658119151106))) (.seq (.seq (.w4 293270505500647798 174449045332630981 46381955420721570 162483004684832774) (.w4 170089563506017998 287176097106039530 64389748246515202 291260254460121050)) (.seq (.w4 143767727653326646 139507907123683702 29203804206729982 61299295849092666) (.seq (.w4 133493358277234230 77198869667186826 305193424920448674 278599056005730290) (.w4 138282938298697423 127579441607151134 278594215478367802 140388301326687627))))) (.seq (.seq (.seq (.w4 127579441607151450 293270088691425006 110411173299952673 90285858357184322) (.w4 85610053185245778 171916968892501258 79874999513453882 34411379038687238)) (.seq (.w4 139545439745413058 36806733731529446 164738339137592714 143768461962711634) (.w4 66644266934406966 131805015362182750 266108604051562222 46233615736968069))) (.seq (.seq (.w4 262300660250116114 229760815288357765 170082730037548394 266632757343720811) (.w4 36803761618491014 61299180098093790 144189471841263162 76917111225917978)) (.seq (.w4 634978748794234 77198869667190122 305193424920448674 143626994213916162) (.seq (.w4 278599056005865998 297170042471555042 144332129131369266 34974350455934890) (.w4 188976694 0 0 0))))))))
def a0 : List (Nat × Nat) := [(615,72543150104735311243403310),(2182,8855365009613630971933),(2083,5131957245591694599718176481968153),(1507,8904609234338642879147635549298830),(1890,239475540931305279580265534130851705208610004884783129),(1863,53337869761578665174106750128121708573),(1370,10750231725762817697265286979518493),(435,72543150158762562980118557),(1441,57224257004693416248471458824326076409471489772130108822431192623513355108399)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 209629616523121173 253120631315432146 33570222702010510 61292342381446038) (.w4 192880747164272138 76917394754832166 167412291250227346 167693770558083658)) (.seq (.w4 131805049607364154 166009181279297622 143772705369949326 301398705213349858) (.w4 118011219795222254 35540521648857342 141938810189448162 273770685035646846))) (.seq (.seq (.w4 127579055161412010 172897088958169742 162908644381103418 25409514051798510) (.w4 253118406604031426 33288747725295510 165440819569558458 165582691052622486)) (.seq (.w4 131805852861272734 166009181279297622 23999652618375170 634978748400702) (.w4 143764596397905258 301393723202670578 259274723743047406 67629948889661926)))) (.seq (.seq (.seq (.w4 72130258726751726 90144356364519530 223992661434501642 191199349076198894) (.w4 266632143234205114 167412291167002006 167693761968149066 291260254546763322)) (.seq (.w4 144190623018192694 23999652389397018 54396557566215230 41026942982750226) (.w4 143913442858307574 35544979949953398 65796934092752263 266066526110025530))) (.seq (.seq (.w4 138276616039106650 25403913619312510 35537734199083742 291260254542172766) (.w4 307163968813731638 634484900562638 143764596397905258 301393723202670578)) (.seq (.w4 140351546082795246 99013128789368422 273527567207434086 127157108879196902) (.seq (.w4 278590994404675114 162869247718657594 299847839690330670 144327877027497254) (.w4 273531033209343870 25826314839461826 54396935510494774 192880747153917306)))))) (.seq (.seq (.seq (.seq (.w4 272261724406482726 291260254522249958 143623859133812534 144194320834699790) (.w4 35579902350271002 299843093747798549 141938161543611686 97745155723956094)) (.seq (.w4 143909276859829814 57493137951923950 25869015507469606 84515372241984665) (.w4 66645804342642494 163788288076221094 163720355521698605 141934338998472118))) (.seq (.seq (.w4 25864458531053294 26145963569258925 65233700726970505 26111208844363046) (.w4 165019753984230110 137016833471484514 144194917835022818 86625506896454170)) (.seq (.w4 301393718889481934 223949317666053870 279435389144467978 301398645077118982) (.w4 19074260106714862 36243672109617710 191199349281063646 51868161964445274)))) (.seq (.seq (.seq (.w4 62144751617379866 192880747164272138 167693753377952406 131805049607364154) (.w4 166009181279297622 143772705369949326 61300550079160290 301397833233797082)) (.seq (.w4 304350417298163211 65233812353780002 66645804342643510 167693753378081446) (.w4 291260254522253282 278599056156069686 230176276262852615 101019531584413242))) (.seq (.seq (.w4 100986198204160941 86627800492219998 144335552201691074 142779842062780158) (.w4 143912845977650162 128291534400065526 307163968815173618 35573270899532150)) (.seq (.w4 243272224020567269 170230300810480438 190882643761368570 82263920482392094) (.seq (.w4 141934553988269886 165019753984236290 143767736226484834 278599056156069686) (.w4 634793171717658 61435832882627914 217795229665926222 102670546904879894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84515286353643530 46374924471699266 26111208844369670 167412291286535726) (.w4 165582699642819146 143623859133812534 126879233328874946 301393353631140518)) (.seq (.w4 183418007797309166 105063668475827090 65233820943714594 216387657445613318) (.w4 243266782394123986 167553015892087374 305193424920448674 307163968648974958))) (.seq (.seq (.w4 14148191365826254 143623691359424474 127024781172613646 43282827340194331) (.w4 170927567245870230 209637751212286370 71826935583902 144327709558774090)) (.seq (.w4 128003715720351682 272261784430256666 137012336676508386 287179232336355810) (.w4 143623691359424474 307203950639522318 307163826886609309 61292260671557594)))) (.seq (.seq (.seq (.w4 305193424934866930 3844458772111734 61999689016737906 209637751284371918) (.w4 38633898744943774 41026393259442178 143909281154797554 141937663401854850)) (.seq (.w4 144328220649392882 139544202692070150 283621347147845430 273530260053098498) (.w4 190494759761284638 65515287318043030 104224427400431666 51722953267154510))) (.seq (.seq (.w4 98590967971647426 164877873972054790 143912390611243594 135321124496936510) (.w4 137011967280744322 177682531825065710 48344630892500126 237076703624105354)) (.seq (.w4 248894735801844326 273527592895586494 94790536089374182 127158951514540618) (.seq (.w4 64393686843983822 175575404986565774 127864408525707486 176278087298912894) (.w4 181771131467536266 90709071742703834 105062693358209898 65515304500529442)))))) (.seq (.seq (.seq (.seq (.w4 75930196458276666 75228544840697954 139543283439831454 167412291286274646) (.w4 167553024479793738 143767736226487866 66507777012074622 301393353835482886)) (.seq (.w4 287421259345239790 57210371030980966 183737122806890498 34974152855585830) (.w4 170230300912981290 143764927168712698 76492961785777714 278593880563846918))) (.seq (.seq (.w4 100422745733106079 125753165731531390 144191842741454790 181771131516031614) (.w4 171917312558438618 118714229730774446 90426969544919094 65233812336084810)) (.seq (.w4 75930196565231426 75232474735773794 164738339137589846 166004985124688474) (.seq (.w4 66507777012074622 291260254673899270 143767727407300722 130261309613089142) (.w4 50601065063156167 128567597724671582 223848522443856442 143912390611636822))))) (.seq (.seq (.seq (.w4 278593987872362486 69737880245803579 249042538423063170 273525973734988890) (.w4 66503529315504714 87366706723753634 24704877581375601 101551385886001586)) (.seq (.w4 66078421963049254 65656024773495142 74382015589189446 164878299302791230) (.w4 170230300936180306 306741485552734202 291260254672457526 287174967443918362))) (.seq (.seq (.w4 236271560744964086 74946417177991197 75514950574348698 65093603162262130) (.w4 74382015367153482 127722154821355582 165441949269695034 167693770558345810)) (.seq (.w4 137010279362666466 306741485543432674 291264734319808162 53522640127200794) (.seq (.w4 775548737888350 22870561287241734 273526209955696146 223988112944079126) (.w4 165439788831808506 22516322 0 0))))))))
def a1 : List (Nat × Nat) := [(1739,500954467314530152730476693317227165098018),(185,77078355980785394275278995),(257,42207857216471960962256058009719922735),(717,2981796485944841727249272549908484),(2179,1080977174025101341),(28,1080977174025101358),(625,5172608727857479820958489858130048),(1678,347127895277914772314861548291442380242958),(171,4639356595570609697608984587787824544948892382952578523790901455089612098498488281877973762850830)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143909276859826861 143764119644868122 273488862026079982 283940784141574422) (.w4 143909130731197486 278593987929903094 102809471990531599 74241295058667338)) (.seq (.w4 287179872404178446 305193424720432702 131810018852013922 4019907112411510) (.w4 18371690417652399 185710100741721626 353078569015150 292242126883848210))) (.seq (.seq (.w4 37331352200217742 161919470615075982 40325239832774054 53691362594853790) (.w4 70383822243246 292105628655227770 202739071662367210 34556501579600702)) (.seq (.w4 142778957200560066 272261707344714298 128286612398478050 41025100310449690) (.w4 278599056005730290 88069169957248994 214557185119031257 176279251379752330)))) (.seq (.seq (.seq (.w4 105203529661486986 180075611423705958 74951420863383654 165441957787799114) (.w4 167553024479531670 137010279383241374 306741485543432674 4014894897368738)) (.seq (.w4 301393718755787918 88070458598039278 69598259368107665 218215771601704462) (.w4 275919078080976522 101545690658841034 65093079184771946 73819069708699466))) (.seq (.seq (.w4 283940814141196354 142782577969794010 130395247968454418 165441949237184966) (.w4 167271549503083082 143767736226484894 305193424720432702 131810018852013922)) (.seq (.w4 278599056005603414 59181636624091591 72110408931482 224266293874331586) (.seq (.w4 171914765597741058 223848522443854738 65374820444212070 279436205170558782) (.w4 143625293503078310 164738339137589846 272261788832961106 128286612398478050)))))) (.seq (.seq (.seq (.seq (.w4 66507777012074622 291260254673899270 287174967443918362 88074985506803702) (.w4 214836766169305025 165019753984233474 278594975808950882 32166829130553455)) (.seq (.w4 220049580911171614 63130081458986878 74946640396881926 94086642430714314) (.w4 65092155740457866 207667439111178058 25405382312658994 128852719093489218))) (.seq (.seq (.w4 165019753984231878 128286612396118618 137017305921161342 127024471798260194) (.w4 143772108239472066 227751128366260598 32163719706248922 25404699502121938)) (.seq (.w4 170506299805569775 74807431928417594 273529938078141934 165019753984235446) (.w4 128286612493505122 104220016518170466 137010279511952338 128852719017987642)))) (.seq (.seq (.seq (.w4 82403970731413494 74241024511510994 109425667147631218 131808975117813566) (.w4 88497197825593094 201893383900040669 104220042240923158 15271144029785042)) (.seq (.w4 125758302446355502 74809381923782658 88457911813344842 272261775945437190) (.w4 137010279387173602 128002328416559586 25407027312921030 143763466881538934))) (.seq (.seq (.w4 65657854465345350 73818799348189250 167693753491984974 109426629226467322) (.w4 131808975117813566 301398692320190550 32449329515044590 141938157485890122)) (.seq (.w4 107456089822795286 72271932335263202 106476227213854526 167270437183228818) (.seq (.w4 137017305921161342 278599055994593762 287424317172686934 19076911194768778) (.w4 273951128447942658 32440766355804902 71005647092883051 138276590441531386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125757306118144826 143912390611505750 137012074596208630 252597109246463650) (.w4 293093952187343337 84768097743344358 87048406619588426 166707774893005018)) (.seq (.w4 252554309791060606 293086277038317162 165164537208446558 128286612493505118) (.w4 135321124553295998 143623858897882786 278594245641437906 96618409695289623))) (.seq (.seq (.w4 178533851462175874 304351851748199918 65515287330621734 106758050083178546) (.w4 141090107595362306 75367950950928346 164738261766179554 170230300936180306)) (.seq (.w4 137010279348113402 306741485543432674 51865640938180258 41027664476831858) (.w4 301393718719090674 83783085877960430 230320337904797626 297590117314268690)))) (.seq (.seq (.seq (.w4 127017612732203730 65515884351653314 185677014411708478 227792887000139086) (.w4 297593776462303170 251712826909204594 73818799135067126 167553024480190342)) (.seq (.w4 137010279362666042 306741485543432674 4012601384832674 143764596419923510) (.w4 287183939716711718 278599055968899058 170926347751162539 162912540007143446))) (.seq (.seq (.w4 209635393214552458 38633898744943774 24000142184611842 41034072583243046) (.w4 170089563388710898 51865679455654630 301393718889480306 104253981120470766)) (.seq (.w4 63720841385023925 63128191773380613 137012980978749426 144293058899156718) (.seq (.w4 64389323053402850 73959540949976854 63688113774206854 4014894708099986) (.w4 306741485552732002 291260254522118738 278599056156069686 212332662268431)))))) (.seq (.seq (.seq (.seq (.w4 141936044290018890 19213023232592610 296749351575946638 165301228867356414) (.w4 291260254522249954 232010618183421750 220609120476795474 39200495229014678)) (.seq (.w4 3733930798812794 306741734738434446 170371038549057262 69039895313620962) (.w4 141941150918582150 107458413220924154 63123123897044998 62987093541454546))) (.seq (.seq (.w4 165440793817972842 131805045287883354 230185475969327190 272265173244776894) (.w4 76211624397050602 167271613979364174 306744629458439210 165019732509401462)) (.seq (.w4 63128050073765631 164878350854064278 278594245662413406 251711353846012831) (.seq (.w4 67631954629429030 143768457667482206 305193424920448674 220609120476798702) (.w4 65375859884233366 164883165566409334 144157965030068810 248757769187428094))))) (.seq (.seq (.seq (.w4 278599056005730898 255794741488099810 215681835394335442 298437973668595190) (.w4 143909113444505802 51862960645280186 159814442449965046 170371038527819758)) (.seq (.w4 273527189324858779 72007475070450 298154725004739982 249180080650789106) (.w4 159535256814948346 159814442484437434 101688034648199150 164738339188968270))) (.seq (.seq (.w4 144189944177431186 131810018957657498 278599056139296854 74275188934043) (.w4 53554542116806570 137012336676510018 68610769114964450 167413974854731894)) (.seq (.w4 127023174751162954 159814442449962434 170371038554034158 143764884124409826) (.seq (.w4 141905516782100854 107455359636933370 143627011427607038 227503677063633094) (.w4 51861878322561746 51901993423802974 0 0))))))))
def a2 : List (Nat × Nat) := [(452,6420196591717447507998),(2179,131955221438611),(1767,131955220963457),(368,1395275980644374657077844393897679820270292997967074182524092790431748)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131805045287880129 230185475969327190 272265173244776894 101825898817327850) (.w4 301394440462211198 51904540341506634 141935511518519533 75086458796576330)) (.seq (.w4 77344593717697154 101825898703819358 167271532325443710 272261548373115994) (.w4 306741734857052906 51866022981999518 305193424920448674 300792952814772598))) (.seq (.seq (.w4 260295357119005986 280004914757963266 167553024480186354 76213737291452410) (.w4 167271613979364174 164881241196268542 230177358507217482 287180044300521918)) (.seq (.w4 67631954795106286 291260254436527998 278599056156069686 302939198383235431) (.w4 40748375667839718 141941924171815838 143772108400823026 67626654639657626)))) (.seq (.seq (.seq (.w4 139548506250743790 300828741598119362 101825898821127842 164738339269187710) (.w4 305193424803140242 272265173391839226 77342536397686206 76210932769825126)) (.seq (.w4 137017306000591694 301393718744785378 164738339137593430 287183347032592986) (.w4 226376819357425751 128568598387171370 101830597395812102 159530815915892154))) (.seq (.seq (.w4 164878346532884926 167553084609073814 170367924575477306 143909306830099198) (.w4 301433279614230254 14007600131280593 207242129937469334 165160336909736066)) (.seq (.w4 129698359558607450 273531810640371798 197250613480883094 51440744052888006) (.seq (.w4 41587938547008094 49048520088027926 272262746606338062 171071624902415078) (.w4 278594249962885878 301393246443079110 258893633380523614 224132797680390602)))))) (.seq (.seq (.seq (.seq (.w4 71426549784583746 287180069975432762 128853672707428346 128291109168025074) (.w4 85927870130659702 71285528630462754 176279805400254430 103093429405553430)) (.seq (.w4 141098530007747406 177261875300339650 125611397451286402 164738339137589838) (.w4 129694708831949394 287176440699363414 144018125153574638 106471983851575050))) (.seq (.seq (.w4 135319543935993594 29070191972647974 138281606758080738 86345088557850206) (.w4 170367924670631454 128145874911040242 287176440699356614 291259408399142562)) (.seq (.w4 128853672707425246 144191889883433843 29063431717455610 4433679831602514) (.w4 106467950747648122 296188836860592134 230176237384441022 272257652647335726)))) (.seq (.seq (.seq (.w4 171212362390770406 131802244954525690 278597406636838462 83112652187209294) (.w4 235108590923748246 103375308114430350 115195625035205454 113792068412839226)) (.seq (.w4 164877946953734998 167553015889597078 128852719115113118 166008369532833798) (.w4 245982833812638606 159105115725955193 242144863845551686 5282567116752486))) (.seq (.seq (.w4 270435349594965274 211121293952202 37648431369224194 171071624997311130) (.w4 287176432138916598 278597406636838446 66788340437978702 179340129471499218)) (.seq (.w4 247347121511929314 250553929940016878 140389439327766726 183173708935532546) (.seq (.w4 270434254332566706 38069492747796494 291261263740601394 171212375275933282) (.w4 219199074307346426 287180044300521122 128852719024411218 278594078130766054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115196741695478963 144048893341016566 37230999286121278 128853672707427898) (.w4 197103645103792631 32308588938467726 245944144768467350 103097883434093694)) (.seq (.w4 165442327165210538 170367924670632538 143909306829966946 287176440699356614) (.w4 128290709761494526 34836426322021262 278594262808337270 492742461133743))) (.seq (.seq (.w4 165021394543647922 135319531242330510 170226014522645366 171212362491564026) (.w4 287180044300518854 144051152385252531 144187474550655950 25972300930155562)) (.seq (.w4 32300316701429306 135319531242330510 170226014522645366 171212362491564026) (.w4 287180044300518854 126878279742987442 200592340768459662 191195745643596174)))) (.seq (.seq (.seq (.w4 205836091027295434 167412274074289850 291261349758571082 139546444691082850) (.w4 166008369670325710 102814853584557539 90566568829979834 127580970671606282)) (.seq (.w4 197112187587727274 8100293478125402 219199624057919886 112525005807616406) (.w4 164738339101673878 272261724406354514 129552816002110182 128145874911040242))) (.seq (.seq (.w4 287176440699356614 34841416899694242 197141969115749238 105625480125025293) (.w4 71850883771862486 165301220336272210 278593932095855478 144191889883439607)) (.seq (.w4 305894071312385786 14710888030868818 1337158614712446 222580467445205970) (.seq (.w4 2463475370500322 32159300115175822 177260943383797342 170367924670628830) (.w4 128145874911040242 139542806814727030 278171668238632398 104079287760916486)))))) (.seq (.seq (.seq (.seq (.w4 95355194402381910 273530474773811978 190912896258218522 73959601064840058) (.w4 112241391988442942 165159421930442754 165582682463343182 128852719115113114)) (.seq (.w4 141942645538098850 65234081944018670 124344480979552286 164738279007784054) (.w4 125898571865591398 227362242624064466 26952086016692722 201753088695670562))) (.seq (.seq (.w4 15974780874462818 143912390588306878 26994760920535042 303923682019705893) (.w4 296182866818304030 165441957960548422 52006412649042662 230176954886066114)) (.seq (.w4 125898447373278778 247349385110822910 287176440699358798 26994915412086334) (.seq (.w4 36803748733327617 38074401902887202 500833994473774 4996341897953286) (.w4 14291544647073930 170649240505093894 128145874911040254 128853672707424994))))) (.seq (.seq (.seq (.w4 287180044300523918 190912393758540543 112522102399505698 33566924167122946) (.w4 129694648701882974 291259408399670134 273488308115804098 197107252904002494)) (.seq (.w4 128852718999899910 263495946442575810 81140709229005446 101825829904385882) (.w4 245801517475759934 246226070841004842 164738339137589846 86488252664451666))) (.seq (.seq (.w4 192036437104762966 193302946957819942 36809005974225314 278595508256442054) (.w4 296182119463980602 171212362426554766 273524092498547434 266456188220936934)) (.seq (.w4 73122400453198242 144049756527331974 138275439271152650 208791088419250402) (.seq (.w4 288161916775236314 125892932660170754 170230300934083158 143909306829968106) (.w4 108475006260288374 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2069,16107815059),(2141,510092958781795305593177497659),(1976,68792112834121966428849064969866567791),(1786,20554686331531244292659735093395507360811486470189),(1253,584375708294821680348742787219),(1836,29324008393173360745398754622348462020138147209260),(1451,2509114261570562259001477753111815941842755625),(2173,328069590711811285849523353539509890654232),(1259,563549807173992520656952141385152481583163),(1218,20554664030786046370578211145868625594007008264203),(1400,5132006765008794814428723144794259),(191,1379400153007712598978334206940913332029763042650259333124),(42,37388716065444980578064516786741026874),(199,23386345755221829743255922603102586633741734666384),(770,3658098175603635418941775111903277244047310372144154878965423672790299150222832910353)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 104079287602450081 139541402372612182 108481921305085390 167556232708298961) (.w4 171212375275937338 277998547770607046 93524456971766962 273531029009796222)) (.seq (.w4 197385111370925766 38634259712775158 223561502404445230 128283816346193922) (.w4 165021394779442062 247346571973171598 143909276729019982 52007726933941998))) (.seq (.seq (.w4 278070856657477178 68616700573194769 101825623768238478 190350968609376062) (.w4 124344816066304854 138277221825449078 267900833663091454 5984652653429142)) (.seq (.w4 177263198149871698 165441949270477710 165301216075911830 170230300936180378) (.w4 129557746586686186 247350527548003058 52288235432513102 278171668088561634)))) (.seq (.seq (.seq (.w4 144155783292456966 135324045267902750 229613261898586138 126736588609487978) (.w4 49336802578071570 118855817543091570 162905917044230014 101825567969581454)) (.seq (.w4 159812290883951498 143488601961472374 164882456733881262 167271540912886422) (.w4 170367924575477306 143909306830099186 144327890018698694 141907062970327010))) (.seq (.seq (.w4 204710122267418334 70516956530334 62558846721789934 128852719128615618) (.w4 165017048127314006 77339272337627534 278594249961967106 272258258373251826)) (.seq (.w4 103625332274303722 81700592552843274 164878299174606130 278594971512148574) (.seq (.w4 216568698746113598 86063068003243217 216809208316759386 246223751486446106) (.w4 273527704598027262 32307154410610250 120829741679182814 93663953250618670)))))) (.seq (.seq (.seq (.seq (.w4 189505018890618742 128285396868729806 164738339137065582 129694713129013842) (.w4 139545151977229922 133491850735715790 131808833529383054 143909276723775638)) (.seq (.w4 272258258373251826 124345541926654698 291264734173534914 10911057334672067) (.w4 129973945977216710 199077508794613994 241301993887304526 241017327733117370))) (.seq (.seq (.w4 135327270728046990 126173518466584226 165019732511756878 170230300936049298) (.w4 170790162810868458 139542806828749570 278598622214555086 4433679886097091)) (.seq (.w4 1337158613008506 208784070631949054 273527176260556598 98594330802200126) (.w4 170367924670631874 52006893710807794 82268696370809446 85788263082037118)))) (.seq (.seq (.seq (.w4 176277327126140890 167550288492694442 172620291300722418 75929874370728726) (.w4 65094578146054806 238347825061496930 241021437881943874 129553894033658446)) (.seq (.w4 278594262808337270 305759866665730219 135322988540665898 128141627042235430) (.w4 278597406636838562 82973095814860366 138277045659571410 127579076625892058))) (.seq (.seq (.w4 164881640602010654 52288235503424074 62561835971977186 128852719024538590) (.w4 129694863472660482 278593811988024206 70392651750379 32447664060040258)) (.seq (.w4 144187465938568158 104080640649139446 171917312558435902 68471925642959478) (.seq (.w4 105063002622462342 65656033398950178 75789128257308486 75648704311658610) (.w4 167412274177318626 129694708831687242 247350527509209174 144327890018700878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 250555270109274082 140389439311645362 258331483277168642 135325784653372154) (.w4 112525856249417562 31315412116905566 11892319913705770 8660838113287650)) (.seq (.w4 267902951136629214 167553015858921854 129554057247530554 171212366686393074) (.w4 35685717227278330 247350540497915702 291259408399671022 107741682540711470))) (.seq (.seq (.w4 246223725789120314 124344996297383574 167553015889597078 104079304802112158) (.w4 301811888666943574 171212375128867038 127440528566879130 243830733146364142)) (.seq (.w4 105908299485487542 71145843432426486 65093079259749846 112523038647584586) (.w4 74241295066400822 224126479861222354 144187466121154310 127725504908433910)))) (.seq (.seq (.seq (.w4 165301216075911830 167693830689722978 52006412649041506 35685717227540350) (.w4 247350540497915702 128287286669811438 195807266164378510 138278866562785506)) (.seq (.w4 189370749739797126 118996834416269274 65093079307848306 73961499457423178) (.w4 272547429841176626 167411075737913186 170230300936180378 143912970545599210))) (.seq (.seq (.w4 62562145176060918 273524337362407430 278597406725578750 296189067676716622) (.w4 13441214218966586 273524337350872738 170367924670636030 52006893710807794)) (.seq (.w4 35685717227540350 130118042353995574 144330226581309170 203443062850559726) (.seq (.w4 12737775852921218 272258580423970566 143909306830361322 137009033955575238) (.w4 278597406738815682 203403727424392782 267893811446219086 273527330886720698)))))) (.seq (.seq (.seq (.seq (.w4 127158955772412266 144191572139511558 272262905500600946 129557746624565990) (.w4 143909306830361330 287176440699356614 144333649567482870 128286152937905014)) (.seq (.w4 1619265205868207 165019736854959094 115338654950989370 276487121925378046) (.w4 190214229681839710 94087033283348658 170790149925703618 126172754020861382))) (.seq (.seq (.w4 120826756636677806 112241941743470398 164736406404140646 10625738360037462) (.w4 5278018738258482 71517659267086 171212375306469710 137009033814155234)) (.seq (.w4 278597406738815682 68615247720582734 191199336236255630 86350856733789386) (.w4 258892457682341394 212062075688222 164880992216744274 272261788832961106)))) (.seq (.seq (.seq (.w4 171212375237661418 52288235432513530 241017129992396770 166003799788032006) (.w4 189505018886819390 167411200315559374 135327983641889678 7960066004066030)) (.seq (.w4 160093783009595926 277323269129999078 189784561047637482 141942104275487126) (.w4 7671178841620818 7958692688238230 170371038421913350 143909306830099198))) (.seq (.seq (.w4 287176440699356614 144333649567482870 126175090612575094 189505018866505390) (.w4 167411200315559374 190250788472556430 11758527395332417 2463037047242754)) (.seq (.w4 273531484112755086 190209097265385122 112243930197592118 272261698638515662) (.seq (.w4 170648162601865958 52006893710807806 241017129992396770 128853672707428358) (.w4 204284315057195918 189820471254750495 0 0))))))))
def a4 : List (Nat × Nat) := [(1588,10425668612005854081427123030171659),(1712,76775091508213606964682863),(1451,628941549635308408793679945839),(668,122603750124491315181765607008379252108782030400911585994745143302),(56,172882386044907705743472061603786854088709),(1351,628950012817026492349956644975),(1348,5517171963105483216534565592088588)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 219453506131217 8519469423992830 139545151977226486 190214070771320270) (.w4 78042959779404174 143909276796521986 144327881458258674 287180044300525294)) (.seq (.w4 33715422661350675 41312528274101742 12173799185647266 131806449781899602) (.w4 170649395352373418 143909306830099198 35685717227540350 62564047943438134))) (.seq (.seq (.w4 128852719171473410 230146770929651718 33847608896198294 144187466109751046) (.w4 128288454898423070 171212375275675194 35685717227278330 247350540497915702)) (.seq (.w4 108831498209533678 135322889754577878 13440818966761122 275217937580625410) (.w4 8658699266490382 65379587945468438 159812286521613194 35683187576740470)))) (.seq (.seq (.seq (.w4 144327881523269430 165019732511756878 170227182887309978 171071625015005930) (.w4 143912845883544310 241052065482611574 295063052944609813 95357995761861138)) (.seq (.w4 283940114262199786 272261720110994006 171212366685606626 204319490827554810) (.w4 162905246997349741 172619697643558282 86345878822915242 139549618782543454))) (.seq (.seq (.w4 126173540088090274 170231220002297518 247350527509204582 241016730648514126) (.w4 230181034994114646 272265173244776894 101825847277720298 114635788989962366)) (.seq (.w4 164738261896070978 127163550423028306 240450130106322882 131802725873950758) (.seq (.w4 171212362352759374 241016881081421818 143486746527993342 68612152104394298) (.w4 164738339188968270 287176436404392594 172619697611185902 104500237467323550)))))) (.seq (.seq (.seq (.seq (.w4 291260190119498390 65376061851373550 165019732509399670 131801068238051919) (.w4 492647786158670 164031134184836990 171070370771702426 128852719128351478)) (.seq (.w4 230185050864422338 272265173244776894 262095726982533866 87611111675598078) (.w4 13167302552915666 298299912062304638 44406553817061890 291826520287420046))) (.seq (.seq (.w4 71426369327140866 159669788162328410 143488601888330166 167271532325442126) (.w4 129694794735885882 170790162810871894 278597406738423778 126037776075001422)) (.seq (.w4 37374842131355311 105627880968885698 304489436640649734 109424426069859310) (.w4 191194049143573494 65093079215971934 112241580893996870 74241277886664286)))) (.seq (.seq (.seq (.w4 133491537330905542 13440831728193186 165019732511755778 170230300936180378) (.w4 128145875019043562 126034353124219766 106476798472557166 295342453435564363)) (.seq (.w4 306456961112940770 86908077101487842 33714129871638046 66078421952564414) (.w4 65517701278143802 74242450448649326 66506780524749254 165019732511756878))) (.seq (.seq (.w4 170367924670632606 247350046486241250 166003713778327278 304239620058188686) (.w4 4298873624526989 25263407806743054 163044382627242503 921036654051466)) (.seq (.w4 31278935801529166 18929555137036294 299560003977152094 278314518715633202) (.seq (.w4 66785721458821174 167416594944691326 126035641475732042 267900833602538382) (.w4 204280818965876386 170230880825052610 272261896210026490 247347216236221162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 4964246801030894 18507110922520230 73963900494610502 106472310335407934) (.w4 247351163199619790 267900833600310862 204280818965876386 170230880825052610)) (.seq (.w4 171212362491564026 106511858352332346 33707412294931829 302378894193794654) (.w4 12314794538893634 211125579618658 275218079140218338 267900833602539390))) (.seq (.seq (.w4 272257025841499810 170648162601865958 143912845883544318 130256477774879606) (.w4 126039309481479618 278449250644629166 126875874420916294 31737783251803883)) (.seq (.w4 8515608281022786 278457468248327130 170649399647342594 247350527548003070) (.w4 162487664568634958 52147498048623158 278593880703697226 141936770160565575)))) (.seq (.seq (.seq (.w4 208088723804594370 215400716714052198 167412291286277446 171212366681281098) (.w4 104082727890262902 139546225759950510 131809421736347082 33707256845672174)) (.seq (.w4 302519631682149982 269161093004331766 4855595819663366 158404885868647774) (.w4 170366752136564798 247350527548003058 241016730648514126 164175273256230998))) (.seq (.seq (.w4 287175199372414846 65657548625387246 272540798411677158 129694713126654538) (.w4 13448475953832022 52147498164096674 287181079144894042 241016881110522742)) (.seq (.w4 109285836002727599 290413802294155894 165019732509401134 107461960909524558) (.seq (.w4 289892543655250054 272541485649823797 122482257190917082 237501059435008818) (.w4 118856564957060526 65381271489285306 143489143126038978 76781145480303578)))))) (.seq (.seq (.seq (.seq (.w4 164880201880898542 167271540912886422 170371231698064026 130256499111043042) (.w4 204324537379130818 162907974263445793 230177753582600274 159668675681394606)) (.seq (.w4 238346167256027574 165019732509396974 170367924575477306 287180069975821922) (.w4 135327983603879930 278594039450113710 260719277992549058 52147571164905994))) (.seq (.seq (.w4 128003763007984918 74945957552525182 114632997331999362 287179889582214186) (.w4 128849562314018406 104503819374890434 77342605082828886 267334774253096758)) (.seq (.w4 122659268893383431 106329163230416174 188385338170870962 165019732437437566) (.seq (.w4 128849128557843098 291259421279981174 18366884491861471 24422844270053082) (.w4 32307463662275382 129557166777500630 128852719128351490 241016228206284550))))) (.seq (.seq (.seq (.w4 212024941197592726 176277078108607050 243407481220828006 165022863542915738) (.w4 278594116708012702 287741520003440610 130256499240798970 137011224392699330)) (.seq (.w4 102674468347911918 269059920849209154 99292361847413813 102673244308311578) (.w4 137016103430981442 123927860538053270 203409014680918722 52994688785383774))) (.seq (.seq (.w4 170367924597758434 243441059336622846 164874201686546173 61714029918265070) (.w4 146303776873585942 243410444802661854 118016731389166522 170371038424407046)) (.seq (.w4 287180069975823102 204284593970679802 65095063613541950 90852884206521522) (.seq (.w4 128853672707429690 86063583439953326 129697814046640974 104505099399400986) (.w4 165019822706070090 243444452421997166 0 0))))))))
def a5 : List (Nat × Nat) := [(1712,9371959412623731220591),(1955,2555865894243086143951653380145186),(1683,5192886186003205800266894616453265),(2161,42539859917371390572003912513307361311),(2177,107765011969961231021469438582687281806261374947541003),(6,1066702211053812169782454788244396446770997395162918928395),(1978,13154908687738743429112756911674564311449990184971),(2047,42373889006626732861885217174535168145),(2059,631417429713856627704968904734),(1270,5192853998655563807126128627441809),(1451,8301962684654236622959),(1899,68009678312682008722923550),(1911,1739658228134029710526356207163130009117376523),(1729,23295369908743890223746261850360226753239753826415)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 86909352803506881 106334629816148054 275923274266515410 130257658784975230) (.w4 65096154528550426 65235448734223538 115196741707828406 86912913225489894)) (.seq (.w4 241016730747866010 167697605966106210 160343403255894610 270009782885487114) (.w4 10626863918417374 11892689280892942 141934742708617538 128290439175015158))) (.seq (.seq (.w4 129694790400678478 287180069976084066 241016730648514554 267331247942869078) (.w4 204284594078817142 122802745633906414 65237622138670258 273529882170559438)) (.seq (.w4 143489211718897666 164883169854693694 167553015889597078 129694790535942814) (.w4 123923750260248162 12745631228304066 247347216159018758 139542811238665806)))) (.seq (.seq (.seq (.w4 299462954988281318 122515146957591893 304351993518954378 103795991553969566) (.w4 65234933322156922 189931023816264882 167412274057643878 167693830687625802)) (.seq (.w4 278594249924222946 104501418477555318 295164887659651158 18507063721136670) (.w4 11865344451215578 198797666109685766 24426164195891682 128285409903838138))) (.seq (.seq (.w4 291260190122384954 143909306830098018 267331247942867650 204284594078817142) (.w4 278598076749252042 234264572810076130 170367606738063802 43282762919091531)) (.seq (.w4 230182370591440902 129974671960512994 141941808056175514 139542299937153342) (.seq (.w4 167556138189266406 170790162810609210 247350527656006402 204284594183278158) (.w4 61719347086204654 230176293208785034 278590938602734286 171212375275934438)))))) (.seq (.seq (.seq (.seq (.w4 170371038472503702 162487350095745618 492583405950802 10174694857441614) (.w4 179792280994382018 278590006385515694 164176199739212182 36521380424522262)) (.seq (.w4 7676603543526022 170230494207089038 171071625015004774 272263360648254210) (.w4 269305030264820458 301675205605564386 41172581067594198 4861278061396302))) (.seq (.seq (.w4 160237806142038198 269305442623623622 167553015889597078 170227182887309982) (.w4 170790162810867302 130256937344373506 14293743727349186 128852719243300514)) (.seq (.w4 166008369593126662 246787649626672702 144193904120504042 245803785216003614) (.w4 122654707630545030 191197145869127054 167411187477451322 272261788830601802)))) (.seq (.seq (.seq (.w4 129552816002110182 143912845883544306 131801093899357814 135323027326573998) (.w4 291259408434271918 278598076746894318 8240312618818242 52430635236786818)) (.seq (.w4 129694790535942734 210094649782640726 144188990852371785 198095529160150934) (.w4 138278449957247638 1621352420147930 258323911299241658 10626284026658970))) (.seq (.seq (.w4 633320846853794 52567069004726278 267899729953102222 164878226160817398) (.w4 170227109772726934 171212366685998694 241016730648514554 219202570386342294)) (.seq (.w4 204284594207788706 165023469136059962 137016833445663342 191159871020146150) (.seq (.w4 287600783448412978 256216929117478898 127022762302052750 269305365218659214) (.w4 165019732511756910 129554057342554782 287180069975823090 241016730648514554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 267334881381130326 204284594078817142 82968229633564398 138279850328265938) (.w4 5002260553470670 228495659614013846 139549618665234470 86063068001406138)) (.seq (.w4 65379588029482842 159812286521609038 269305562892540534 267334881381128278) (.w4 130256327381815046 164877899881192130 167271540912886422 170367924575477306))) (.seq (.seq (.w4 170648158419488358 278594250070889218 104643719352720067 130396781309789358) (.w4 271977191387759942 238346901789017342 165019732509396974 291260190217278106)) (.seq (.w4 171212375275933282 14429425948762082 261041358639271922 144330694612162369) (.w4 64248576901189594 62742237456306846 242143249108766657 71685403515090)))) (.seq (.seq (.seq (.w4 272261784545723726 170790162810867298 143626998738129666 258294869896141506) (.w4 211108424652174 209489102397054470 192880747167683978 115619529722234614)) (.seq (.w4 166567887738046270 246088786351558654 171914233023106158 164881468965328186) (.w4 167693830687363734 170648158269018854 125612600120644350 287180044300523606))) (.seq (.seq (.w4 241017331836064338 139543859204788846 258291867725799150 211108424652174) (.w4 170652513458003462 143626998630126334 52006335465069250 61714845940686818)) (.seq (.w4 44262191507118614 171212375275934286 165019904408098902 351905078935962) (.seq (.w4 244109420728746030 79172879601831874 261842236788115698 170649399552184910) (.w4 143909306830099198 219202471488986862 14430628564246074 4542468125691406)))))) (.seq (.seq (.seq (.seq (.w4 10486401264459782 8240313516753034 187536570963920106 264943456712596694) (.w4 86063068001411530 65094457840174938 115197123940518734 164876606969154742)) (.seq (.w4 291261349758309014 125894075097354994 170371038472506866 143623047254450146) (.w4 261001587172252354 193974835535613822 43001184803161786 43137640101517846))) (.seq (.seq (.w4 70392407720170 164874115789823250 129694790440784538 170790162810871894) (.w4 272263360768971522 14430628673032938 168295353813110770 20342487679835593)) (.seq (.w4 175856815464842574 164875318383153778 171075305651507942 171212641563646038) (.seq (.w4 130399169214481890 168259649654295638 170644645118546514 278594250027896818) (.w4 45110764292906978 47925510924471754 159948162187461814 170230017525093770))))) (.seq (.seq (.seq (.w4 219203858917428838 52991923068931646 111116226523365394 165019839973625690) (.w4 241017331981549978 230181232673492986 258226870799375930 161500032481955841)) (.seq (.w4 52010686141895154 258187881080361514 192880747174498930 261564842017230458) (.w4 230184127341466286 170367920375665234 143912845883023446 139548574969561498))) (.seq (.seq (.w4 74668780851928814 91833691732123098 142782466421098914 164735182214202314) (.w4 130401784978939990 118016800232479603 42155273891680258 47503083634232954)) (.seq (.w4 269446253049877862 44269785091474790 70375187349518 166005702478467078) (.seq (.w4 4996350492744978 143485814354149514 160093783073953118 167411501101814206) (.w4 243110474 0 0 0))))))))
def a6 : List (Nat × Nat) := [(1911,14251280172206531573276566028377393484765669212171),(1874,2312469541384137797976309425766431),(259,47135167462157063976863540182194352197503526486028),(1492,699654776992167149549602447678530243362827),(1712,1013423179278999663),(445,5665069887700946641954743789747101739475017825),(1748,2297249005769351819799390340302904910724300811),(1854,2019403420030578012358831010054588710792985270201614300368112317344579474626447094951692917129222)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167693830687628537 170367924575477306 287180069976085234 14429425931980794) (.w4 261041358639271922 49329939220596061 272263030074184170 22032586552745710)) (.seq (.w4 227643048483689462 47781848322998286 165021394667115086 125615387609335242) (.w4 175751137895191298 70688987880621 179792280980888086 125894891241149006))) (.seq (.seq (.w4 8238505489143894 14429426033826190 288481866067809026 10066696874296937) (.w4 234961561119293978 70375226803822 8241945608781966 170790162807984718)) (.seq (.w4 52289012977307130 125615387609335242 170371038427808154 248059059687038983) (.w4 141937938288413390 6974453517721070 64534411212161234 64809675905241050)))) (.seq (.seq (.seq (.w4 22026093411501602 351845891900026 227648374239723526 288449473383831994) (.w4 164877946934726654 291260190122250978 52148275488953078 171210988061661582)) (.seq (.w4 52288381571636794 261003034465865282 143627827412799482 287180052861361902) (.w4 261003034580948326 143911437108576666 141903936242130670 142778231585308902))) (.seq (.seq (.w4 123357179510587450 144189935706636298 45107737503799738 144331656694793450) (.w4 235244307414849934 125614897782136058 170089563445334606 170653093224321766)) (.seq (.w4 287180069975823102 278597213464629242 234687280427474171 1618728085557186) (.seq (.w4 9538888548160078 18937539671297985 114319388516483598 235107770639388066) (.w4 125326817228824158 103797585055121678 230181142280473466 175434250774452202)))))) (.seq (.seq (.seq (.seq (.w4 164875563237183494 167553015889597078 170367924670632606 171212366647725670) (.w4 144188982097677894 44970006345876738 78333883785302 494082302346386)) (.seq (.w4 287180035671000222 278594250027896818 103378860184994063 189510542176490810) (.w4 165019732511756878 112242104931914394 291258884390851182 137015669544754451))) (.seq (.seq (.w4 142783870653891550 273531299526675922 165440742239174734 131809546400371298) (.w4 9824941830508102 253116422206328629 165441949248069322 278594116913009250)) (.seq (.w4 34838216214158942 142782204409086870 61152149417860846 204005863493803598) (.w4 126875870331474354 142782578016329370 129693574922571210 5849107788140530)))) (.seq (.seq (.seq (.w4 223950249700820546 11470451051793974 141939471587934426 273525935075695806) (.w4 191200079232830286 113793773624429770 163050300881176130 268180268521951774)) (.seq (.w4 165019732511756686 129694790535942814 170790162810867298 44266868682461954) (.w4 166001244186414198 71741119859606 52847538912298130 48062219531780110))) (.seq (.seq (.w4 41447201068090422 143631370905786754 139543871980640962 261001694663082254) (.w4 118012714405437166 20621944052321626 65233859632242270 144330059047836946)) (.seq (.w4 198797777685516858 146301453278843338 21462757014438458 41591353142607886) (.seq (.w4 44972639197925358 167411165892510978 170367920375665226 170790162810871894) (.w4 143626998738129666 278597823338977986 118010370665252075 113790590916299510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144334693231828470 170227182887309978 143908035481509858 44265782160461810) (.w4 131809546409544102 160234516277304570 191194861022124419 63263564976820186)) (.seq (.w4 303226896690908794 164738339197486534 170652513401246290 143626998738129662) (.w4 112241331836230338 131809546409544102 12145621237964026 1624736737986054))) (.seq (.seq (.w4 67628544312542218 243131765905886738 278594116740387406 43278089994667019) (.w4 11901558388360890 167552161044829890 171071624902155834 278594249962885878)) (.seq (.w4 63266823744882118 141938114258207638 204987998107146042 107743053552619062) (.w4 65093714807818774 114355044252060494 167410715109035210 167693761968149066)))) (.seq (.seq (.seq (.w4 171071624864403046 143631370906833654 104361913570630338 131809546409544102) (.w4 205023311413320954 8240842023181337 1760535263772974 47921731112861702)) (.seq (.w4 175855848944895310 204988131192673642 171071624899790278 143626998630126326) (.w4 261001694509079234 291259657428999918 170371038482340238 164176599328071650))) (.seq (.seq (.w4 125898185375158794 129971991820408575 228628099234727110 1900280403134066) (.w4 207101134776238086 170230300936049230 170790162923196006 30227217740010242)) (.seq (.w4 8096586905489345 101826199225696474 113793773487857110 230182417959423410) (.seq (.w4 167411500939680130 272261788830601802 129552816110899946 104361913570627578) (.w4 112242117903716002 229798022806441966 21329355276230237 357669977004170)))))) (.seq (.seq (.seq (.seq (.w4 231727291815890202 8092656963620802 165019753984229594 170227182887309922) (.w4 127024085262475234 61720906101262950 81561276698533470 190917148286717458)) (.seq (.w4 165582691053277774 158121426727411258 228637213185973083 211413363000946) (.w4 261701361755291946 128003763001300398 26110405552970586 170793250889469890))) (.seq (.seq (.w4 204988028114768642 44266765734449694 171070808924426226 215400716803707634) (.w4 291264197290953622 144331321701241494 287176436533888462 183458867926899074)) (.seq (.w4 65091395737947698 189925242789495082 273530479148074854 246364871142867482) (.seq (.w4 158126791034083010 272261788830601806 170648158269018854 143626998630126334) (.w4 112239497847839426 84516626344775194 144332867816589602 104365611710219726))))) (.seq (.seq (.seq (.w4 167416131076558498 205024363680305134 141937358428506705 10772158267067954) (.w4 162907823967633418 204988616557273514 144332867816589926 165443929144493514)) (.seq (.w4 272261724405830294 143912845882757862 44265782160461810 131809546413214614) (.w4 180749132287646970 140393991988907134 10772158114628554 354199592307426))) (.seq (.seq (.w4 63403735433154558 162907824043394842 52147644141739270 129694790535939534) (.w4 287180065680723554 125897038599098362 131809546376774890 233171723912420602)) (.seq (.w4 66642634638302733 165440819571269214 136975117486068322 224976629882095490) (.seq (.w4 47359421149679226 211426252226562 98729704116781338 164037778455990210) (.w4 269903293541977690 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1914,20462662182591106511597976908182785575554386231300),(2049,2497883569703293205247110218898861549649371153),(1854,7600959359115363328017),(1248,691496310051852992991305310109226255081483),(1860,42540427859502916334882445305182298252),(314,62267059069873060678205469),(258,1476233984623391411054317026858614894678004058661495767848051791724555),(1471,200104476958359349067209307767022580498443),(1632,5131959721471773017362384585728012),(1656,34231779280650780669918832397249650693),(548,42374030933970613347476452623103008797),(1917,875363110541908125489519185994027834000662640819993657731847392360359813300824499071667740168459719285570629073038016150956419315556915691882381430447010791429)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165019732511759861 170089563447825050 170648162601865958 143912845883151102) (.w4 44265782160461810 160234516165497454 144192671563319718 131809546413218178)) (.seq (.w4 261391816194465018 233136053997995758 287180065680727610 144192912085291002) (.w4 175823423274424706 52004407016234498 171071624902286906 66642634814692615))) (.seq (.seq (.w4 141942104393320898 127861049701896154 227647841939162718 76074663084082) (.w4 634776893327026 165441949295514502 171212366798328418 230180541167373986)) (.seq (.w4 261424289267654202 163190102271528962 143629721521167850 171074919117691586) (.w4 58379637334676210 8241507572188357 212422852018478 167549438073044994)))) (.seq (.seq (.seq (.w4 125894895435980346 116885192240825987 117592642135857898 65093087766979018) (.w4 114352711937363162 164879750978144062 167271540912886422 143908039923143326)) (.seq (.w4 144053707863691886 88741043559833326 115760172843207930 114493449383642950) (.w4 191197145869130274 47502821651713134 63406595882550914 167409022784046874))) (.seq (.seq (.w4 167693822097691210 166005088206786146 131809546413214614 170371038482734330) (.w4 144192671676829702 241017331863853442 58379375450591226 216030457169221)) (.seq (.w4 8235499142454726 244115493726654402 144328074723657162 144192671647735046) (.seq (.w4 272261702911203714 170653093224321762 287180069975823102 125897038599098362) (.w4 44270442218589858 137016146328328579 141936409427122054 139549618645831686)))))) (.seq (.seq (.seq (.seq (.w4 292947034132387986 291260190122250910 131804499852332642 292670687437200634) (.w4 230180554061972714 287180044300521918 86069476241510386 167271613979364174)) (.seq (.w4 128289494223883450 165019732509399426 187257308033226631 192321959069159362) (.w4 52148232613597054 129557746586686110 143909306830361330 261001694616293362))) (.seq (.seq (.w4 159814442662567662 86069738168720954 167271613979364174 128289494223883450) (.w4 187291448631431758 10066696938786137 162903894147406202 144191271505043634)) (.seq (.w4 121107879594628998 238347219495618370 128287093548849550 164738261888078270) (.w4 272261784537731666 171071616312349410 143626998738129654 44265782195460802)))) (.seq (.seq (.seq (.w4 122514283668478339 129972919613984150 129557360074887830 130400638360163070) (.w4 140391818782870899 242423843536573290 128424244601097466 165015549102196038)) (.seq (.w4 163330844100333554 221738859128131194 158407067718976714 202281422444371514) (.w4 120123730618941602 177685475173403854 47781826967700654 121111074803090610))) (.seq (.seq (.w4 235105137738456702 122662009077964138 103797164080040950 84516231233211258) (.w4 114773412531734342 130399079196069042 165019732511756878 129552815999619738)) (.seq (.w4 104361913646124538 112527587079686586 291260610873073246 2886469529440706) (.seq (.w4 158405242455398798 143911437108582786 170227199972941550 33285241816326114) (.w4 174870613644345506 116887906582728234 128431460165685246 71567124042515379))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133495346795584794 33288378142365386 167271549503213122 33327947896525470) (.w4 55945009221010969 170227182754661950 116884492161287743 67908235979101622)) (.seq (.w4 80434290011080650 115341022646178666 120401937100115966 125894788056156486) (.w4 55521791961927330 170650090884105806 129979572517933042 75368662735621746))) (.seq (.seq (.w4 269164851096128918 95916929921653474 268746615669197458 117594257015769986) (.w4 78885838555253706 120825154601682966 103374852835052762 65515880060094674)) (.seq (.w4 114773412565944122 189931023816264882 165019732511756878 129552815999619738) (.w4 125330575388119798 131803331559101038 2752728396668154 163330844112130030)))) (.seq (.seq (.seq (.w4 2893341375140378 170226826310130062 42581399053731018 211884255166005258) (.w4 121109975335895042 229761305005331186 171074919117685994 277186813756284898)) (.seq (.w4 144327890114252670 103661541914119602 103797164268132890 65233812362300282) (.w4 165019736757439666 170793830710186650 143489224643780578 35114348127559406))) (.seq (.seq (.w4 91272442482069418 274510655099570350 72134441864595278 65095007560992730) (.w4 191196274113185342 164879007939107778 165301216075911830 171070370734084766)) (.seq (.w4 143626998738129666 291259417024207554 42539623028035234 114352870808948126) (.seq (.w4 158966817882965566 261001694473423766 143481953384860798 269446897328005206) (.w4 158405242416201810 55526129906160358 43141926434178638 211884255374809414)))))) (.seq (.seq (.seq (.seq (.w4 121109975335895042 229761305005331186 171074919117685994 33851722172964834) (.w4 123362844686222986 116325330416899406 102951467805379770 56792853116160870)) (.seq (.w4 121110494983030450 167415465265664542 129694790438556234 143909302534999650) (.w4 104358198607155186 112527587079686586 2889497233006174 170371038415886734))) (.seq (.seq (.w4 291264734253096930 97889518355647859 123360310551318490 56831649617743878) (.w4 160378212796138569 212568713138666 141942138687921490 86068149107231618)) (.seq (.w4 103374852835052362 114773412565944134 144332412595932362 52144826604130174) (.w4 112523317879837194 273528374629697978 230176250254528494 44268951769386474)))) (.seq (.seq (.seq (.w4 165019732511756878 170089563447825050 129557746586686186 143912845883413234) (.w4 131804499917475826 237882891793014010 75929865746058306 144328358203164774)) (.seq (.w4 129268974388187006 167693761968149086 12881661452689378 44262384749840834) (.w4 261001694616293362 191163955545841390 143485054333164374 275214222330761658))) (.seq (.seq (.w4 165019732511756158 287180040005554846 131803340185865830 124064071199038714) (.w4 14570687380398166 143623957645823798 193275271262444226 211880295313113690)) (.seq (.w4 17662556952921450 125186483393467590 277890072802172510 217794336400020482) (.seq (.w4 72840070606160338 84515286343027530 65517585188065194 91129514522249018) (.w4 127581331451087414 114493462314290366 235424468578672090 0))))))))
def a8 : List (Nat × Nat) := [(1857,2497883569371209320238393079600450394518716420),(1328,23386869885351434522073594371850063911821981655160),(403,3384085410744095751791264857059144562290574991763186343965),(314,7600959359115363352605),(1690,7600959359115363967005),(1749,77076621959791725250986013),(1672,1598529627417834255284386308039464357573957973660449382185353287263243830724562394476576429252549822856754255109104536025788902940293324874176462864)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165160508596099617 165301216075911830 287180040005554846 131803340176166906) (.w4 98032549189848694 235422510113820634 129976239650311573 114634440428033566)) (.seq (.w4 159668675765801494 164878346549399998 167271540912886422 170227182887309978) (.w4 171070370734084842 87894953349419766 130259806358146722 142781173652458950))) (.seq (.seq (.w4 44262333204857246 268922657987170290 304351924652412081 268882156440325230) (.w4 167693753378085718 287180065793052262 126179123450155002 12881661344809362)) (.seq (.w4 143623957647396826 237959169338448578 85784745619299269 105063668457868466) (.w4 65374549824440610 279436587450173246 67627346079588262 237921128602341246)))) (.seq (.seq (.seq (.w4 12877924841230298 261001694433054210 164738339137589838 287179958301561426) (.w4 278597213464633430 166567913633914107 285065773449938978 165158090523350578)) (.seq (.w4 126039309377802846 273532347591591147 86348820704068638 210197557162348062) (.w4 129694794735885882 143909306829971542 287176440699356614 241017331955599110))) (.seq (.seq (.w4 166987264611950318 167166000681915022 237921807313864737 223987614728131214) (.w4 65374820430582830 165164142301480766 44266297449452126 287179249526706046)) (.seq (.w4 278597213573943046 65094376421362187 166846528044474426 165441957803004542) (.seq (.w4 251682673112588374 165301228877712374 237883845133669018 73822359748283954) (.w4 128002822346180410 165441957747034634 287179249526706046 261006174168752186)))))) (.seq (.seq (.seq (.seq (.w4 67633225016384194 65094376232132338 139548575106141362 278598622214555086) (.w4 25692126341598718 208083540031507946 178245474392804934 640265862841694)) (.seq (.w4 37789181707091974 230181382772556846 262972977158623978 143909276765724094) (.w4 170648587777935110 52010810820988478 80545535064475702 86487471066122442))) (.seq (.seq (.w4 268465106435507118 131805685220706154 144158300143292378 143908005395373318) (.w4 44301039581990898 291264738575977345 159949751226143486 143626964169858354)) (.seq (.w4 131808833356238398 171212362366128870 261001802019571142 103802661767290606) (.w4 25684666959044339 112524022388818878 259774721152584822 95357995865018305)))) (.seq (.seq (.seq (.w4 144190506920777498 59744539294106946 211125588924742 37648431369355266) (.w4 166850427925103650 66219464538136306 115195625031010358 163331075922529462)) (.seq (.w4 29210993976607978 163186193879207634 230180077312741926 170648596393434558) (.w4 170371038316794626 143626964169859042 291264734161869506 138278462997700339))) (.seq (.seq (.w4 144048609839881034 48348767006953474 640265862840838 38210230236151822) (.w4 37226214608929850 52288235543400034 259731926117323298 262972985748423658)) (.seq (.w4 170230167850389054 52007726933938170 63270265055157818 278597213464629210) (.seq (.w4 56648562584690774 54823180968985942 56119964746321514 214836766222520257) (.w4 278594975808950274 199393738715630178 245802243336379689 144050903268530122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 259739541108491834 129557746498732862 52288235543139070 166005702388948438) (.w4 167693826392396370 163471791996997330 262972972863525410 170227217116241342)) (.seq (.w4 143626964169854970 272260586245003970 287183347011225030 164879080862980634) (.w4 141092353794280311 52288235468032886 76494675626758150 191200736372131962))) (.seq (.seq (.w4 167412269811569262 278597823342252702 261421231304509955 208084708142159342) (.w4 143909276851182542 128287428417488646 44263527331733230 138277221641524719)) (.seq (.w4 103274634087301966 127862647614412369 103238964495060826 2463037047373830) (.w4 234404315097137882 65937766080122034 163186468599170874 267895739886542130)))) (.seq (.seq (.seq (.w4 76635584770674650 290274920242284666 128288055599239978 165019732511756910) (.w4 170367924670632606 170790150038294118 241017331956650754 139542806937800454)) (.seq (.w4 278598622214555086 98588949462818875 131808889281777626 43989010189327802) (.w4 159814987968223630 126039279325878902 167553015889597006 171071624902417978))) (.seq (.seq (.w4 241017331956650754 139542806937800454 278598622214555086 141936632707981371) (.w4 220609979452951374 165440832655401270 167271558092755606 278594250070892090)) (.seq (.w4 175572394215901699 73819430488708670 93522927963408198 97188124224983630) (.seq (.w4 60729666200636030 12174143007948998 47788260709570354 1618483265601674) (.w4 230176426347928086 164877989857795518 170649403847286330 143909306830099198)))))) (.seq (.seq (.seq (.seq (.w4 278594039398469618 277467757420648243 167553015889597006 277501790631301790) (.w4 115201113999214493 86768460669328438 117169358914163498 257340483999698942)) (.seq (.w4 214837680902833470 204706896628879362 211181399115090 208932977146665358) (.w4 77619102216687266 273527176495042050 93949517167271326 165582703937653450))) (.seq (.seq (.w4 170367924670632602 171212362352762966 166005702389207034 290275250967482350) (.w4 144327881347501950 241017332065701638 165023207251841790 93982575458718282)) (.seq (.w4 118715758859066169 124488851939591998 242140195321875574 241998474151920846) (.seq (.w4 299566768424550650 272261784394603966 129557746624565990 143909306830099186) (.w4 143486935470248746 52004097657604610 241017332065701638 164738266236523262))))) (.seq (.seq (.seq (.w4 141934858821636758 144335152806038126 106757374855847662 261879311100480978) (.w4 260018009679533793 198518269744585254 214702479605963518 81138402699187774)) (.seq (.w4 66219168047237142 73959974716378330 114773412565944134 245805808147434698) (.w4 164738279007523414 167693822097953362 172619595462544998 77900229273916210))) (.seq (.seq (.w4 214698094581685331 82263688502778950 115195625031010358 77903235807382710) (.w4 270294199858404423 100280960344202318 303643336690958350 32864202899005546)) (.seq (.w4 167134114760034358 254670899888066142 62424860830011390 131803035353026562) (.seq (.w4 172617396490672862 90146740165350714 165019732511756886 170089563447824986) (.w4 171071624864407638 143626998630126326 90185510806559426 0))))))))
def a9 : List (Nat × Nat) := [(1672,12806722123650598132082298424887936304922410178494647484219408),(1854,927851484267012125),(1187,124528104100323638400671772),(536,162608787807342140717162638),(314,304929724842933613784241539598097313955844),(1845,22016511329667526553936074674475721914680581693451),(1403,37636165123797760657846518416465034167716778606596),(2062,76775423549606933736611951),(1860,5131959722984886016102087926112401),(1812,1569464024650447692895097457774676868031547658295816904849),(640,23203947960242216867077350140284283203834788511775)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 52288235432512001 290275251150983174 44129179511398126 171074725993062722) (.w4 202559298128253698 268042524518975194 63266721707394278 273524337282422399)) (.seq (.w4 112526371663420127 21326580799838942 352189618000414 231732282757946674) (.w4 93946605140383250 170089563447824978 170653093224321766 135323486817161982))) (.seq (.seq (.w4 52288235432516858 143623025684848610 90146718569142978 278598716697022470) (.w4 235069658009375342 114497980574141306 93946673870343130 166003052295296314)) (.seq (.w4 165019732511756878 261001801922187930 52288235655334310 93985960004489222) (.w4 272264241144209533 103801072501430207 200484046178814842 291260190119760462)))) (.seq (.seq (.seq (.w4 187535613273742651 86063068113082138 65234933330413858 164738261780729034) (.w4 65656805556458066 72975173067809266 37225858210533210 55806488040774950)) (.seq (.w4 165441957886756374 44267139360035582 37654238255583214 35684613372314958) (.w4 171215330299417026 63268027377455846 13723492358623226 278594241341099994))) (.seq (.seq (.w4 127163070499030551 177682760643974510 291261422670385150 172904205733269374) (.w4 164738266123670842 143483220301648534 37654238372630278 159955815590069426)) (.seq (.w4 170649399643282738 272261062886365118 241017331835405766 186547920920315438) (.seq (.w4 137011967184016130 278594215711150846 4293277481076271 61574349931743082) (.w4 47782278068244990 12455269867651210 8659755901590494 261001801925334654)))))) (.seq (.seq (.seq (.seq (.w4 159953354788111350 93946295963557170 170649399553232878 290275250896312254) (.w4 143625357926139654 52010810695555778 251049258994044934 195133968572685485)) (.seq (.w4 11188782840222118 262405053481030838 230183822492244294 143484736391683518) (.w4 63261919808264126 290275250967482330 170367924575477306 143909306830361330))) (.seq (.seq (.w4 144327881523269618 276733946189913838 72976719321043578 185003330450817982) (.w4 197533412199563334 129553906918952922 170369754121834366 143909276855764202)) (.seq (.w4 272258258373251826 246049961084915462 144189952962528486 129552816041302978) (.w4 114634101136363506 291258880094308162 143489357908475974 261001801919699394)))) (.seq (.seq (.seq (.w4 171913970970462562 167412269928223402 267900833552076670 171212362366128870) (.w4 272265173245560262 73226167933539050 245380902818482218 65234083012088406)) (.seq (.w4 164738360618453858 170230167677244054 52007726933938170 290278150120087098) (.w4 135323499701277266 287182200380005626 144191709540686655 25684667013729842))) (.seq (.seq (.w4 273527489901435054 128001834465822406 245380168364135918 143630632165249566) (.w4 139549184847190722 232010128377185742 93663055777043026 168116176238479166)) (.seq (.w4 230181271222165562 170648596393434558 278594262736769794 245419759359041082) (.seq (.w4 245237141643139649 142785983944133026 62700455939215362 267895160080109178) (.w4 170230300933557922 143909306829966946 261001801990475762 144327890018698694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165021785483840622 291264734306570986 102529251096726746 114632769551797054) (.w4 65656484397254466 290276200231406446 142746140562625098 55947551843228074)) (.seq (.w4 199074901860097538 48204056493490186 144048893347824806 250024127540301398) (.w4 213714057413201062 86913943994042210 170648158269021754 143909306830099198))) (.seq (.seq (.w4 261001801990475762 144327890018698694 232010128377189030 278598622238806610) (.w4 71005187524599894 171913975265561786 167412269928223402 142781165051484091)) (.seq (.w4 126171572788989750 65379085371640686 290276200231406438 167411646936321918) (.w4 241017332090081866 129133256728878830 86768447782982570 175011424210061198)))) (.seq (.seq (.seq (.w4 13581629459599158 165441949238624678 111961798147641946 170367765719355374) (.w4 101269511565942754 65374876287698838 102388509304490854 167412269814453014)) (.seq (.w4 71848684848974939 133497885103294454 13722362656265070 104358877204385754) (.w4 72131190553644530 65093255282100330 102671122448189250 168118010254135278))) (.seq (.seq (.w4 167412291286536870 170367774246900298 143631495422222306 182858308980383470) (.w4 128425146474760114 71710965957962 139542811267373962 280005520289503630)) (.seq (.w4 65095965448277178 102671122477549378 191197124387868242 165019732511756886) (.seq (.w4 170371038424535642 287180065680728150 144331420469366778 15555446223736582) (.w4 14992616299106102 129029594561974258 129692780393338433 213994613140129715)))))) (.seq (.seq (.seq (.seq (.w4 128425146474760098 65661930423387466 102252809750120470 171634244215704398) (.w4 107173712787609726 167412291286534202 167271549503083082 170371038424535706)) (.seq (.w4 171071625015004774 167974042924290818 129556823173959686 167829912402067898) (.w4 67628621663374930 241017331835408182 17210281041141486 163471568444523010))) (.seq (.seq (.w4 278598167007665494 242843131274627931 24422788364572098 163045817121674691) (.w4 208364971956048418 185669369512533562 209066975618598226 138280563265438222)) (.seq (.w4 305613644366022478 144050319060042686 123646230923382366 245803772425606722) (.seq (.w4 110556570749701014 167831449943477190 165157506446722506 165301216075911758) (.w4 170367924670632606 171071625015004774 126175550182068994 261001801900429990))))) (.seq (.seq (.seq (.w4 13726086279794274 241017331836587730 167868575734111982 65374816115956341) (.w4 167831759366588218 291261268153930318 137011795595169542 278597213464625542)) (.seq (.w4 59885262814154322 170649116098894178 29071621152674558 163188237252791850) (.w4 102289471803561762 76078924371045 158686408092616042 24842282250865498))) (.seq (.seq (.w4 69737016894229990 144189458927786990 128285405416066630 223850644079839106) (.w4 71427047812045430 101825559308339254 115197123986523966 164879007908695222)) (.seq (.w4 272261707225961054 143912970545599206 125612059038387974 133489926591939002) (.seq (.w4 173044097198129578 278594215563825970 259453509024910931 51445588591320271) (.w4 48765550452605534 6037801993586 0 0))))))))
def a10 : List (Nat × Nat) := [(1439,190085827593809551653304198041195224136358467469819936),(1719,6085148776901651341279286945677324),(1519,2981831158845334123306807231881248),(1870,321265438978023993231273102878648973754444),(1025,1144027568472744047),(790,5172596343016699201764603250614305),(1193,5172603779422532770673371892572193),(492,4543576698326512745950745983574050),(2172,1084509830731344728346308583465),(916,510091749560899843379895853089),(1843,495500975775580119584132900370320579657740),(1405,579707970260549669983816746514696541779446723260135000609818864091144)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 158404885868778997 170230494307094930 52151586975845990 303930273841127394) (.w4 141096232033521666 17381605960647698 1479588333032510 633342320116882)) (.seq (.w4 21603868054716418 170086303565283926 133493341097369570 163049369123622746) (.w4 98871850390159855 32159544866050050 17279501959110382 193308762232396173))) (.seq (.seq (.w4 158687515148784074 278590423008481342 291260190231171818 123359426039677567) (.w4 298300015158300610 208365766375572706 224969560347187598 39758385596404798)) (.seq (.w4 48906287941484550 193307911726368122 170227182887309902 170790150038295274) (.w4 241017331956650754 144330269543698182 52151741452197470 17385457502887906)))) (.seq (.seq (.seq (.w4 71857102066106 69313739194040918 87754082704360906 128989788661549498) (.w4 15551911236538166 287180040005554138 241017331956654166 144334796439228166)) (.seq (.w4 255092531403525618 164879033751772434 167553015889597078 291258914477773470) (.w4 160520084228315999 169384497326398590 3032489762164674 82546035281956266))) (.seq (.seq (.w4 65380910704691598 220613286762318670 164878844663110030 167271540912886422) (.w4 170371038424535706 171212375275933286 126175541458706402 278597823342252710)) (.seq (.w4 144330080442718914 82586609847437762 214561501580561813 254811856445053418) (.seq (.w4 101685015096528286 101825559316335918 114493462314288958 246507545728457546) (.w4 82546915794159458 164877904061336002 165019732511756894 130261434063852186)))))) (.seq (.seq (.seq (.seq (.w4 135323499699047938 129556213422038266 71848684848975443 125188197161306102) (.w4 5004601124128570 230176168847409222 65238197631388974 293791098250002954)) (.seq (.w4 167693830687887230 170649403847286330 130256937344373506 254387084099392166) (.w4 127868896721177314 165441957941943902 290558658683539394 137012349416710218))) (.seq (.seq (.w4 15133637360025986 241017331942756002 125229682394992390 214698532554606881) (.w4 125188643926251426 94511058365125418 253541576832389742 290557645169826878)) (.seq (.w4 15138155675717594 128989930328359298 164879007869899430 165019732511756894) (.w4 129557746622075546 261001801990475762 73223805568491246 167131550750544518)))) (.seq (.seq (.seq (.w4 65093083445402230 164879007862820146 165019732511756894 278593988081684070) (.w4 264659877051796779 212024644917071254 167410371382807974 129553975640658506)) (.seq (.w4 261005027553907454 73221971617451638 165441957860938374 122660463026669603) (.w4 114211961521900534 167131602296047650 165019732511756910 291260190119891610))) (.seq (.seq (.w4 122973355702161158 143490723495087069 144189939990205074 122801877910134510) (.w4 122937681536814258 214557919663294498 110411826047950186 165017997249808438)) (.seq (.w4 291260190119891610 261001801990475362 107914873806724846 138280503073904341) (.seq (.w4 213745538761306 4855595994251266 101823703901734814 214699322823213786) (.w4 96479033766518366 254389360489467442 166004967975356450 167412291286274646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 291260190122250826 287180069975690850 131805784022650486 110416644967304730) (.w4 283941707581428306 278597823342250038 114634164352551930 217089570957232534)) (.seq (.w4 264941266250961678 110410610556608390 165019732509394998 291260190119891602) (.w4 278597823342251618 129415500465277946 159811341656594830 167411621388028830))) (.seq (.seq (.w4 287180044300522058 131805049720082022 4260507797233390 195414163857014854) (.w4 37789177412255758 34419646749279274 142787478521978462 73257743272446358)) (.seq (.w4 128288794312251342 212026307030354850 90286227770250006 107879255616587582) (.w4 272261698638516162 129557746586686186 241021712848720626 167974597084122886)))) (.seq (.seq (.seq (.w4 268002655626268322 211125784216926 33707751630242878 138282929637630450) (.w4 86767300908879834 170085169769025054 287180065680728150 167977547617341434)) (.seq (.w4 86523651888189442 238342555100580837 118611554314031694 38356886189966821) (.w4 223986352223097398 130256503552676582 172899880808943622 241017331882200606))) (.seq (.seq (.w4 142780817153655742 144194445483772322 73260602775019246 90285089566167694) (.w4 261001802037270750 48351506150170350 38210234531519166 138276534570517554)) (.seq (.w4 273524165597532054 129974972561951366 275921959874797186 65093345456885038) (.seq (.w4 223987206779897662 118576399972767034 127722283883761666 165019732511755258) (.w4 171071624902152862 241017331956654050 130261047603695366 273491417569103878)))))) (.seq (.seq (.seq (.seq (.w4 94508124813992454 278593880570273338 122092620973122055 123218959126174762) (.w4 73959553793591102 167553088819890226 306460280222617206 170228827792804502)) (.seq (.w4 135326450344070754 230177753624943866 131805784018197022 272265173245170434) (.w4 283909535166436074 129977618436132330 253680420132556186 122659140000616246))) (.seq (.seq (.w4 101825559311354870 65235341389925678 73257764843228334 167553011596858942) (.w4 170788895907843686 130260510615739074 141934334840213510 166005702389209310)) (.seq (.w4 167693826392396370 131805784107325838 170371038402384642 278593150421770210) (.seq (.w4 204846118066495107 219627501464128270 83671097640944294 106757732186917562) (.w4 125326808553688182 122520438266992594 127157418101116302 183458817359158314))))) (.seq (.seq (.seq (.w4 118997306748641438 114774464851020306 65234409349777702 73959549499148090) (.w4 274792211678300210 172902840017158682 164879033700261334 165301216075911830)) (.seq (.w4 291261349760930402 170790162810867298 130260510615739074 139548398956515334) (.w4 171211176977566714 170371038527819770 64670844276678626 258606584404444334))) (.seq (.seq (.w4 128567666579152926 159530815890325578 223988091706871082 139548398790711694) (.w4 170371038424402938 171071625015004774 143912845883544310 130260510714171378)) (.seq (.w4 278593880592683014 254389360477768699 254422152540787286 222576468830650509) (.seq (.w4 38492872578662470 34555019828467302 142781581430425370 96201840894087062) (.w4 223992060256258350 306500417689289242 0 0))))))))
def a11 : List (Nat × Nat) := [(1124,280421252152571471828600019900789705482245),(122,5172524540679519287272665854222381),(1373,742816011107984139252257800198),(1193,927851484267012129),(520,124527071082655510665781276),(766,633896029875521522819677683823),(1807,24910188146627353759547274644355938778966784292389517255639088),(1591,13154786022751115363488021354108625953518424014859),(2177,3097148051611600787520546422401260400657912399876485867499270774349067734853967848677795653631620455690801005037837538663682144830487488417509761028)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139548983143108609 267900833727844338 143909276762705498 272260693619708658) (.w4 200343716733848674 144330252337745438 73959785852899162 261001801861498686)) (.seq (.w4 165021785483840622 291260185936204522 171913975265561786 167412269758354090) (.w4 59891335933304558 273528288682115142 127018218459436426 127867118607603418))) (.seq (.seq (.w4 73961048568170530 102675022234978114 171919017629911906 107880415283190210) (.w4 272261707225961110 291260190122382054 143912845883544306 144330269543698182)) (.seq (.w4 107918971206963878 5565051403175397 2469741490668046 166846536752858599) (.w4 25688064238883454 129552815892925982 144330269543698182 129275558738988026)))) (.seq (.seq (.seq (.w4 170648596393431718 111964980723651330 170367765719355374 73966438825009122) (.w4 65376061687400254 164738360618453862 54263210752316054 275218079243240926)) (.seq (.w4 141938114274199322 201051145128970282 272260551832310398 291260190122250978) (.w4 287180065680723554 130259900738113530 208084776789544966 233034598475173638))) (.seq (.seq (.w4 263108736877402437 126453137961714734 183311285139473142 158967848676164566) (.w4 52847057877800330 492742286181030 63973213755875434 96198404898361238)) (.seq (.w4 201051145128970282 211180073878491774 171070370734084834 144330269525086194) (.seq (.w4 170227118458739086 272261896210026490 135325445297080170 166852639931178234) (.w4 73960683370253498 168116176238479166 291259648953750090 170367765719355374)))))) (.seq (.seq (.seq (.seq (.w4 131803950057594850 226805954178031342 37648431333834758 95072504890721310) (.w4 170227182887308850 129170331958841338 32443957664485313 47921121473535322)) (.seq (.w4 72976311319729030 63973213755870806 86345118558130138 208084776944342898) (.w4 114635776203884394 65233820933885026 143484998357552238 129274463468068286))) (.seq (.seq (.w4 167412291286536874 170230300933689930 170648158419489514 143912845883544318) (.w4 261001801990475762 107883786834875046 305760222909600391 495688635058710)) (.seq (.w4 175854977110838474 163046607319929470 262971937776669214 165161792828409626) (.w4 129552816001978974 143909306830361330 144330269525086194 170371038482731686)))) (.seq (.seq (.seq (.w4 86346707644522466 87472706338361178 135321133135110230 214527143105207546) (.w4 253683048758708830 63973205138278522 167693830689853442 241017331981684322)) (.seq (.w4 144330269543698182 170227118458739086 171212362491564026 93423271935286842) (.w4 190068681873623025 165162144959371314 133493379771994706 34551081398509294))) (.seq (.seq (.w4 175717916145815490 188527196623538782 107736752900347146 121248114435362222) (.w4 84655615807129894 65515304492271422 74241295066400822 268743501952916786)) (.seq (.w4 166003782439998778 165019732511756878 135326450305929886 166847584672095482) (.seq (.w4 170227118458739086 131805882831409146 84240150820101690 87191093921910654) (.w4 278598746715656154 159666760265402715 142780752608039350 291258867195252606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170227118458739086 131805882831409146 287180044300525294 4292495546812763) (.w4 159666760252334362 170230167850389942 268778617603953394 272263030072876521)) (.seq (.w4 73539277475389166 66783861719766610 278594237112324098 122515000928011539) (.w4 183459384288286858 129128108080431110 164878324912165766 129553971343856222))) (.seq (.seq (.w4 143631370906702578 167974596962360002 172899438333070870 122656008975747426) (.w4 208084776833845050 245801517429229622 164738266123670842 143490757969253014)) (.seq (.w4 127024085371522822 253546327168026667 167553088904696406 253580119874671262) (.w4 194008085896693201 130256503353709446 143909208137732638 287180039910920958)))) (.seq (.seq (.seq (.w4 122660458618226458 118715561149271030 143626560518427442 73963900374162114) (.w4 191199379197724478 167412269811569262 135323474044064414 52673250470599930)) (.seq (.w4 45676386815639562 208084776795833574 245801517429229622 268742612888261946) (.w4 164738339233007962 170089563447824978 170653093186441958 143626998738129666))) (.seq (.seq (.w4 130260510615739074 278593880592683014 107561197242616826 118439016980876038) (.w4 118715359339419418 114351200066668598 252840174426590390 164738339138114874)) (.seq (.w4 130257663082435154 113613953034815894 199217108232901418 238340931648818086) (.seq (.w4 139543854777044974 167412274105615818 129694700241752650 171071624864407638) (.w4 261001801990479842 275956122110861038 114633886260989089 238347923809701470)))))) (.seq (.seq (.seq (.seq (.w4 164738261793570890 129557746586686034 267900833727844338 170648596393431718) (.w4 272265173233898242 84235267551073002 57357502711439010 252836502132817926)) (.seq (.w4 25266637800541478 208088114051223514 73961173035978142 114493436498741050) (.w4 166005702389209930 84235267389591534 165019732511760034 129694790535942814))) (.seq (.seq (.w4 287180065642455126 261001801990475770 278593880570662518 67772854389805702) (.w4 142784733985572994 24559475679499474 273531810629096014 86064468145932578)) (.seq (.w4 245801538938144670 164738266123670842 84275459743748758 53171761745959309) (.w4 254105261179214645 139546942948182302 122655291689076170 65093598852876190)))) (.seq (.seq (.seq (.w4 115197123940518734 272261703006489782 291260190122382054 287180069975690850) (.w4 130260510615736314 278593880592683014 172904424982645754 164738266123670842)) (.seq (.w4 166884594426253974 278450149585522749 170649403847286330 59884446843900674) (.w4 158687391507873934 98736579140227478 211752825458626 230176237371064462))) (.seq (.seq (.w4 142785713295920122 163612340422379938 127157942230517194 129694794735885882) (.w4 287180069975695446 130260510615736314 278593880592683014 113618759088938590)) (.seq (.w4 199217108232901418 238340931648818086 164882388047040494 167271540912886422) (.seq (.w4 129557746586689262 275958385691661042 53133360546782053 170367924670628570) (.w4 287180069975690854 131805784009543674 124064453344432130 229875362))))))))
def a12 : List (Nat × Nat) := [(917,149675307789988352407210195821124713740321258557669380),(1909,154160655612403105593231636623271049823160314643087377),(1914,2497883567210828431591549915549649844989853700),(324,308313272084830249070312797205411465554526934403383300),(377,882811726346827632440253303696379116521883313212726820870),(766,234138196736228113457950296581390207139845),(1960,9445660817223557709935),(1753,5172611198297170581290254284161069)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 278598746864029701 197389238925695847 5278843551027662 141934747268218894) (.w4 52148232465095698 170086290677895734 166005092502147826 144189579308896238)) (.seq (.w4 278598166947631090 493571471086215 194014343655788482 129694786141097854) (.w4 163189496621764214 267898209530355178 142785713416376966 130402171510918598))) (.seq (.seq (.w4 261001801900433058 167978501089071874 278594250027896818 287180039910920958) (.w4 41589764118061163 137007947243228071 150943286286287494 6830383251921150)) (.seq (.w4 150382574142689466 149819637074432106 148552978204790902 148693698514063502) (.w4 5283898552291750 149538136288067598 151086295947088038 151790009159585998)))) (.seq (.seq (.seq (.w4 152493718076854498 152915952017281266 150242313412481622 170649399552184914) (.w4 135323486817161982 25267578471258510 147989998308101794 202170107608272994)) (.seq (.w4 137012250651591122 133498379031087642 287038327424884010 147564276726044070) (.w4 153479395892465922 154323361261621518 155027065883922726 155730779096289598))) (.seq (.seq (.w4 156293746230104398 157278934419050846 147286598516412794 189648586796634938) (.w4 210335700535545362 115900046915995982 65234409339291866 74382019662120778)) (.seq (.w4 200485635443198014 164880068795633946 129694704541438266 167693530029429494) (.seq (.w4 156857211588906426 69317939778623886 112524602101011090 269446897321709550) (.w4 146864055352890110 146583254661664842 129130521927422698 246791533255400894)))))) (.seq (.seq (.seq (.seq (.w4 171212362390638202 143626371539738122 167978501100346050 151934882803420934) (.w4 142783312546824910 291260636897283526 36913044071583394 195000545526353450)) (.seq (.w4 33429120017438858 641382744917054 175852954181369862 200341208498246750) (.w4 73960060646918478 151929612696226146 291963795824643670 267902031951368734))) (.seq (.seq (.w4 165441949272445574 167693822098215506 171212375275934438 166003640765321894) (.w4 246791533162204286 270572200325353222 144189579172450266 291260636897283506)) (.seq (.w4 143911437108584418 141903665651195450 127860998238832910 47890916050935534) (.w4 45674681779029670 194007398764713534 163329057134937566 65096068457498674)))) (.seq (.seq (.seq (.w4 129276671170649578 167412274108241210 170086372284633674 171071624864535270) (.w4 130398409125991170 273525346685358702 143489834521140070 131804443991416330)) (.seq (.w4 144334714706661378 241017332090085462 66823624738017274 212362566113561) (.w4 36804002143862786 493137423798919 171071624788647222 22730230969635586))) (.seq (.seq (.w4 211658171023858 163052409950640482 230184385072271902 138281761395508050) (.w4 127158955772678014 270575352843011946 123642283847127038 275919825322708422)) (.seq (.w4 170367924670631586 171212375275937878 241017331956654050 167974596962361070) (.seq (.w4 104921453298749091 69318042899780982 138276173625890750 87611764543266398) (.w4 170089563410074022 291264996190786278 63969210850807802 138318268793425906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193306142204691041 170089563546387390 268041411261207274 270677771490887002) (.w4 162345024293899794 44128102710576026 212362722477730 164875425794293762)) (.seq (.w4 170790132741378654 63973690479284994 272261561258021406 103937797572236010) (.w4 201045767904233286 129134906979716678 275919717938430046 104361067540188658))) (.seq (.seq (.w4 131807184181200738 3448135279775494 144044834413286794 167978501025892274) (.w4 278594250027896818 130257736099762942 170230880721375238 303891363586711522)) (.seq (.w4 6129723769162478 133498649553342402 275355230354083638 268035992073604678) (.w4 131802687314006786 112520333000249094 52852847512591966 272258786628927502)))) (.seq (.seq (.seq (.w4 130257736099762942 143487064261988358 143624559085688766 278598622214167234) (.w4 59749962619789398 70375305708690 23293512508841486 24426301501672574)) (.seq (.w4 138278415716650582 131807184181200738 3448135279775494 144044834413286794) (.w4 167978501025892274 278594250027896818 130257736099762942 170230880721375238))) (.seq (.seq (.w4 494082452037602 170089563356205054 287180065680724710 143624559085686778) (.w4 141898679194163906 32442016247783822 292665413323395054 59749929353157578)) (.seq (.w4 47921116932670610 143912970436543822 167974597084122886 143624559050428066) (.seq (.w4 163612336126237378 287174950264311678 112527654835822318 104358877212906810) (.w4 143486703511736942 167411165893039078 278594975806591562 158436415094464598)))))) (.seq (.seq (.seq (.seq (.w4 250301629631503705 170653136179103058 167974584223601406 278597213464626970) (.w4 250336912791114294 161501101923962877 162486423358610378 170085474485997146)) (.seq (.w4 143912845883413234 261001801990475762 138313789074513646 65519135649373001) (.w4 223851378401807470 143486935389374306 165441957825545466 167693753377952406))) (.seq (.seq (.w4 122342894243356398 217372334337497042 101686123248425450 65234933322157358) (.w4 245801517475761330 167412308490654514 167693830687625802 241021712848588386)) (.seq (.w4 135321472439225974 87894966082411770 131809159861309402 217373381320220758) (.w4 273530333132298550 220613819248872270 167271532325441518 171212362390773306)))) (.seq (.seq (.seq (.w4 87897392757415906 77907088373910982 135323117419302874 278597213464632570) (.w4 253962784266033279 124066828501066186 165019736779591642 291260190231171742)) (.seq (.w4 144334796330176098 116464009438138018 76494503666981930 108019520678206974) (.w4 65374550019870058 104358877086943038 143484998357551966 232009346693010198))) (.seq (.seq (.w4 165019732511756970 129698359558869658 278594258508254838 235105136623853654) (.w4 215400716741446534 104358877092056026 164738339137064510 199181916458128026)) (.seq (.w4 237533654005254102 237216943156563905 280001414469853606 273523401234386814) (.seq (.w4 167553088871140474 143626998630126334 159814442602925686 287180044300521454) (.w4 102107047223692286 65376061813101326 165019732509399670 159878578))))))))
def a13 : List (Nat × Nat) := [(745,159582931118626553069223996),(1185,261358127978796779907804107133675473600544),(936,927851484267282543),(1960,3488938444889875641872196701790256),(1023,87731583305284552947021858429607616544),(1590,348483375404850172157211134021327609667677),(982,927851484267126895),(1194,42373970161029388457356262543952322684),(741,631425893227638646223641141393),(1687,18300323175131606982801),(1219,1563334790775822454966183275121221587648152308708746846280)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168114114718539861 138278982623763138 261001801900428962 114037788882050798) (.w4 172619767286794198 65376061813101262 168114114692323958 131804877784419762)) (.seq (.w4 241020913951379462 165019732511756878 291260190223176338 95357303290695266) (.w4 234230331240157790 142219481886163334 159530287542243118 272261548373119418))) (.seq (.seq (.w4 295060513610633962 135359311133085506 52147493875552037 234261679135855158) (.w4 170227109772989006 3030728799490806 170371038417197454 271555086432508419)) (.seq (.w4 165867894125693054 74107176134841106 241019449344460610 234296575741465246) (.w4 37339697346060549 277749326692024762 296182763841589166 18372622618656774)))) (.seq (.seq (.seq (.w4 32159570552230290 144471294680698822 297455830746731406 272261784535506170) (.w4 287180069975429862 127164668194787942 65375426140643262 101826023274908742)) (.seq (.w4 167695209416821842 86910435068547658 129554117324376510 123360366580273946) (.w4 158262386391883862 139686181425319690 241018006399946766 236654194009022046))) (.seq (.seq (.w4 168955356966617686 170227109772990770 230176254695641858 273528507930055102) (.w4 236657669560638023 3031080986415694 170371038417197454 52148394690584158)) (.seq (.w4 159673902659211126 272261788830605574 171775166424093414 11898525344570050) (.seq (.w4 215360523013926 165019861434828234 171212375275541150 159814442449310138) (.w4 236693618469183034 137430722174329029 3033078113570698 272261702926408078)))))) (.seq (.seq (.seq (.seq (.w4 273528533605356266 158267515699894855 139686181419159354 268601347184726030) (.w4 250868479358209586 297452579431719182 67344973555635370 110551292181547626)) (.seq (.w4 86908077169909694 212733061038542366 218922482650516638 165582691053277774) (.w4 129694794830910110 287180069975821922 165864380778615590 123363763835441938))) (.seq (.seq (.w4 210051845109293142 140532388661886978 222299271729578398 261705545134448562) (.w4 11893471179112526 209069763052376466 135468574979197374 278598166967162026)) (.seq (.w4 287180065680462566 67205915349814770 115196741691574254 139682702504168978) (.seq (.w4 111538404552804626 93668544607096086 165441970768649822 291259644621819490) (.w4 165019822652987302 114491937590678562 261743899254659150 269442628127364721))))) (.seq (.seq (.seq (.w4 138420149503460154 141235964419967422 98871090106928954 282256723170102838) (.w4 142923182202625294 278594885612146702 171212375275934438 68611705384017890)) (.seq (.w4 81701979715603278 117871050379562078 191059487798533166 127723224353935970) (.w4 110415060319013994 103377219416035998 165725073466656574 16400084829182658))) (.seq (.seq (.w4 23158409981005602 211116991905850 275217130110780786 129694790435937162) (.w4 159671905525899350 272261548373114966 23404401271050986 182044647729333978)) (.seq (.w4 141515841671332782 222580708093529958 127158998888682326 223006292157468058) (.seq (.w4 251994379265051374 164738339137068886 130257787639894682 68611705381653938) (.w4 116041347053718350 126737597985525150 111538404552804626 3028714536766742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170371038417197454 191059487955034082 127723224353935970 110415060319013994) (.w4 103377219416035998 165725073466656574 54255149150608066 29349321887908450)) (.seq (.w4 164319365054923206 78328732720796230 127586635741596226 174168407945316946) (.w4 167271536583051914 127723241534067354 127337291477752878 139967664890905357))) (.seq (.seq (.w4 94970967663120358 134756795818644533 298574592409145070 275217130181690738) (.w4 87756225756859018 3032648663769038 261706236680804750 81703942644768350)) (.seq (.w4 165582703937654318 287180044205497914 123360383652662886 93663519436244854) (.seq (.w4 68611705381653474 109708387698543174 111397589758183238 181344207367114330) (.w4 291259644657208186 65235195452919062 167696072710753462 88878679993848402))))) (.seq (.seq (.seq (.w4 108303860395740722 247354457402968234 85220279478455886 81982239374641026) (.w4 278594971513852494 130256378998625022 82263112905461362 68611705381653190)) (.seq (.w4 122656009006418766 65516648862910266 129270782639017150 103377219383004258) (.w4 117876535036547686 114491937597233062 165019822774622286 128003783354190406))) (.seq (.seq (.w4 108301236320143870 108336446321658006 108304152605563441 265505204055248442) (.w4 286473182701751642 92537499277924222 129270980193619038 122656069227058210)) (.seq (.w4 120825313541949342 110411714367917154 65234933322155846 114493462314290366) (.seq (.w4 164877938420422734 167693830689722962 172477745768111854 125615563648864870) (.w4 266204974266619983 134060027568396998 144893395483168722 241197179436732466)))))) (.seq (.seq (.seq (.seq (.w4 159673705168966165 170089563445203390 171212366685737702 29771070756658575) (.w4 135460886979609002 266209222171758294 63967303887819490 14575260641369658)) (.seq (.w4 306883442866324730 165019732511756878 306915229949563538 230176606741795677) (.w4 207380831720120542 170371038554165262 165723656180142834 135011802014356258))) (.seq (.seq (.w4 266178810420986778 145175128154902966 271138131018719762 306918335214327166) (.w4 144471372009774477 159534066000695326 63973192315477391 144890298699416490)) (.seq (.w4 266209222171758346 281653723744771642 230177169407148262 207380831717888050) (.seq (.w4 272261702863753794 92575307952493290 135041870219907025 164876791712518094) (.w4 167271540912886422 35403528250036890 175292886235680558 165019732511756878))))) (.seq (.seq (.seq (.w4 85260042341520018 144890298900357441 266209222258925930 126176379102764602) (.w4 34551313499069111 300127145865708458 164458083903934346 99855608152005302)) (.seq (.w4 218504315965344326 126736593169354218 170371038421912670 172479016966229602) (.w4 126878679171142246 249463117934333530 232114127713797586 10491696973417986))) (.seq (.seq (.w4 45247190639247362 207380831723395470 170367924670631950 165727281094008802) (.w4 45255453202553538 241161647250018314 69741333460094442 165723656179490362)) (.seq (.w4 299526688939250458 260858315778360282 10067929728881750 248020229857938946) (.seq (.w4 10068320452281586 183208875934817850 247489435294698173 183171968250908182) (.w4 9797930 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1712,113263120638063),(1854,133595712046407637148082323),(195,29911118843601565793211270593870372876),(1555,9408979001557159911535),(2103,6862891437784316780605),(709,37222521954094916115760001517638467596),(1891,2981796495617355178899214682112012),(605,33899086851552525634775748407502258208),(2180,4088901627299355783167598529787995572334252083533062525452161427388343555545515365963972009910337),(657,699641484205114397071602808196543021293579),(1572,4549695059356888738196668211826915154630025275),(563,4951348039361435975386887174777069359783313468),(74,35273423328423494353414836535744510082644554101272125980729854280851687752790424532153980382431248395)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 8095229521494313 171075305651507942 241018006399947522 130259226500599282) (.w4 49048743426165319 175433701055470242 92539363360969162 272257656992239082)) (.seq (.w4 84518060973822690 129977824489441990 181343520236970514 65516648910752634) (.w4 68612001696648382 114491937598277614 101825795738111090 291258906034506954))) (.seq (.seq (.w4 130259226414881474 34554878321920583 275214578701238810 159674250694695310) (.w4 92539032626336190 170230300933560466 171212366647857898 97041077469253238)) (.seq (.w4 180927406614187630 165721547360766946 80294239713561646 71426498049804546) (.w4 65235229721561934 87612507708656822 287182200324431958 230183165301000903)))) (.seq (.seq (.seq (.w4 142360090641371578 306882059851469686 164738339137066006 272261784537731666) (.w4 171071616312349410 129274064143454966 71427679201594482 80293213219260438)) (.seq (.w4 65516648863697742 65234980675062974 291258906034506934 275186340581151334) (.w4 164879317122617786 167271540912886422 287180040005554842 241018006403747430))) (.seq (.seq (.w4 159672163345402567 171074725966453090 126178513596388098 633694556192774) (.w4 291260190144398818 11297008722711270 137437181805921242 12317491697227526)) (.seq (.w4 127021503902449682 66363341696077314 164883332901704854 129694794735885882) (.seq (.w4 125616972397351678 68611705389518454 87617803244604238 43673172236640342) (.w4 8938335936643090 248056847796995678 143342499985822138 143064027175522238)))))) (.seq (.seq (.seq (.seq (.w4 272261784667758594 171071616312352494 241018006399947510 266179141222340686) (.w4 127016161180585450 272261702926278286 291260190231171814 286438798306908866)) (.seq (.w4 275218358382431722 170230494307095118 241021837364109282 39091029254409714) (.w4 159955021074470349 167549253385520214 287180057091183330 1584571306280194))) (.seq (.seq (.w4 286471168401408058 198091891085744570 52989504910988682 164875241066661242) (.w4 129694790440787514 287180069975826518 33005765077310146 135464254345380070)) (.seq (.w4 130259900758690374 56647166593177678 144894215909868914 159812308011126538) (.w4 170089563330515006 165727156577833702 31561656499116738 203577706768434694)))) (.seq (.seq (.seq (.w4 10625986415657190 293650373635670022 30470244032386442 45107372195250258) (.w4 135745759387523470 164456778242135814 170230300933555362 170793830674797290)) (.seq (.w4 241018006399947522 128150281591918198 271134835438755566 97047438312931730) (.w4 142360090625249226 182193476925854582 72833744306245178 285630248142702574))) (.seq (.seq (.w4 164738339137064538 278594971513721426 130259900758695906 306922166247299150) (.w4 185847704081207037 230179424473653374 142501047173055738 164879317122617278)) (.seq (.w4 167271540912886422 170649403942310554 292769468474528510 34697934029423866) (.seq (.w4 231446882102091554 77479889590226914 66363341698305538 165723583160063126) (.w4 194851471512346403 135182495891660934 159671836695928610 171070370771836474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125613450519188070 85640928578307910 167695217911334722 38183602632987218) (.w4 194294246670271842 126173522722361046 32445649856696122 176137100717264914)) (.seq (.w4 171071624899796770 110551292181549670 280459665925412774 267477482917136049) (.w4 167553355173134750 2890986674426470 176137843654203790 280423287435104822))) (.seq (.seq (.w4 171212362390773306 71008743851237346 172056838898648982 183877301780418170) (.w4 286052894425288294 213009562383486138 291258905922179742 43988472265022146)) (.seq (.w4 34692050997805378 140110116168204678 159673705115485642 144893618821468606) (.w4 170227182887313186 171212375275934442 171775166310981602 85640928679103986)))) (.seq (.seq (.seq (.w4 130398533719234422 129552816014691778 65376061858319966 165019822748535878) (.w4 280461985322830266 637169180808069 221311068442006638 143204846270356406)) (.seq (.w4 280424412830830606 130397064800436510 72133574353690562 71004324282305510) (.w4 110552662270871354 165017378999572390 129557746586686110 165727156578489074))) (.seq (.seq (.w4 130259900764853018 22307524624095310 52425369423648138 60165278419846006) (.w4 54254955930945182 24418896994304898 281413320437993014 44828869463579510)) (.seq (.w4 280421247444913734 242565203804358782 32862295890140054 142360421252274574) (.seq (.w4 164456778242135814 272261702929158718 129694794735886062 287180069975826518) (.w4 218921138353410662 227053312171122270 86912170205054202 240738601445433282)))))) (.seq (.seq (.seq (.seq (.w4 110551292222180490 162907587747321766 50742888973932886 167693753373364666) (.w4 170227182893211194 170648158419489514 165727156578620150 306886440831621826)) (.seq (.w4 233562590635073314 86907394178485386 52149739998743622 287179962596265562) (.w4 218924518422552662 256784732498598839 20619792364670442 59743710412344230))) (.seq (.seq (.w4 211121506026002 52567064741878158 194010890602091046 278598166967295630) (.w4 129694794735882978 165727156578623574 273524311610432194 300970900773311015)) (.seq (.w4 125613265834807306 68616331128767451 222016495360608238 165019732509399158) (.seq (.w4 24426373646098518 124062211389724450 34695723128917626 127023200636441318) (.w4 287180070057873162 158127126175358558 165722728567348794 208327727183239874))))) (.seq (.seq (.seq (.w4 142921034718977698 130397064795458326 287180040011456058 142082841780756566) (.w4 234934061701861990 272261702989578494 205128744203617443 41728667464434250)) (.seq (.w4 220327645504669930 158119626993376546 287180070088020562 127016586276049702) (.w4 280427062824731146 142083859925634678 20660581701984062 162904284926379369))) (.seq (.seq (.w4 252664390999151538 31180300991529214 176169154082181858 31455647048074097) (.w4 49048515783229454 190777480306692630 176132968843777734 212160668964542)) (.seq (.w4 87756204296572766 230176791536273858 163470468949808050 170367924670632546) (.seq (.w4 130261309513080918 165722728338497314 281412225345723074 58482401937170962) (.w4 204844361576814866 87754185657746390 125327358330472898 20517701024159326))))))))
def a15 : List (Nat × Nat) := [(689,510087516660099025768729231406),(657,36541979061988996889731100902425880861870565842955),(216,2074157159602177174687363701016805457210228747),(71,43484268007147107503201713288256696426226504032314),(2081,277694838568366282750884239090727403495456),(2180,77076621896755626535690351),(1992,77076621896741332750065775),(1999,631411686578104997889209917517),(1773,631411686061596163824402915404),(1577,5192806950586029678465473250992268),(1864,192333526426124444965199631157052899252607871669600260),(296,85405880525674950035759713333889040395),(1260,2312462121905073696288794208387077),(1161,631411686578104997889209917548),(145,1468014955114011848962936474507982072035319253874606305466923105588859731291138416570289128572344070867894283)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127016586274996805 129693570767979018 165722728562630742 23714329094200002) (.w4 26811988328121398 163190089218457614 287180040005554726 280428810986265526)) (.seq (.w4 198513940550157051 144751498307248042 73115077322280926 283800192647369886) (.w4 117588673508215902 115758678039792686 82264216696851554 65234933322549302))) (.seq (.seq (.w4 114211965863529662 158967178823540002 135464761041944818 165160268221847330) (.w4 167553084609729102 171071624864407278 172338309543826178 168959304196886002)) (.seq (.w4 165019822710133354 130260944298511898 142082842034900582 353310676685414) (.w4 163471572891010418 249606699637481018 161540010267975486 218782737191869761)))) (.seq (.seq (.seq (.w4 79449415366019306 65234933334085434 114493462333948154 286053306801921146) (.w4 127157065928475258 146301972986005086 352803665940974 162907518996383090)) (.seq (.w4 163470542099127950 281408943766576054 170227182887309906 291260190231171818) (.w4 172338116264399654 306886440749046466 233562590635073314 86907394178485386))) (.seq (.seq (.w4 52149739999136838 3026425330732634 144893593065036174 306886440888901438) (.w4 170371038424535634 241018006403751906 225962426985191502 221876926161945850)) (.seq (.w4 233562591565121958 170652706636759126 163612529419819406 172056838898651706) (.seq (.w4 112945332880215490 129273883590330178 129694468281147022 167697026257064678) (.w4 129556213316915794 134588782307121230 286480097583497630 165019736857448314)))))) (.seq (.seq (.seq (.seq (.w4 165727156578492142 291258905885481666 143059745205821247 193447528455409422) (.w4 281413170219256130 170790162810868450 230185527498314346 163612336156119486)) (.seq (.w4 211319424059508706 123923337944306466 129553915460262586 273525982502131790) (.w4 110551292222185250 130260944401799078 287180039872778682 291261268156685882))) (.seq (.seq (.w4 299000944285162178 145458140832927562 87617816284303246 240735255811661406) (.w4 71004676469623946 129273883590330178 272261788830604942 129557746586686182)) (.seq (.w4 165864187618202366 218921138245933762 135714682091414034 252838877238072874) (.w4 211463954183032806 295902560091051894 172055537480435974 164455652986524266)))) (.seq (.seq (.seq (.w4 199674324604620850 108582474918988845 135745089310105422 194714238634364958) (.w4 273523401007636766 212929483052586 145878678205957590 129694790543544850)) (.seq (.w4 170790149887696982 241018203861226086 230185527585214070 287180044300521918) (.w4 128570200475737891 170653093343466910 241018203855327990 272261548373114966))) (.seq (.seq (.w4 213183659089400554 87891195016974309 126037226377776670 9078227492870406) (.w4 40039817585164338 164738279007519842 241018173795278934 50735957044039194)) (.seq (.w4 159814442701226510 135750071558151738 145141628415182830 199642069517798850) (.seq (.w4 114774529223625774 165723604752469194 280428810843134658 272261548373114966) (.w4 273524857221747434 199675454303965234 94789376345050981 130395664736914590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194712125588049950 775278160453918 20759438830141458 211321708926141110) (.w4 291260190090139178 165723604640140898 306885448650789658 50735957047054910)) (.seq (.w4 273523873610666034 272261548373122850 60136185652122346 298294908345058822) (.w4 50741957005345738 165723604640144990 272261548373121730 164456769784976106))) (.seq (.seq (.w4 169489214040641586 63405341753674290 220328968369802062 130402081335087010) (.w4 59041191020266438 39337345619003054 164316075238298194 59079012512895554)) (.seq (.w4 213011722801320989 165018074594741346 165722346327052958 59043517878082242) (.w4 286052769812385374 68189475730825166 199638800939943742 170790150038295118)))) (.seq (.seq (.seq (.w4 306884774297410242 287183402759949850 285628723441079851 306886981875206866) (.w4 280421037019304642 159674035830592106 170227028268487326 14995067697995746)) (.seq (.w4 174307470417923706 101123379591714850 39340077338396678 291264570965819478) (.w4 18513987084552318 98873276083535890 218926528320966474 171214247873814814))) (.seq (.seq (.w4 273530878651990074 165723604640139018 170367606803864258 162905139567723626) (.w4 159671875555628586 101163833897321930 101826048948507473 138840210441047242)) (.seq (.w4 94791000062497846 79449170684350002 129411137851426622 298294307139161930) (.seq (.w4 232434969266033154 63410585775833614 633381011653214 162905139613335562) (.w4 52149332077777602 159673705219296794 165019732509397438 170227182887309982)))))) (.seq (.seq (.seq (.seq (.w4 170790150038295274 165723656288277250 241018208155931242 280463995215222862) (.w4 295341907865961493 24419906380562858 142927936843219902 217374554857479766)) (.seq (.w4 284926869906070066 170230300933562318 127723104212033506 71427378708942862) (.w4 165722655357339670 162204909742364707 227650057918943766 21743944099104106))) (.seq (.seq (.w4 170230300933554774 295621802489315947 165582695282450058 89195915938828958) (.w4 98446579641946029 122338955617177142 144752069580360186 37371453203091066)) (.seq (.w4 65094831549645458 114773421170560178 37405349097049986 273243773000552457) (.w4 137157876027167806 22730184569979382 29344253889152038 49612685637916170)))) (.seq (.seq (.seq (.w4 1337558064629074 209072563371057378 138421721477616018 127159003017842654) (.w4 281831083304622114 278598166969393466 291260190122382054 171212375275933282)) (.seq (.w4 172338309538062306 280423867351502322 79448363177809998 97469058062813798) (.w4 241016318408723746 101832938154955422 23541878729018570 18513359914205190))) (.seq (.seq (.w4 242846760471822802 141233971660786110 98448705765578786 219766735704361718) (.w4 165582703891910238 291261431367802426 144611667235377922 165725073621192726)) (.seq (.w4 97469058042234742 241016318408723746 101832938154955422 14570737862806730) (.seq (.w4 79072664423406 261282039837560634 178385129437073942 2750761217097734) (.w4 87897586030019086 127016324389343634 22647374 0))))))))
def a16 : List (Nat × Nat) := [(2180,9408767321379557220463),(419,1563334042486571509693266794983988269166002364366528421900),(692,1342004079207253477216813441130),(1992,9408767299938945982541),(154,3356605181431815094802950711190610832634511371),(673,3367759646891571747396446718938053767881629710),(822,10994296594654876803909603482787946),(172,70069619999601993108015520507425449224675282842258758701926487729175324846656915608949518962421426058169560077399147543913414662)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170230494307091121 171212375388263146 144617134578278370 218921585060283338) (.w4 280426800833826654 98729841585324723 167692086975598126 87750564073280082)) (.seq (.w4 115760718251630542 101825752584882294 125617096945503434 295904832112887670) (.w4 280426800833831442 144469147262160091 130397064906088098 272265400945544798))) (.seq (.seq (.w4 291264996190658286 33713983746936846 275922203747130974 174307788233443250) (.w4 23576422164668258 230176727188045830 215964353922273682 211321700336206518)) (.seq (.w4 273532338917412058 110411418006263718 278598166969782866 291260190122382054) (.w4 172060343554608738 144617134580241186 165725073621192726 275922203653806786)))) (.seq (.seq (.seq (.w4 272260603325515698 37478064098320110 300972622860714830 285490180817748974) (.w4 94793405133295042 209065545405366942 33713653155955214 170230301034746258)) (.seq (.w4 287180069976085226 144893657626512882 24844042970011726 114496395803561822) (.w4 129694854814697278 280423399336645402 94193395070734950 83390348665883470))) (.seq (.seq (.w4 286057687686515006 165441949197475766 125613325964874322 68225991502137234) (.w4 215965655425422017 158260050914118814 165018581368118878 287180040005554846)) (.seq (.w4 306881991201591914 142925600381407246 115758574996232054 291261482869658402) (.seq (.w4 241018006393654882 194291953280651667 123639358975578130 144467051124559482) (.w4 159949772620237982 275218079172206414 211321700452208514 115758574956907702)))))) (.seq (.seq (.seq (.seq (.w4 129694790440787514 171071624864407638 130257804820553698 218925720993992718) (.w4 60274363296977510 192882396440625170 140526770952144130 142922898827186186)) (.seq (.w4 183882133622295170 114634869797755686 65381116894579306 81279273313967122) (.w4 249604436161268154 115760529148285482 127727828539478038 165019754034569746))) (.seq (.seq (.w4 291260190119891554 287180065680723554 125615563643097702 14575171361740879) (.w4 44833830115151362 145035095064514126 2893172662308922 14570773361659678)) (.seq (.w4 145034858899903202 146161080968483430 294361581679968671 288308654213764154) (.w4 130396725595013534 107175044283960478 65374730221063354 213010614720203846)))) (.seq (.seq (.seq (.w4 129272388991124934 167693753378083346 291260190223179322 170790162810867298) (.w4 172338305242963938 1583742550743746 71426369387040234 15413862501122294)) (.seq (.w4 277326697794047178 170086286349765746 172338305249250914 170367606803860978) (.w4 171775166313995146 638354702932674 199073192325743994 171075305651510926))) (.seq (.seq (.w4 2045905682895618 162905139567723062 14575094084083258 133314057334755770) (.w4 186129393660402322 71426498144181786 115195625031010166 273523401212759222)) (.seq (.w4 267754525449454006 164880493852036610 167553033069728350 230183517490975390) (.seq (.w4 48210159800226238 129697994513383438 170649429617877078 353057086706422) (.w4 170230300931720562 288305617549860834 279300607685533422 143063455947233998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165018684428193670 275218233710549698 170230880721371550 159671888346419966) (.w4 288309509030220534 126178611159604974 142222527209735170 239746575689260718)) (.seq (.w4 139827060677218110 170227182789792334 272261548373118450 278598656451220202) (.w4 134341236354358047 165019753893664938 222963837455766114 140108419657702494))) (.seq (.seq (.w4 51021211707179446 299144298494496350 267754976470440314 68616979529925962) (.w4 65234005636351870 113652245724859214 164738279007518934 129554048655102562)) (.seq (.w4 172338305242960678 170367606803860978 171775166313995146 43563288651307714) (.w4 129697994513383438 170649429617877078 49047025477161718 287180040005554710)))) (.seq (.seq (.seq (.w4 270955080459288990 71005561284398570 281127188740149862 72417712137375430) (.w4 126171615952045890 63269672439586354 125613321669248226 248055022433016206)) (.seq (.w4 241018190970557122 494052389229214 291260190220031514 170790149926490878) (.w4 49047025466279034 287180040005554710 272010610548212126 39340476800769653))) (.seq (.seq (.w4 129416467814488406 115059126777486726 67626495672387402 170227182787305270) (.w4 165723656141480022 159529776533541658 31600765342521742 171212375302406158)) (.seq (.w4 272261883314901746 49047025466286050 137720216102536523 225532097861197426) (.seq (.w4 167551877819204574 159671549043086050 248055022433016206 44411779699940922) (.w4 282961351203429982 291260421906304814 230182843251233382 31603136174297534)))))) (.seq (.seq (.seq (.seq (.w4 171212375302406158 353057208210162 170230300931720562 133173319877599202) (.w4 281272544419323510 8655757237882594 47648081580858014 159534831643988634)) (.seq (.w4 248055022433016206 241018190970557122 170226963744101022 171072492327601026) (.w4 170789814918517506 15449790052638266 273527584374333697 267753344581960942))) (.seq (.seq (.w4 230181030708974234 31603136174297534 129697994513383438 171212375275544662) (.w4 272261883314901746 165726894632804322 115026086624565954 184017742867008566)) (.seq (.w4 298300071113330270 140111189823133854 134623780780318606 15417526114779534) (.w4 170089756721222226 172338305242959458 159814442595064514 493910732641002)))) (.seq (.seq (.seq (.w4 291260190220031514 170790149926490878 162905139567723626 14575094084083258) (.w4 126179458341867962 126036199802175927 39340566858239558 129411533107698006)) (.seq (.w4 114635870628548074 65374730254093310 15414592780699658 170086367991893506) (.w4 172197567754604130 165864286338878962 165019822774620946 493064439005202))) (.seq (.seq (.w4 291260190220031514 170790149926490878 162905139567723626 14575094084083258) (.w4 11294667951378874 47643842441839606 170367606803861390 171775166313995146)) (.seq (.w4 162908678776625858 275218233710543194 170230880721371550 159671888346419966) (.seq (.w4 7538219761341174 281127231476695490 71429891135835890 129411597426035534) (.w4 267762174815837790 230036779992684702 170086367989537486 224890466))))))))
def a17 : List (Nat × Nat) := [(2102,19997419104319602811027),(484,11034262246651741319735341709680785),(1555,1148531164543328367),(103,62266173626176215525974062),(53,4178612177679446501280281780551726),(1735,3359480184378871548596660617950727498870247916326447824910),(1932,4178612177679446501280283122835502),(338,2176319534725362117545061442461156750574419537479927963713),(1949,18818773963274451146700147036632605715819559084078),(112,4178612177679446501280281780404257),(109,343038857047297708243448178753739868971054),(1715,89360947651714322667116630468616135898530138777757648578193701699108266309684545128833478370263652992578149937081023822624325643)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 172338305242962637 159814442595061234 165864286366012138 165019822774620946) (.w4 275218233710544086 171212375388261990 353057208210162 170230300931720562)) (.seq (.w4 241475218299625442 44543666496282157 165021476278308594 129694790440787694) (.w4 165723604640145494 272261548373121730 142180514956120810 189368529237644274))) (.seq (.seq (.w4 125327199428745158 107737895431901918 65516455586760686 114773412565944122) (.w4 113930490886818994 167414610429414506 172056636959036058 168962924854317858)) (.seq (.w4 167696072666845802 12174125754421842 14574729038725134 171071612130102886) (.w4 170789814918517506 271975426294881850 179655743101174210 203401326571887026)))) (.seq (.seq (.seq (.w4 267757244282504182 124343952713649734 241021837399359926 170367606803863630) (.w4 199073192322341770 159671888346419966 15313965992973046 214137919158427553)) (.seq (.w4 165441949130100270 67205984102191690 101825666688158818 114351195811417290) (.w4 181343756352687150 113930490840288122 165864002824506474 165023013867033362))) (.seq (.seq (.w4 172055533299241702 165723651997109862 189229847763589826 300689468581019882) (.w4 15273863701009562 113930512349202414 291260190122118250 172338305242959458)) (.seq (.w4 170367606803860978 171775166313995146 170227028171102914 171072492327600438) (.seq (.w4 170789814918517506 274051541545066042 300690082722546626 125612054571583638) (.w4 170371038417197454 230042426659282914 170086367964242274 165723604640535270)))))) (.seq (.seq (.seq (.seq (.w4 230181034994113218 287180044300521918 8656444318587275 241435627349547402) (.w4 12174022776783298 162909718002991414 129694790538697610 170790162810871894)) (.seq (.w4 125615563642966786 159814442595189150 10951103759064634 7566188366205657) (.w4 247495688800242021 95076804384461494 273525333959444742 8518760674033878))) (.seq (.seq (.w4 59602702138676886 270851192567955474 272258580369577002 145879734735934054) (.w4 7674334706765634 273531772111618094 36100980664635866 19641145345770598)) (.seq (.w4 47921116932669490 62418444196447566 181630527096426526 165726894679724622) (.w4 174589873127100858 181661107266064266 239324191515938765 72277219398852190)))) (.seq (.seq (.seq (.w4 13300085855293202 164882765982142494 167693770558083678 273495527813881582) (.w4 65372793187931246 232146489257035422 12737144527851282 126178560744948726)) (.seq (.w4 159674989281350698 181661364958597986 110412070947461029 70863500848596810) (.w4 59715283040801362 33848828603072518 300126836455445666 172056843061892466))) (.seq (.seq (.w4 193202405962092018 85357288954207761 7535956274906782 273529731845000390) (.w4 71290940288862026 143202303694407646 181625575125878658 167693753378082866)) (.seq (.w4 159670513951776314 212979528820396898 65657407826763142 165016867679045438) (.seq (.w4 634286205014686 249739242171859806 137434501772017906 181343666160342982) (.w4 103375089156956066 165019736753637238 171212366647726750 164455588555857890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70868006371136070 2365700470151874 129695825474555037 239010883249967898) (.w4 137395942723748082 69883247579955574 125613459115281922 63262985099976071)) (.seq (.w4 184018696284081938 31736374681469282 169942581037569286 170649317945313218) (.w4 172056843156263678 272261548373118450 218922491311100650 109708361894530038))) (.seq (.seq (.w4 214136432998942534 111820991918576674 165019822652987302 265926978264042594) (.w4 112804612442359830 241021837309316706 83811199519069555 127860993983848030)) (.seq (.w4 31315029637668466 31736563480723462 142360992588828482 32299500700599147) (.w4 125330875935294718 185570721543954770 265929379118648830 125613433344168690)))) (.seq (.seq (.seq (.w4 170371038417197454 70868006371139554 115196741695506786 103377219461779406) (.w4 110415060151898726 65235229767963294 129556213267631286 44969769199444054)) (.seq (.w4 2323725743490142 51299740219146770 170648162472363110 164597511449547510) (.w4 278598656575082098 265927854650097906 103377219461779406 110415060151898726))) (.seq (.seq (.w4 65235229767963294 129556213267631286 272261548373123158 232112229576676074) (.w4 11893286398656890 293654075913732102 265932282621267998 172056843156266734)) (.seq (.w4 170371038417197454 70868006371139554 142359484996978710 165721547360769990) (.seq (.w4 167692086975597674 114491937598280274 291260185893211270 34841489950547335) (.w4 214136433139713026 111540960123489386 114491937597229946 174589125909875846)))))) (.seq (.seq (.seq (.seq (.w4 165019582246355254 291261431462826654 170790162810867298 241018006399947522) (.w4 296287931307333710 128001847350731086 775393273941490 135461591342716418)) (.seq (.w4 126173535853936962 43879325327233690 198237099877404425 211164254903226) (.w4 299560089762857298 180360277512752618 292528175986574558 164882765981880330))) (.seq (.seq (.w4 172482294120780442 139686370388546330 184018399018848870 63270505696665182) (.w4 299560089843730022 169949564728053226 170649395352375886 287180069975823102)) (.seq (.w4 109709929632043022 189362550534506310 65094376365690366 129556213267631282) (.seq (.w4 296503812612235350 135463734582122065 167549910659437746 57635852039032306) (.w4 144470826592667503 274234385671325550 211108409181390 11331126612787534))))) (.seq (.seq (.seq (.w4 8523665511620930 129697904289713662 65094376230686734 114773421163220146) (.w4 142076820498879310 111819089320679366 165019822652987302 72835144240532578)) (.seq (.w4 129552300554652494 145038870315075550 14566663108629094 171071629198170818) (.w4 61721640625872866 63262486950909106 144471165820276246 186268370353589738))) (.seq (.seq (.w4 137150746306879066 164879274159710442 171071624864538170 125616972397351670) (.w4 65093251015049630 299984179137547442 103377219461779398 167692086975597674)) (.seq (.w4 114491937598280274 112804612442359926 145034244776463970 241018006142654542) (.seq (.w4 144473081384313067 165723505951577262 6268321413303794 137157953306824194) (.w4 492952764489306 160234984379323930 296507751077450182 0))))))))
def a18 : List (Nat × Nat) := [(109,389320249914354999609732805608859064598542),(53,114852675792885821750124589),(1290,104502195504471246754758263003176014652009860205381001200560881675),(1723,14795374225137920745619),(503,121204148554345894724886675),(801,18300309664332724641968),(225,47523105834020878608019605128864710667),(77,62266173626176215525728302),(2131,8397422708343748594655787934539835),(1235,1375121840575073327506491027263494561909886613978834440928833835221003),(1942,2452251795339588494264164795700305674582871961213430480955),(2106,1871718862417078218096780639554231142009837869812335651425183180445232007320164367399906346649684081559846918)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214136424581505257 76215850546302058 110411714372110358 114493462268545870) (.w4 167693753290525830 170367924575477306 171071624864407638 14575094084997878)) (.seq (.w4 139688638149365774 214174628190552374 186690157377820913 12174757020637682) (.w4 304063745171587262 125335737915613626 169942426332241502 144476216814671014))) (.seq (.seq (.w4 196119002261816550 278598166969651790 125613407573578466 145031083462430734) (.w4 212980009734574694 110412058120361850 125328724158649950 180360277567670282)) (.seq (.w4 239049648396373506 199073540352580082 43276792701845566 164874236318516438) (.w4 170371038424535634 170790162810871894 126034834168550146 241018006267560962)))) (.seq (.seq (.seq (.w4 211464575887972430 65233820967832762 180363438663600138 182610715815253598) (.w4 8514980972139230 230176168647921154 198798679692091714 167693753378087106)) (.seq (.w4 170367924575477306 171212366686396502 145031083543961570 295098009755128422) (.w4 198798726728849489 170371231795450450 775028126354990 272263695830293518))) (.seq (.seq (.w4 252730347707899630 128565042253467657 160238901440089602 129414805667519502) (.w4 32868433557393018 115056184630122614 65093087766453854 71144980285425482)) (.seq (.w4 36108170228467674 167553015892086270 129557746624568890 144616533325320958) (.seq (.w4 165722818637137494 144714425338108610 144471341912496966 129410725612948222) (.w4 115059620691909022 242563064877487966 62003206660884462 70383832073430)))))) (.seq (.seq (.seq (.seq (.w4 160235770305648154 272261788830601806 129557746624434914 171212366686393074) (.w4 144613011447160802 62561999082554966 32446672022602718 139683059124211678)) (.seq (.w4 214136510318444958 273425110788145462 300408303026377837 252695506855861854) (.w4 230182520912550094 272261784531836506 287180044205498094 62559555317866582))) (.seq (.seq (.w4 292527231118282774 14570592999244802 165718725533437426 197357487297862338) (.w4 351845924275274 273388637987346758 292527231144100762 278598166866756610)) (.seq (.w4 125616972396434146 218921589235188126 10913690275221378 110374478199984742) (.w4 98593111218130286 165019736713797430 94197144469705374 283096844666604366)))) (.seq (.seq (.seq (.w4 206431828652398502 135468179872748985 97183597438108606 84515720333299254) (.w4 129693072402089790 165019814113776502 127865112892871322 135462210044731599)) (.seq (.w4 34130827617046494 277190830671856574 206400544113888370 172338305348079154) (.w4 175297121071468566 167553015892087374 295518598653874762 62418985467056137))) (.seq (.seq (.w4 122796311553875694 77901084096273514 268181020031913738 288305106569725874) (.w4 197388293974856286 198796124230190026 170229063829751466 227642889598210786)) (.seq (.w4 177648011275210766 37226506843128010 144472449910767934 137153881618587374) (.seq (.w4 120972471005056570 168958831622687926 256922295974432350 69319421555576398) (.w4 295484380614690502 47922946631468106 6544656168453302 230176168647917570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198798679692089670 170089756818739870 129552816002110182 165864380783727346) (.w4 137153095641666322 167412274116108086 167271532325573202 34137729628443390)) (.seq (.w4 165725073495101462 124631117441112770 72417909642694674 300967520595286258) (.w4 61855489794839622 217924499210578 158118832536360738 278598166969651862))) (.seq (.seq (.w4 291261431367799522 172060343554609918 34133254122050334 35681375019930078) (.w4 165722578187915290 37194707887397570 72414941771669898 135469017593612098)) (.seq (.w4 55382093783566038 70383811626198 160235770305648154 167692649565196350) (.w4 170367924575477306 165864355013530354 34133254122050322 35680864000738898)))) (.seq (.seq (.seq (.w4 175297121071468570 167553015892087374 171073098073313866 241018006403751906) (.w4 144467450744705423 145034394862293390 175297121071468566 167553015892087374)) (.seq (.w4 171073098073313866 241018006403751906 72272392017711503 13300085807058698) (.w4 165582691053276674 288305153812927134 199038400009019118 47366697035825166))) (.seq (.seq (.w4 288305153720910202 34133254264528442 300940467651940966 184019941941384830) (.w4 33710762621868782 279576109539328962 175297121071470098 139688492120343554)) (.seq (.w4 14566663039422490 165019732511756878 170653093221700242 287180069975823102) (.seq (.w4 218920996619489894 10943888267837855 78047310608404341 229197770927967694) (.w4 139408984257405106 140105675044358594 159814442449305910 272261544015500010)))))) (.seq (.seq (.seq (.seq (.w4 218921443120059110 139967695006015070 170649416798114406 14568982454538978) (.w4 229617319527686230 67210751624810002 174306873344722998 165019736857447886)) (.seq (.w4 170788895794994926 159814442576843522 272264026509217666 291259644770325226) (.w4 68899664835874078 65233820933889574 133075569561765898 136449103214215594))) (.seq (.seq (.w4 63269646615123494 267757321729281614 10911431200936402 49328504701519194) (.w4 168960326380617814 52007379031366030 139967695054249566 87893213701803922)) (.seq (.w4 167693830687621534 170367924575477306 170790162810871894 165864187618202370) (.seq (.w4 14608195462959890 98305842153590713 93628615355076150 165439754653076846) (.w4 79172878467699298 80011734045755634 87757277966174422 98305842267753994))))) (.seq (.seq (.seq (.w4 128003715870425782 95351205404541394 159389412756883582 43004431852048158) (.w4 142641050126983462 129694708831425102 172479016966230782 159814442564784930)) (.seq (.w4 23715480153690858 353619737773266 111819905347290482 165864002824511574) (.w4 170227028171100946 174592424225607246 52288403141363146 241018006399943070))) (.seq (.seq (.w4 126179822404606030 130395273877719094 125330176003476662 229613261725437726) (.w4 8943760457932382 170086286272563326 170790149887696982 230183732203295490)) (.seq (.w4 49328509154562494 162905139567722554 241018006267564474 174586445748706874) (.seq (.w4 218925927031047630 2894234832504959 206535517725991206 65093087771954222) (.w4 278105278 0 0 0))))))))
def a19 : List (Nat × Nat) := [(1556,188582216228693249951332971386079364512747547437522975),(1795,2810094002316791563489468855754237088819625988),(1466,5152356031836901004694134973423674),(242,7526933682145744363596),(94,497708419531812351152669073439),(77,58988630234034254181277320179859431436),(103,927822347074658350),(698,3367758283602027371520886741136195202444501006),(116,2832534959802872606268537622417043462755401758),(543,9334980323644107776097),(2121,4514447588527397462444035122124404312163463626091766943857118234524301927482373512064670833590283)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124346890557000881 170084667100172330 170648158419488358 170367606803862262) (.w4 165722818650903234 165865810897081186 14567921554625298 170227028268487326)) (.seq (.w4 129978072437858274 142639469693964062 68615059724771278 101826727582435310) (.w4 113930490886817598 298301453919652978 39760674911225070 168960326240894986))) (.seq (.seq (.w4 159812290898893198 52285568344462178 125614889192328730 167693830687625806) (.w4 170367924575477306 170648158419488358 165727156578226942 172338296653157146)) (.seq (.w4 14432659055286978 22033498125308906 8241421672972930 165019736864528766) (.w4 171075305651507866 49328509114192642 43417843757941078 353057250149814)))) (.seq (.seq (.seq (.w4 228213407289378162 170226864957887218 170086466782823882 272261548373114954) (.w4 145036662695334634 287176440793862758 72276974649901363 4435221718040610)) (.seq (.w4 81558046926766202 57355480882413614 171211108255207022 167693959537431234) (.w4 273523465386791506 49047025466284022 228209786821608686 170226864957887218))) (.seq (.seq (.w4 170086466782823882 272261548373114954 145036662695334634 287176440793862758) (.w4 271132757806060039 1203052676844130 2609078819818218 132653391537969550)) (.seq (.w4 126175511414247450 65234684360430535 113934906112543438 164879403007803526) (.seq (.w4 171211108372909670 165864286295495450 75404749509394 129408277331117418) (.w4 237639456010869078 159390396076195854 42995575555820174 167553200460206598)))))) (.seq (.seq (.seq (.seq (.w4 136168719190530446 170650791217922354 39763552607080122 159671652009443338) (.w4 174592424226001638 165722818755757514 10810366160739010 289293816737896885)) (.seq (.w4 273528263084671282 165019736692168694 170089756721353370 171071625015004774) (.w4 248054691689992950 170367606803857482 48765542066491066 353057094959118))) (.seq (.seq (.w4 145034854542280050 170230301004468838 287176440731993546 288309732250522119) (.w4 278596285887350186 159531168037408358 170367606803857482 51439708964064954)) (.seq (.w4 111820905968631818 168964243356589282 174589911763849658 241018190970553806) (.w4 165023013867029962 271095916850647782 136167615353265966 294212159654790570)))) (.seq (.seq (.seq (.w4 2608864188108842 132650281981647246 49047025477163086 162348632169058838) (.w4 145034854547923030 165860725769704038 167690308885222162 287180039905680954)) (.seq (.w4 109818331260325378 136167031285286730 247349930401403738 10770268538605134) (.w4 168960309257636970 132649508901294522 278598166969782866 165722346327053030))) (.seq (.seq (.w4 218924518428185194 162384641119290830 71712169308655297 165157665294452854) (.w4 165301207486632526 218924518428578598 184406636134338074 137715783556991982)) (.seq (.w4 212730057904459814 110130471327046882 14712408419797942 167407704120164758) (.seq (.w4 291261349760930450 162348048109343338 280849931292085762 143345283100645418) (.w4 213009296141916062 14426045946598254 291261349758572982 127022264286777958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105491545880334854 18937315144081134 286759657075441738 145175128157917630) (.w4 288304131490254818 170371231795448758 52150594721488982 217618561672355810)) (.seq (.w4 280846814182182074 135608148648855562 13022583642329098 167693753237176678) (.w4 165727281131757114 218924518428185194 126176112822781386 180320292688044034))) (.seq (.seq (.w4 111011751390420782 294215862164330949 273527257944359002 291264540968294402) (.w4 165727156578487906 218924518428709658 73966390449902086 271134033404960558)) (.seq (.w4 135182427088560286 115200276518866738 175013567297686506 231583977336676434) (.w4 167271541027963238 165726894582338202 126175034722425538 289954795955621490)))) (.seq (.seq (.seq (.w4 72410792881884126 144471170229017482 272261784537731102 162875101761049190) (.w4 137430254164443446 183876807998508858 115200276501171218 175010174278634554)) (.seq (.w4 15129690180878754 272260521759801702 291260190122250978 165723604640140898) (.w4 218924518428578586 105522886406637002 282675168934823005 12636247010648114))) (.seq (.seq (.w4 129416467843063701 212733340262142002 85189992458030694 35398452768080114) (.w4 107459658819640926 108582290264231494 65233825262146498 175156430806650046)) (.seq (.w4 12598000318090310 167693830689723030 171070370771836654 165864380778615542) (.seq (.w4 127022938532549394 162349581368100298 21182201035292674 25262510160936966) (.w4 289290050014221058 170647423857393738 272261548373119418 50982540897489642)))))) (.seq (.seq (.seq (.seq (.w4 282250233458134138 36944636653667598 126453137973642282 159385465429495758) (.w4 35395819953127598 73678448251440862 278594000707061894 170790162772726502)) (.seq (.w4 52147115868099174 162349581368102458 159671549153972710 71083871764814) (.w4 51300216849236106 493743002550278 230176241666031766 25267578471256510))) (.seq (.seq (.w4 170650885611916214 110555796474142690 287605765610473282 142360163599059950) (.w4 31173738302610690 164451903319638350 230176241931452538 165019582180561338)) (.seq (.w4 129554057342554782 287180069976085234 105486623934192322 162349581368099534) (.w4 128564685644792167 261319243005363046 144892497789521241 43284751397095006)))) (.seq (.seq (.seq (.w4 70375229293434 179657363322896722 107457258083909874 34558872505357434) (.w4 213010524499673626 65235195367066322 273531402655698102 144614140918569358)) (.seq (.w4 167553015851581798 170230494307095198 129557746586686186 171212366686393074) (.w4 52290657970098790 105487702034548170 2612470777873102 208788932469266830))) (.seq (.seq (.w4 272257055758159882 171212362390770406 52149920481743462 12631960624766946) (.w4 183876502913748149 241016902597152358 289326046198695370 20765855608935489)) (.seq (.w4 178669684003904354 172055537408871606 6123361799605786 192741439985878818) (.seq (.w4 287886222689503982 273525999476345446 165440682189332510 129554048758518370) (.w4 162348048109736550 159671549004549690 4996187298791886 16290387939362150))))))))
def a20 : List (Nat × Nat) := [(1555,113259563851887),(1153,1144027564915679279),(1848,79758852385538508546903185075460096028),(788,4543757455103480761475650466054168),(749,7600720648539608457233),(1856,1172900031934677149986507641804562316894106772194572191463794916040715),(89,62265103552863412664262673),(2055,77378853356162883456458799),(115,20104776900468672403538982146602150624493573176414326069338898568710367740529058674571670901949420931838411636747)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 11192772835344541 8518962553359870 70727406916790 171207234045149322) (.w4 159814442605810418 52146458763924202 12596776203130958 272265435375406694)) (.seq (.w4 291680396858528951 30865596873773106 225394985316058002 265051081046426126) (.w4 51020936769244742 273526738239951574 165441060231387702 167693830689723030))) (.seq (.seq (.w4 171775166315695714 161219665775891234 31173630849389122 4996187326841958) (.w4 48633703661375090 71625027289110 230176241666031754 170649429617217982)) (.seq (.w4 52290657794203094 12604313942819534 162349456857959350 174166937889251414) (.w4 65237557599076514 114210028832621498 129411722008528042 39337577679357730)))) (.seq (.seq (.seq (.w4 125891055808222370 291682415428567298 10627245931693250 775007559550054) (.w4 4996350487887878 164451834604093578 159530815941450126 170089756818739646)) (.seq (.w4 129557746586686186 171212366686393074 172338309543826022 52144835219888834) (.w4 25265598388969442 4821825577225806 230176293240506074 170371038426896174))) (.seq (.seq (.w4 140527359262753987 144749788928606418 4157637908432674 4856592291398990) (.w4 128849081315434222 32018592664290483 138415824722661274 126454963431473178)) (.seq (.w4 57921690604736314 70877719626614 42858390137013426 117875736180624966) (.seq (.w4 120827267857451706 18937011240635458 289289401402591038 123359838352249962) (.w4 129553975638298226 162344569186226934 52285598528903566 159953354844999270)))))) (.seq (.seq (.seq (.seq (.w4 272263352239463914 105484338967151310 51303227596148302 170649425388048998) (.w4 181173423524877030 103515830940275746 95076988865416266 42999269306078070)) (.seq (.w4 164875284227753190 167271540912886422 170089563447825050 171070370884555494) (.w4 144611701595116278 226841002142535702 291401047782264633 144750712420114906))) (.seq (.seq (.w4 289288881694377790 171071625015005926 52150594721485570 304946885087666146) (.w4 142075548939392569 268041523747299802 226798464667157838 179795966190358282)) (.seq (.w4 492742316327034 297875315832459262 230184385174770114 51303227778860518) (.w4 272257442181746254 129694794735882978 171212375275937878 52290657970098790)))) (.seq (.seq (.seq (.w4 25300782877312458 179937012857511953 229050310705909226 360659143167754) (.w4 111400390185781554 32588564843136606 138422619256459162 42854567374947998)) (.seq (.w4 181343674776487074 110411714372114342 65233825235536106 220328032083053390) (.w4 164738261755565162 129694786143588946 172338318132579938 142922705487203866))) (.seq (.seq (.w4 269446802957865478 25271177534834122 170227199972941550 144614948537303578) (.w4 171213835630350950 287180044300520374 24560312034365042 129832302429766343)) (.seq (.w4 782167276980022 122515907077540566 265360794377194898 288023455601069334) (.seq (.w4 167408550351151002 144472273963651738 235249736464408578 67485899946270458) (.w4 220327645500082078 122656009011661238 110415060154255162 273528920099981118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52146458648314566 170649429662434766 272265435262685930 165719163618135494) (.w4 129557746586685958 74560720461568706 213008463042515829 101825563630177346)) (.seq (.w4 87473960592805046 142922705461780062 167412291286274062 167553084609335882) (.w4 170367924670632606 170648158419488358 218924518422549250 162349456747201998))) (.seq (.seq (.w4 75472753413000118 135045671120472194 268739576460411514 142360309766887358) (.w4 218926051692322362 105491511451649486 74529001995444226 22344414956396551)) (.seq (.w4 1618844096593973 59919563348319318 284642500089810993 59887995351535378) (.w4 18937316267594310 65093182356791302 114493436532819774 87473960657033334)))) (.seq (.seq (.seq (.w4 165019732509396422 171070370884554342 218924518427661046 105487701815660058) (.w4 2612145445871618 170371038417197454 141764255117680610 22029396425646110)) (.seq (.w4 143208595840766486 170086286427492322 170793830674797286 52144835219886850) (.w4 278590629414505398 230176241810739638 287180044300521918 217096240006793286))) (.seq (.seq (.w4 293791497727969142 137434300010793090 164875795278665878 241018006291550974) (.w4 2612145690840602 24985274461133198 129696276389758410 272261866144997462)) (.seq (.w4 4855445524775630 210613803795284570 105485021903396446 173784377786962674) (.seq (.w4 286757084304840093 212315427639246 24981056787779614 2610062617941858) (.w4 288303019229911438 278598166911845070 291260190122382054 165723617525175026)))))) (.seq (.seq (.seq (.seq (.w4 52144835219888834 42963338623393762 289289920969639518 170649318067215966) (.w4 159814442605548286 353168755331818 170226864957883762 43989353697054150)) (.seq (.w4 278593769035599530 272258262631914378 165721611739275234 130781083278449346) (.w4 293934094939659350 8943043241512578 212728727402643994 164874738678308822))) (.seq (.seq (.w4 171212366686396502 230181030781587974 165864286293660094 12038091259712274) (.w4 162905139567722554 241018006255374778 287176436432969274 12074920546340526)) (.seq (.w4 131382441931907001 31033760815973058 115338376794014534 47500863095768234) (.w4 283941557218908094 106610904547004074 96619779958703934 112101453301618590)))) (.seq (.seq (.seq (.w4 221740260293805662 232431950012682710 34551326311259534 167553011563692570) (.w4 291260190122122990 171212366686393074 159533513081819934 168960553977321870)) (.seq (.w4 165019822710133354 37930219844993918 42715324512273618 159671652009705490) (.w4 272264026509217446 132231634239165158 218920382225911454 8658372870178171))) (.seq (.seq (.w4 95356741586455122 114493934908933950 123362900600234014 165441949239281258) (.w4 291261422775374434 52289201910780670 170367606803864458 49047025483448378)) (.seq (.w4 49332099707507222 165722419218944706 165865810946625198 167690308885222162) (.seq (.w4 287180039905680954 71709732935668230 72276880216624642 123639874360512178) (.w4 289288881700670914 289322447026462302 0 0))))))))
def a21 : List (Nat × Nat) := [(2072,3925391258575130447905004645584432568247517201),(680,751385341387064241268184245174375163207686),(425,22931089657025501268824194456997691403),(749,927822344792432657),(85,927847635976314927),(350,927843787685617711),(840,927822345665372207),(2055,2937320354071337290605071860913486253247085520643819139463053027444219532752778301340085286731787)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131661426011868449 353057093910870 159673705109849458 132226897072689598) (.w4 165157034021555126 170367924670632538 170790162810871894 172197374487371746)) (.seq (.w4 130500428640492226 268040475892582390 123923131748650674 65376010276507258) (.w4 213011615419928222 65235770847464630 165159417852796558 170227109773251154))) (.seq (.seq (.w4 172477745768107622 159668271946601246 170645559933865586 132228069516581262) (.w4 131950159373341438 272263352269476454 120966728709280410 273529762030095542)) (.seq (.w4 221735905086081778 229473804277059202 56933470299684878 258609182908028442) (.w4 167693830687622382 170653093224190690 165864355013530366 132224461717312274)))) (.seq (.seq (.seq (.w4 131946272482857402 272263352269476454 258644217175282410 194291953179496061) (.w4 132086172405145730 131663899759021498 112944035741506234 48063847346277562)) (.seq (.w4 355217520395346 41453690995671054 129272376002282654 130119700217927930) (.w4 167693761968149078 291261422878793274 287180065680723554 52147240358056742))) (.seq (.seq (.w4 159671549033385646 218924518422548134 127863888693075127 114630776865361030) (.w4 21464462241237610 495955186486554 52003771308514522 224972820215829050)) (.seq (.w4 170086372284636042 52147240318345302 159814442595061422 272264026509217446) (.seq (.w4 132508243236819690 295162886289300662 277186471312031978 127158315828714490) (.w4 3032356537699398 129272376106749110 118016782855249502 130261575733551470)))))) (.seq (.seq (.seq (.seq (.w4 165582691053277774 291260190122250910 131102195389763170 230181034968679882) (.w4 241018006255374782 127728034721898042 38920596592725686 126174167200598775)) (.seq (.w4 130401428639256198 114496507445972638 281830851319104738 111819540386350426) (.w4 199078333387311378 38916928573343174 167693753465376438 291260190122253882))) (.seq (.seq (.w4 170790162810867298 165864380891730690 52147240358187794 165722419218943662) (.w4 239015332879473346 297311794868855134 247768917448531550 130675129663426230)) (.seq (.w4 497483955766498 199081348678619670 167553015889724870 291261427072704238) (.w4 171212366686393074 8941703299534510 165722419219077518 287180044300524226)))) (.seq (.seq (.seq (.w4 241336289219776154 127156413100794053 164880184678489694 184155005715914951) (.w4 32441346249528334 131668929173723834 65376061697102782 163612340490800198)) (.seq (.w4 259880171177054774 167553015744502474 291260190122250910 171212366686391906) (.w4 159670715709460110 165722419219077518 287180044300524226 241336289219776154))) (.seq (.seq (.w4 123921164572364457 132511691858316922 112945332810354342 167695217911334722) (.w4 205130512518976082 273527189269578642 59186330923638982 65376061757525662)) (.seq (.w4 73742460978858 213014119283359754 52003771148731538 129272388991128122) (.seq (.w4 131526546820503802 159530815905537206 131101005647647166 170089563447824978) (.w4 170788895907844842 241018006399947522 132754672135247950 1200192356163634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20765507716186386 21041459251445886 230176241816371338 273528507930055102) (.w4 271139436536693011 4292628803813410 162206923914150030 41172886001352938)) (.seq (.w4 127162945725071362 164877732252161130 291260190122250978 165723617525042786) (.w4 164175273217562702 65376061654632506 110269808615951430 167696072627263398))) (.seq (.seq (.w4 230176241810608722 287180044300521918 72976499078696622 126312387691749586) (.w4 113930877346054734 165163790056102382 20938659359298126 1205110093713085)) (.seq (.w4 74098418619715074 65093289638037314 270571971379432510 1239761763634946) (.w4 1199170093521881 10062865827307458 225954044001583698 8238093118151002)))) (.seq (.seq (.seq (.w4 41172641197529338 167271558093410894 170649399552184986 218922422484407042) (.w4 74103297850806802 89019732065061482 159814442448916918 132231634349268538)) (.seq (.w4 238483460147187322 165721839473855930 110551292222180962 110269808656457814) (.w4 9645553921890214 260124989717420738 291264996204020974 194151820383326822))) (.seq (.seq (.w4 212588289517654054 145315685214655894 146023401273497762 2181712391379206) (.w4 41589192677326858 206254635570239738 125749747123292342 4441114486312478)) (.seq (.w4 289990232676306454 278594907086982650 171071624864535266 172338305248072438) (.seq (.w4 164175247344736334 109566189906233402 159528659717392574 272261548373114954) (.w4 124063877825368810 112949181061864058 65376061712568934 65094616951229510)))))) (.seq (.seq (.seq (.seq (.w4 165018650222464062 4860561026253074 47781526224962134 71573687832134) (.w4 163611365602302258 45248474883722455 39483593657614370 123923144721891330)) (.seq (.w4 291264996041104058 162766940559052386 65376010159067690 241016893934341190) (.w4 160335479041495710 38633898874180766 268041411153592458 179237258615821470))) (.seq (.seq (.w4 493764477654366 185704578366111750 15134174113498258 240735453234401290) (.w4 129554048758517782 287180069976085234 162486397559052366 142922366288466486)) (.seq (.w4 114632275680891838 129273883590330178 9649406540845726 299670256918532710) (.seq (.w4 211752855082978 230176237371064462 170367924670630906 180327443803869714) (.w4 127163856366666146 142923878069638814 72128257117459390 65374549850787002))))) (.seq (.seq (.seq (.w4 164176780702452798 167693753344922154 171212362352762966 218924518422552546) (.w4 133600072097531338 14711476444798802 9680759662510462 115199138314258453)) (.seq (.w4 142923328374374822 278593708646539266 278876836111946342 288977759671357142) (.w4 129694631553341526 52148464422297686 21182591872863918 160236654960508934))) (.seq (.seq (.w4 198413438248361530 67771562578613837 164738339137068074 287180069937418906) (.w4 86063961400350798 107738062861567902 213009678347341214 177825310553607234)) (.seq (.w4 165019822774624342 57354428721696159 279718096850848558 97044552103562654) (.seq (.w4 65234933537114954 86767648827444426 142923328374377926 59751565848289282) (.w4 55680654 0 0 0))))))))
def a22 : List (Nat × Nat) := [(370,113259563573295),(939,113259563573264),(31,44122113877755515261061787931954323035688896937996),(8,41875225602392196587052094146201485329),(1139,47135925683407767564734950609913887270846408564750),(1319,3925391253922447121639268539872043916943958048),(1166,1148531164543049835),(68,631422265232555049991564173329),(1981,15053448493784833294360),(424,959767842047185183926275969274306668798542616839578755626100191553375189067907104)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 215519367076193 129693570692351446 272261681570190054 52148296889729298) (.w4 59787136838209198 127158955740962397 129694794735885882 218925927176934130)) (.seq (.w4 9644931184135798 132224461749555074 137116486524934850 295909401957700594) (.w4 114493054246652022 165018486921173110 172056804501425762 52987683704607522))) (.seq (.seq (.w4 52565458477848930 170225950099445130 9648826719477730 132224461749555074) (.w4 97884746636008130 53164370107203935 175153338433345405 105345379532082274)) (.seq (.w4 288585713889511230 167553084611562630 171775166277292702 59744685411732190) (.w4 144609360700571922 130257555776672358 170649429662437038 170227191494938214)))) (.seq (.seq (.seq (.w4 94049449270910946 8239832735613866 144049228127080202 9642341215440918) (.w4 228632939802466702 165019118305615502 170649403847155258 165723617525175038)) (.seq (.w4 52846942032960194 211709685334070 52987683698181590 129693570664568202) (.w4 52152003474956374 121810364277752371 221318301282541602 213009150110140682))) (.seq (.seq (.w4 68611851400847578 101825563622574102 113652245865237686 25689022138355138) (.w4 165019732509401186 165723613191803550 41313808124285722 164453230513422342)) (.seq (.w4 127161193625751434 52987683698180218 129693570664568202 2605234978496598) (.seq (.w4 170371038417197454 218922387982847662 215787230683271922 288309564746433786) (.w4 278589989314299230 165723617525175026 52424716763732674 5419997472162918)))))) (.seq (.seq (.seq (.seq (.w4 2609564196339730 132228069516581262 19778490010636338 129694605647351414) (.w4 272265435262689366 232149594518750675 145176145943530698 126179660466819046)) (.seq (.w4 137438766765606935 15129690181275678 255653840627140630 25692213170737126) (.w4 211602681615029914 97041910682296138 111543489888719906 65234929069394810))) (.seq (.seq (.w4 112807820794727246 4294093388582322 275212238066092054 19778494197995918) (.w4 211125561655450 164176200827864546 167693753378082422 129694794735885882)) (.seq (.w4 170790149887696982 241018006399947522 130291765015287886 142362641934523997) (.w4 67210584056337158 135743298314767426 164877410285063350 165864187506922066)))) (.seq (.seq (.seq (.w4 26217587483415314 26538119742166714 211121301815446 44826335342298458) (.w4 288970616988829422 211108381793210 142356937997615438 114494140873383598)) (.seq (.w4 44829341879833350 145177743738339402 207382017128861670 170371038421913614) (.w4 170648158419488358 287180069975823102 241018190970557030 130256580643199054))) (.seq (.seq (.w4 136696516021002242 238629540585217122 213851955789635002 101826676098273946) (.w4 165867563310979190 132231045994451730 248055022443631346 213010133701959310)) (.seq (.w4 112804590933445698 167696072627521954 291260190012281426 135081113330717414) (.seq (.w4 135040667373604809 162905130977533974 165722350499463242 276346560541951434) (.w4 267900833663357546 65235195452919386 129551505983474870 165019822774624342))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170649433912053422 287180044300522242 239042639015218943 137156303829663806) (.w4 2470806764723298 101688047538999886 230179961308908366 110415060168154558)) (.seq (.w4 170226027441230494 170371038427812594 142078469622013922 114491937751765606) (.w4 291260185749556358 258929149493187178 137149041039973001 187400785698553858))) (.seq (.seq (.w4 258894957302189546 230180283361333190 276344558939086270 84938177399163970) (.w4 220328032070993726 164876615571541126 170230300936180306 129557746586686186)) (.seq (.w4 165727156578620146 218924518428185194 171351867187987914 81700102970052051) (.w4 114212799086529822 43984444502384058 159674250618147522 259172446478861766)))) (.seq (.seq (.seq (.w4 167553015889726930 129694790535942814 287180065642455126 171775166316876390) (.w4 288304720112587554 213819229315735278 143064031385814766 165019736892182494)) (.seq (.w4 278598656594219678 142504010678308831 114498118174574398 213858883556411066) (.w4 39767160185884710 48765550452606074 52010071978870130 167553033069728350))) (.seq (.seq (.w4 129694790440784542 171212366686393074 278598656488444518 171351691104291234) (.w4 159675569198403190 272261548373114954 40360510175122154 130395278080281757)) (.seq (.w4 163613830918900806 145601330648256090 167693753373230202 129552816001982010) (.seq (.w4 172338305242960638 86773163727324618 130257774711476190 40365363488168642) (.w4 32871019068071957 142076236287774258 114773412532132498 165582691053276342)))))) (.seq (.seq (.seq (.seq (.w4 144471453523710622 38640942709805670 72413022179066791 194151443517343902) (.w4 32865671833260050 227649843240435714 270290269880124674 62425251806780678)) (.seq (.w4 145034390669034950 124486670070383738 291260190122253882 171212375275933282) (.w4 172338305242963938 132224461799103170 171356394228878966 118152091459423699))) (.seq (.seq (.w4 136449244920088706 140113298860084978 62418925109975418 248056847802634774) (.w4 52007379031365566 140249170030956422 165023503496711634 278598166969782938)) (.seq (.w4 171071616312349410 165864187618202358 130254136982704914 128567490408518407) (.w4 139268732125780130 278593829006673322 2608868521217638 132228069516581262)))) (.seq (.seq (.seq (.w4 162905139567723958 168964243460131954 165864187480838586 140246494360965906) (.w4 272261788725481078 192361726248948306 95069309522086485 238200108185488942)) (.seq (.w4 139119907214004110 174029186542014194 80294025006354030 93664421567858946) (.w4 65234933322155846 114493462314290366 273526729836530854 204706557339701074))) (.seq (.seq (.w4 70525751066746 49048502933454858 168960326197641230 159530815905535514) (.w4 140249169949561278 165582691052622430 278598166969782938 129694794735882978)) (.seq (.w4 171071624864407638 172482556019675894 171775166316876390 52149920481743650) (.seq (.w4 171351802761645742 196262230833139603 231448578606044294 239609480289520358) (.w4 291261345463603862 136628272219886334 0 0))))))))
def a23 : List (Nat × Nat) := [(925,140201558171759),(318,754962436251683351658913289648121327958449861632539104280183866245131),(1217,927822344792571936),(996,7600842265525253693472),(970,1617793460021811851399988533685216947346077596719913560051538312249374)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136624814625066793 134901029412345289 134480973221531094 51021507795686422) (.w4 162200219721209978 238624309447557166 107737895384062578 107034482961615246)) (.seq (.w4 101825559308470886 115197123986655038 81423090306321590 4298740448697950) (.w4 39758497245234614 353314804924474 162909718048210958 164881537744442050))) (.seq (.seq (.w4 170227109775348306 170648158419488358 165723617525175038 218924518428185194) (.w4 171351802761643466 230176241810739090 287180044300521918 283238547235638958)) (.seq (.w4 281547688487849943 241861297232617514 130401338299191254 145595193110629534) (.w4 110557554258151234 213014828088630878 164034535626055718 230176241706929754)))) (.seq (.seq (.seq (.w4 272261788830601662 291260190122382050 170790162810867298 172338305242963938) (.w4 171351867187993282 159104663712272274 302093050971231658 37226197451211258)) (.seq (.w4 37789701455676298 211129856098446 57070114761152102 128146682324386714) (.w4 120966449348708082 168539595724360886 86351092803376874 2467040206981774))) (.seq (.seq (.w4 287180044163683322 175292516861943894 167553015892087374 241018006288273994) (.w4 253257133953422331 187677729277810278 67769410804325038 164876976324284218)) (.seq (.w4 171215656625705546 62564494555553762 171352949531676694 84515496877036214) (.seq (.w4 68612152052352830 211461591779444970 241016924064391254 38634259655987895) (.w4 135463734727999490 93665941946960470 165443370856679230 62562093780111970)))))) (.seq (.seq (.seq (.seq (.w4 170369754126291830 272261866034765246 132228099567587350 171071642084251726) (.w4 48211091916919538 167553015892087374 168819674761990730 283135997451640686)) (.seq (.w4 273524092707086057 197354296091811386 33847368132920990 283102101574588626) (.w4 57074401040474198 164882469655352102 164738343432163990 267900833660605074))) (.seq (.seq (.w4 170371038426891718 144893219389114098 171355247358444890 170649429662437038) (.w4 101830295786332130 144752915645140438 137154826394999830 203437192856935826)) (.seq (.w4 211108663854018 283241172701482762 283097424282060486 175294033019472278) (.w4 62565989258561110 48207015860438470 165019732511756878 278598166969651858)))) (.seq (.seq (.seq (.w4 170653093224321766 172482556019675902 132229551355925094 48242054228282998) (.w4 111540960123492221 114491937597229946 167693753304943750 241018006253150294)) (.seq (.w4 217091499308649339 73818859253207942 93528708989390858 127861032606961418) (.w4 181903850137130358 211130018109766 126738972331802626 223983860898529438))) (.seq (.seq (.w4 273524092452405370 165441949269691258 165582691052622486 218922383825506962) (.w4 230177633362055942 165722818550635966 170226027408857794 170371038427812594)) (.seq (.w4 65381128697651170 128564720065253130 93239898327947174 227648438679702814) (.seq (.w4 70375349880010 4855595968037394 25684666790779102 164738339137068638) (.w4 167693830689722962 170230167850390118 2502056979275322 128565080798469581))))))) (.seq (.seq (.seq (.seq (.seq (.w4 227644289947079134 4996182984295626 278594971548582026 170230167850389050) (.w4 43172287716073018 137152992494163865 160933590915421654 230177753519561030)) (.seq (.w4 170371038426897854 115196741707828846 79028388266182922 208647151195328350) (.w4 130115649937410402 142078366497707794 65235195452919070 2465541113711798))) (.seq (.seq (.w4 132226845437134278 171071629198170190 129553138233447154 126739144269307990) (.w4 171355247358444890 144470676268817855 37228856037546606 258331989992738834)) (.seq (.w4 32025954071151662 43140264354844570 96622627469463018 171778606581353978) (.w4 130115718712726302 107737126568529430 109708361894530274 34836030974790926)))) (.seq (.seq (.seq (.w4 110415060157796294 86345891628910398 218921198306918470 170649425322644226) (.w4 291260185799368674 48206457533436574 130259900758691866 206536672065983238)) (.seq (.w4 144750424730574110 267193770348190318 32306810662227274 34838895783122126) (.w4 117592672063918022 118715359333256238 65515880060094326 114352711895287610))) (.seq (.seq (.w4 86345878742437046 145031568858611782 167553015892087374 129557746719462046) (.w4 171212366686393074 172197559164674018 132229551355925282 48206869856194166)) (.seq (.w4 206571243329457683 196684954363434905 207801313311785870 135604798440016570) (.seq (.w4 109704921823385326 128568645642554358 65093087792663838 81425624437951310) (.w4 115197123986656122 112809444438902186 4298740543193818 39758497245234614)))))) (.seq (.seq (.seq (.seq (.w4 12174756963221562 162903657907815794 52008577409553090 170086372284633678) (.w4 129557746586686182 171212366686393074 241018190970557030 171351867113412686)) (.seq (.w4 159668151686598546 272261548373114954 126738143653204714 65376061696937587) (.w4 213014535997688214 130120206913445926 140246378290418106 170230300936180306))) (.seq (.seq (.w4 129557746586689506 132224461819679334 206536693477118726 109708361894530038) (.w4 27341760839485254 4575409360535758 27656374843805602 138696796995256458)) (.seq (.w4 128847101427129874 161077966249860666 164597507157463566 106612149018922502) (.w4 96622627392786462 213008823706391394 167692211392023618 126315397361013330)))) (.seq (.seq (.seq (.w4 187399522818264394 118153465866160826 110410610660018442 112804590933444962) (.w4 126877480819428218 291261349758571086 171212375275933282 174589821594048590)) (.seq (.w4 2605234950311542 170371038461499790 140249320348131298 191441324487021158) (.w4 32198044850651666 191901872611199469 35680743738511170 112806416353002474))) (.seq (.seq (.w4 90286592844045842 145172710014781542 118151614965817162 165582699645045866) (.w4 171070370884555422 139968399450510098 71320109385162 2604427370102922)) (.seq (.w4 241018006267170478 273528516470313730 272263000072063866 130257873647244010) (.seq (.w4 280669149737455506 199781007336082070 193869869631870114 167553084611564246) (.w4 172338296653155942 169697724989640718 0 0))))))))
def a24 : List (Nat × Nat) := [(1013,42208060065319845797430423449536282682),(1199,15712781902103211901467103402710457213417060155403),(1467,79763375367835511280098949750922043488),(996,927822344994283552),(815,10080986523028287586052684754346080),(734,9334980337937893154848),(228,777482565145745670942839119883),(794,9335110960469028757536),(1205,1846901163807200640531952719363979607078707015508992270093159563272209)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 213009562383487701 145140713676935838 270855075277245470 190914326525840114) (.w4 129414436397717626 108019520668635862 110551292202781738 32162413876156326)) (.seq (.w4 775007558108518 4996350487887878 273524092454109322 165019814114298746) (.w4 291261349760930402 171212375275933282 171354573054612250 130257873531376142))) (.seq (.seq (.w4 230176241710600074 287180044300523270 165722672607989422 61715206644669122) (.w4 127863914601717266 272260569098427966 93805987874017806 213009562383486258)) (.seq (.w4 206958426002625182 59573458932142694 34837710498236122 129414436424713114) (.w4 62562780855082554 60417883862274098 273523478276800534 5598195745489018)))) (.seq (.seq (.seq (.w4 141515777307646933 34833604447899598 70384028811414 162630476464326318) (.w4 233242170910642706 164456769675661778 67772434461266499 140810865815521478)) (.seq (.w4 127861028419082414 281834089782645314 162763135318427914 86063068000622502) (.w4 101826942314155310 204143220922582846 167553015889597006 171775325191082654))) (.seq (.seq (.w4 130257873438048414 230176241817948210 139968631480850182 241018006267168202) (.w4 218921198418071442 291264996191048450 60166931986681035 273524092457123962)) (.seq (.w4 62561329197419634 230176241817948210 144614098082008970 170371038427942802) (.seq (.w4 171212375275937878 218924518422552546 171387051560076746 7530673300768429) (.w4 145882754150237938 213011619808874054 110411903353561138 72270910091888450)))))) (.seq (.seq (.seq (.seq (.w4 14711497918323142 167693753238618518 144648011115859458 72412420674494213) (.w4 14848219702038338 144616567658975262 291264734201712522 241021712848327410)) (.seq (.w4 130256580643199054 143311276658068994 204142374832643974 3175580827583906) (.w4 211466423626176538 164876228971269306 129557746733358650 278598656602477158))) (.seq (.seq (.w4 126171573046024102 171348345205102670 165019822774619822 133210023668523091) (.w4 43983448215199654 248053875652103874 65374773269700122 14426045688127570)) (.seq (.w4 167553033069728350 165723613324710558 126175133425932994 287176432142062342) (.w4 142180489178324994 65233181137771962 97750722175766566 13018640855011086)))) (.seq (.seq (.seq (.w4 167553033069728350 132228091113837214 248055052466458230 52009857233129482) (.w4 13062166088326714 214984860741865509 72411432877889402 162903722240318354)) (.seq (.w4 159812290882245314 165015145465319394 170227182887309982 170790150038295274) (.w4 241018190970557030 174590083544977070 278598656707331526 97321968470229403))) (.seq (.seq (.w4 267755260011546634 13582509927501606 139404749496975782 165164240838922114) (.w4 278598166969651802 172197374487368446 130256580643199682 52007830013808130)) (.seq (.w4 183881874744909794 289996292767812610 284221352876379322 71710721871382538) (.seq (.w4 133072167882792566 139686224368045862 164738279007523414 291260190122119770) (.w4 165723656179879522 126172749820400414 14707477715812782 14425736632277390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132224457504133894 171212482650116838 172236265414270522 108163487987862701) (.w4 137720482406272582 211466423532982042 65374549870188462 129694786054850562)) (.seq (.w4 165723604601872470 14288705666749210 230176241822400894 171348332311156526) (.w4 171212362355251278 171775166313992938 39763376465713858 159671652009443338))) (.seq (.seq (.w4 287176432138001978 93668109654266722 133211526776031038 44411025094416250) (.w4 291261422775370038 172197374485795582 208791088396573578 170367954640765062)) (.seq (.w4 241018190970557122 159671652117451422 287176432138001978 132792501342770018) (.w4 171348332320063906 18655840321900206 124350644204412510 132794270736261006)))) (.seq (.seq (.seq (.w4 291256311653932570 14285316894563010 4721077658255778 52009182928503194) (.w4 174590062111166126 287180044300522242 162903644964160883 33715048865010878)) (.seq (.w4 144897591637116658 177969007333411842 114639534316001190 65374549866253354) (.w4 72270910098310974 49051148765826874 129698097563374162 172056636959039574))) (.seq (.seq (.w4 14288705730712354 4721077457584510 52009182928503194 170649399516929594) (.w4 172201081042965346 65376061788820227 159668890561352386 171211563494480786)) (.seq (.w4 15129715951080222 167693753272959386 291264996190658106 241018190970557030) (.seq (.w4 171351742633941070 288305187169735522 271134866581553574 213009553793288194) (.w4 145034854646877786 171351742673393742 165719983946927734 272261788830603970)))))) (.seq (.seq (.seq (.seq (.w4 129698359558741742 499956966334550 217511057551462346 113513131837033594) (.w4 241579779287745838 124064363250916230 164878410885174206 291260190122122810)) (.seq (.w4 172338305237195458 110551292222180158 125613244362463142 137684014909686922) (.w4 112387858967233834 128289576038633054 272261548373115994 204108746454012650))) (.seq (.seq (.w4 273527511510488306 291260108555493534 114634053728015122 213009562383486098) (.w4 127157525621052062 287315584629407866 2610998702576054 272261548373114982)) (.seq (.w4 287176092794032874 135183784381812251 128565068108074782 127016384370252286) (.w4 39476996670819870 287315584629408494 3588885640839590 291260190080697482)))) (.seq (.seq (.seq (.w4 39200258971867842 170371038417197454 110551292222185442 165019822670550950) (.w4 286052387715976691 113087998707304870 110551292220607674 40924460744644518)) (.seq (.w4 271694440861339477 227086936230264838 285208774449237558 126039099046694474) (.w4 235953526843187366 69884892662795758 241018139430032094 172056843033317814))) (.seq (.seq (.w4 67345750839855934 112944147351799702 167695217911334722 50313744466645586) (.w4 159814442701226518 285916971633286714 129276271608661130 68896332877701011)) (.seq (.w4 234124493547177214 21041459454345806 298161347709961514 284363975806750586) (.seq (.w4 159531056363278942 108018283649503674 213009562383485034 3027095251391134) (.w4 230184509491578262 287180044300521918 284399194577110154 0))))))))
def a25 : List (Nat × Nat) := [(39,1477458164505911794306262023539948322290381876873274703884),(1168,14020102025498757537852),(1027,2687513412525788801651569072435351649608015889),(1712,13825630319),(978,451934365828986160975926833861009862672396),(892,2497963888305871588770946760748362156170485777),(290,42374031005776274520118678208591167504),(2020,1563325809756560343302091117700794831300606822796977766416)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 130788990374191189 131105936421225770 3027391488532370 230180077339090526) (.w4 287180044300521918 129273883590199102 298822121065878174 132505764895721050)) (.seq (.w4 286614564479637542 131663921392061894 110410550556565590 110551292222180158) (.seq (.w4 165019822670550950 124096528312763522 143345386262957825 83390911177627646) (.w4 235951585667126382 124066751118642670 159670595673068110 272261548373115994)))) (.seq (.seq (.w4 101265873629811434 65376061655549922 167692662501215302 40893004285809234) (.seq (.w4 292946501705173823 130393714652153730 295763957228308418 203720149536149150) (.w4 287176092771357630 172056843116290134 110551292222179298 165019822670550950))) (.seq (.w4 33988277558871179 261139790488477218 279161554980507706 159814442565967958) (.seq (.w4 279196756564319802 46522723001245597 279161155468599462 169942649757044206) (.w4 40888288615270850 291264996285682254 172056843116288706 112945332722144018))))) (.seq (.seq (.seq (.w4 213009562383486098 125613244362460762 69880009331346579 143065083686230454) (.w4 125611663793920898 128291109330162254 68330217567752998 213009562383486138)) (.seq (.w4 278630078576791130 263396774314574421 233554607345569738 164882315050557374) (.seq (.w4 272261548373118526 112943889634366186 129273883590330178 125331000584114846) (.w4 34559648717311582 145453227208147174 68190742765834186 286052769773327470)))) (.seq (.seq (.w4 39204279095333598 114632851179243326 129273883590330178 19210781130822302) (.seq (.w4 272261548373118854 273066658299450090 159814442670949358 273145044565040698) (.w4 249883849688026893 19254198819430022 128005184685674441 76006166699326))) (.seq (.w4 251711100327887446 3027391704796990 127158994600927166 165441184615170742) (.seq (.w4 170227105478546010 230181035070005334 287180044300521918 75790433954105402) (.w4 129273883590330178 142185243601343134 276623671824687482 67629978902141362)))))) (.seq (.seq (.seq (.seq (.w4 112804573757905390 170225443399076262 128291109191491554 71007322222957350) (.w4 65376010159065706 167692662501215302 54262175668343378 46515150835355370)) (.seq (.w4 67633337660280650 130397232401157614 112804573809543106 113090013005286558) (.seq (.w4 241021837364108858 172056843145383486 112945332722144034 167695217911334722) (.w4 243871646866281042 184055066171084569 225397347749793617 280709211960577586)))) (.seq (.seq (.w4 273528988930343446 128565067898229870 37929034613458014 351910312871022) (.seq (.w4 224970144337428494 129411966959813922 286052769867438642 165441949274146754) (.w4 128289576038634210 159814442482995638 172056843155480122 114632769534756834))) (.seq (.w4 213009562383486090 287176084240798366 184264004534606610 74270741960390) (.seq (.w4 41589184348356622 184578416630894150 159671549004026594 273523400998192218) (.w4 170371038417197454 215121499784056314 70388349207142 260998868340114546))))) (.seq (.seq (.seq (.w4 40605628134920630 273523882043572310 170371038417197454 173322465793384418) (.seq (.w4 493236213979106 224972781500826782 294074909709109330 248198757776559614) (.w4 165301228960945322 159529858137920226 67345055149265702 110551292186003350))) (.seq (.w4 165019822670550950 273523882043572310 170371038417197454 21603836960153570) (.seq (.w4 40047625835712050 68331892481264234 285908299982504470 112945714989702750) (.w4 291261426928261906 272261548373118526 65376401161786090 213009553793289286)))) (.seq (.seq (.w4 165054925474041434 289998259972410333 74103400933428730 225954670088260582) (.seq (.w4 107175585290978558 217087668176749078 128290529403674206 233942946357249914) (.w4 131105936269050862 291260112717023638 272261548373121730 287178875853673194))) (.seq (.w4 251711074609955971 128705852709478558 287179958301561438 75790433969571646) (.seq (.w4 132121348123330370 112805076476825269 291260190231170206 172373498210881086) (.w4 125326821527064193 172336505619423402 40611495032065706 1155)))))))
def a26 : List (Nat × Nat) := [(719,23295180308849571414445925207181867798130646843408),(1979,304927232459212840426140962005415302266905),(1940,2609467614298808720116426444049187540792893471),(1732,2843663551339790538066899718086991103717384208),(1307,544491834874303343292428569574479494086684),(278,6110856107962248358732560668567162228119568426),(1172,23295180308849571130460003710574152157411242352656),(288,68141540649967990104706495701794050384251843457294161846072287807012992228035639860396043)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 38 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec1916301c5d18b81156e2ab45428a8414ee29b052d8a5a133825f0496092b0e4c1c802d985a90b2015fc2b5053c0a7410dc1e503b706ca0d381a68330033205100238014 else 0x288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408) else (if page < 3 then 0x290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448 else 0x2990531ca6314c52988530ca6114c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488)) else (if page < 6 then (if page < 5 then 0x2a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c9 else 0x2a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca851509) else (if page < 7 then 0x2b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa51549 else (if page < 8 then 0x2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b22563cac7158d2b18562cac51589 else 0x2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a else 0x2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a) else (if page < 12 then 0x2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a else (if page < 13 then 0x2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca else 0x2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a))) else (if page < 16 then (if page < 15 then 0x2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a else 0x2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a) else (if page < 17 then 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca else (if page < 18 then 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a else 0x31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b else 0x32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb) else (if page < 22 then 0x32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b else 0x33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b)) else (if page < 25 then (if page < 24 then 0x33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b else 0x34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb) else (if page < 26 then 0x34946924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b else (if page < 27 then 0x35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6834ce6998d329a6434c66988d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b else 0x35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd else 0x36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d) else (if page < 31 then 0x37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d else (if page < 32 then 0x37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d else 0x3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd))) else (if page < 35 then (if page < 34 then 0x389c7134e261c4b38947124e241c47388c7114e221c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d else 0x391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f) else (if page < 36 then 0x399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f else (if page < 37 then 0x3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf else 0x3aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e951d293a50749ce931d253a48748ce901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f)))))) else (if page < 57 then (if page < 47 then (if page < 42 then (if page < 40 then (if page < 39 then 0x3b267648ec89d903b1e7638ec69d8c3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d53 else 0x3ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d94) else (if page < 41 then 0x3c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb3bf477e4efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd5 else 0x3cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e17)) else (if page < 44 then (if page < 43 then 0x3d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e57 else 0x3dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e98) else (if page < 45 then 0x3e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed8 else (if page < 46 then 0x3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4d3e987d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f18 else 0x3f367e68fcc9f983f2e7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a)))) else (if page < 52 then (if page < 49 then (if page < 48 then 0x3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f0cfe11fc13f807efcfdf1fbd3f787ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c else 0x403c807500e201a4032806100ba016402a8051009a01240228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde) else (if page < 50 then 0x40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f else (if page < 51 then 0x413c827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f else 0x41be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f))) else (if page < 54 then (if page < 53 then 0x4242848108fa11e423a847108da11a4230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e0 else 0x42c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a122) else (if page < 55 then 0x434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a162 else (if page < 56 then 0x43c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2 else 0x4442888110fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e2))))) else (if page < 67 then (if page < 62 then (if page < 59 then (if page < 58 then 0x44c2898112fa25e44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a222 else 0x45428a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a262) else (if page < 60 then 0x45c48b8517022df45bc8b7516e22db45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac515822af455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a2 else (if page < 61 then 0x464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c55189a31246228c41187a30e46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17aa2f445e68bc9178a2ef45dc8bb517622eb45d48ba517422e745cc8b9517222e3 else 0x46d68da91b4a36846ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691aca35746ac8d551aa235346a48d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e46788ced19ca338466e8cd919aa33446668cc5198232f465c8cb5196232b46548ca51942327))) else (if page < 64 then (if page < 63 then 0x47648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c5a38a47128e211c3a38647088e0d1c0a37d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08db91b6a36c else 0x47e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b3) else (if page < 65 then 0x486690c9218a430485e90b9216a42c485690a9214a428484e9099212a42448469089210a420483e907920ea41c4836906920ca418482e905920aa41448269049208a410481e9039206a40c48169029204a407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f3 else (if page < 66 then 0x48ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122f245d48b8916d22d245948ae915922aa45448a69149228a450489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486e90d921aa434 else 0x496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba476)))) else (if page < 72 then (if page < 69 then (if page < 68 then 0x49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749aa934926824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525da4ba497292e125ba4b6 else 0x4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb) else (if page < 70 then 0x4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129f253d else (if page < 71 then 0x4b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896c92d8a5af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225824b0296012bfa57e else 0x4c10981d30326054c089809300a6004bfe97f92fea5fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e14bc0977d2ef25dd4bb8976d2ed25d94bb097592eaa5d44ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e1a5c2))) else (if page < 74 then (if page < 73 then 0x4c9a992d32526494c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6c98d531a26324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c20983d307260d4c18982d3052609 else 0x4d449a85350269f4d3c9a7534e269b4d349a6534ba6964d2a9a51349a6904d1e9a39346a68c4d169a2534426864d0a9a11341a6824d029a0133fa67e4cf899e933ca6784cec99d5339a6724ce299c1337266b4cd29999332a6644cc6998132fa65e4cba996d32c26564caa9951329a6524ca29941327a64e) else (if page < 75 then 0x4dea9bd137826ef4ddc9bb537626ea4dd29ba1373a6e64dca9b89370a6e04dbc9b7136da6da4db29b6136ba6d64daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d909b1d362a6c44d849b0135f26bd4d789aed35ca6b84d6e9ad935aa6b44d669ac9358a6af4d5a9aad35526a94d509a99352a6a4 else (if page < 76 then 0x58dc9e654a42f9a4ffca41d628288c5b1aa0f14cbaf9b5d44b7ed524ac0e5b34ad8d7862c05549aa98976f296c59829f7974bafe054f4bac970dae9952f8b01d6f628f75928a19962228675d6cb1697b7af635e3cbf556fbaf074f38a80166e2fe15892bde54942a31503ab8bd65f2eab5a8ebe1d37d26f6 else 0x5108afe143d2c7f5c50bbe178faa335c28ad9d5fa278b5090aa4d68fac1356b2a289790ac8b57ae9e0d486aa0c5ef8ba913d8a7c250acb479733ad78586eaa154adae1f)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10084 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10084)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 36, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4900) : wantedMask i=outRhs i := by
  by_cases he0_38 : i<2432
  · by_cases he0_19 : i<1216
    · by_cases he0_9 : i<576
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
            · by_cases he7_8 : i<512
              · have h := outPg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases he9_14 : i<896
        · by_cases he9_11 : i<704
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · by_cases he12_13 : i<832
              · have h := outPg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
          · by_cases he14_15 : i<960
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
          · by_cases he16_17 : i<1088
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · by_cases he17_18 : i<1152
              · have h := outPg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := outPg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
    · by_cases he19_28 : i<1792
      · by_cases he19_23 : i<1472
        · by_cases he19_21 : i<1344
          · by_cases he19_20 : i<1280
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
          · by_cases he21_22 : i<1408
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases he25_26 : i<1664
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · by_cases he26_27 : i<1728
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
      · by_cases he28_33 : i<2112
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
          · by_cases he30_31 : i<1984
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · by_cases he31_32 : i<2048
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
  · by_cases he38_57 : i<3648
    · by_cases he38_47 : i<3008
      · by_cases he38_42 : i<2688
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
            · by_cases he45_46 : i<2944
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
      · by_cases he47_52 : i<3328
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases he49_50 : i<3200
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · by_cases he50_51 : i<3264
              · have h := outPg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
        · by_cases he52_54 : i<3456
          · by_cases he52_53 : i<3392
            · have h := outPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
    · by_cases he57_67 : i<4288
      · by_cases he57_62 : i<3968
        · by_cases he57_59 : i<3776
          · by_cases he57_58 : i<3712
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · have h := outPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
          · by_cases he59_60 : i<3840
            · have h := outPg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · by_cases he60_61 : i<3904
              · have h := outPg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
        · by_cases he62_64 : i<4096
          · by_cases he62_63 : i<4032
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
          · by_cases he64_65 : i<4160
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · by_cases he65_66 : i<4224
              · have h := outPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases he67_72 : i<4608
        · by_cases he67_69 : i<4416
          · by_cases he67_68 : i<4352
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases he70_71 : i<4544
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
        · by_cases he72_74 : i<4736
          · by_cases he72_73 : i<4672
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · have h := outPg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
          · by_cases he74_75 : i<4800
            · have h := outPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases he75_76 : i<4864
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2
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
