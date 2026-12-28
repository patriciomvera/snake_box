import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x498124048c11d0468119046010c042c10a0424108041810104000ff03d40f403c80eb03a40e803980dc03640d603540d203400cf03380cc03180c402bc0a7028409a02540940248091024008e022c08001e807101c006d01b0063017805d015404b0128048006c01a00640180058014 else 0x76c1da07641cb07281c907201c707181c4070c1c207001bf06f81bd06c41b006bc1ad06b01a506841980654193064418e063018b061818205b816c059015e0570157053414505101430508141050013f04f813d04ec13a04e413804dc13604d413404c413004b812d04b012a04a4127) else (if page < 3 then 0xa9c2a40a7c29d0a542910a4028d0a2428609c427009bc26e09ac26a09a4268099c26509902630988260097425b0964258094c24e08e423808c0229089421c086c20b080c20208001ff07f81fd07f01fb07e81f907e01f507d01f307c81f107c01ef07b81ed07b01eb07a81e4078c1e0 else (if page < 4 then 0xdc036c0dac3690da03630d8434e0d343410d0033f0cf833d0cd03250c903170c583130c143040c0c3010c002fe0bf42fa0be42f70bb82e50b902e10b6c2d80b5c2d60b542d40b4c2d20b442d00b3c2cd0b302cb0b282c90b202c70b182c50ad82b40acc2b10ac02ae0ab42ab0aa82a9 else 0x10b442c10ac41e106c417105840c102c40a10244080ff03fa0fe03f70fd83f50fd03f20fc43f00f983e40f843e00f603d70f583d30f403cb0f283c90f203c70f183c40f083c10f003b90ee03b70ed83b40ecc3b20ec43b00eb43ac0ea839d0e643950e5038a0e243880e1c3860de0375))) else (if page < 7 then (if page < 6 then 0x1428509142050413b44ec13ac4ea13a04e713904e2132c4ca13244c113004bd12ec4ba12e44b512c84b0129849712584941238488120c47c11ec47a11e447811d847411c84681188460117845a11604531144450113c44e113444c112c44a1124448111043b10e843910dc43610d0433 else 0x18045ff17f85fc17ec5f817d45f417cc5f217a85e917545d317485d117405cd17205c317085bb16d85b516d05b316c85b116b85ac166c58215f457c15ec5761590563158055f157454014f853c14e8538148c522148051f147451c146c51914605171454513144850f143850d143050b) else (if page < 8 then 0x1c106ff1b006bf1af46b51acc6b21ac46a81a9c6961a546941a4c6921a386891a206851a0c68119dc67419cc67219b8668199c66519906631988661197c65e197465c196c65a1964657195865519506531948651193464b192864818cc63218c463018bc62e18a862918a0627188c620 else (if page < 9 then 0x1f0c7bc1eec7ba1ee47971e587951e507901e3c78e1e2c78a1e207811df07731dc076f1db87691da07671d987651d7c75d1d547511d3874c1d1c7441d0c7421cf873d1ce07341ccc7321cbc72d1ca87291ca07271c8071f1c7871d1c7071b1c587151c507131c4870f1c3070b1c24707 else 0x23508d323388cb22b48ac22ac8aa22a48a8216082b20a882920a08262094824208c8222084820207481a204c80f201c8061ffc7fd1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47ef1fb87ed1fb07eb1fa87e61f947e41f6c7d81f547d41f487cf1f387cc1f2c7c91f207c61f147c4)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x27e49f527909e1277c9de27609d727549d427349b926e09b626c09aa269499e267499c266c99a2660994264c983260497c25ec97525c496e25b096a259896425789542544950253c94d24bc92d24b092b24a891e247491a2464917244c8fa23e48f623c08ed23a88e923908e223688d7 else 0x29d8a7529d0a7329c8a7129c0a6f29b8a6d29b0a6b29a4a68299ca662990a632988a612980a5e2970a5b2968a592940a4f2938a462914a432908a412900a3f28f4a3c28eca3a28e4a3828dca3628d4a3328c8a3128c0a2f28b8a2b28a4a242844a0f2838a0c2828a08281ca062810a01) else (if page < 13 then 0x3450d053410d0033fccfd33e4cf833dcceb33a8ce63394cdb3358cad32b0ca53290b312cc0b2f2cb0b2b2ca8b292ca0b252c90b232c54b142c40b0f2c2cb0a2c14b042bfcafe2be0af32bc8ace2b34ac52b10abd2af0a8f2a38a8d2a30a8b2a28a892a1ca862a14a842a00a7f29f8a7d else (if page < 14 then 0x3c80f1b3c58f083c1cf033c08f003bf0efa3bb8eed3ba4ee83b70edb3b5cddc376cdda375cdd63754dd4374cdd0373cdce36f4dbc36e0db736ccdb236b4dac36a0da33688d7435ccd7235bcd6e35b4d6c35acd68359cd663564d583550d53353cd4e3524d483510d4334fcd3a34e4d15 else 0x40a102740990234089021408101f407101a40150044000fff3ff8ffd3ff0ff93fe0ff73facfea3f7cfde3f68fd93f5cfd33f44fc53f10fc03efcfb23eb8fad3e94f983e5cf923e44f7f3df8f7d3de8f793de0f773dccf723dc4f633d88f5d3d70f583d4cf443d0cf423cfcf3e3ca8f25))) else (if page < 18 then (if page < 16 then 0x45b1161458115f4561152453d14d452513444cd13144b51264491119445d10d442910643f90f343c90ee43990e4433d0cd43190c5430d0c142f50ba42e10b342b90aa42a10a742950a1421d086421507e41f507c41e507841dd07441cd07141a906941a1065419105f417905d4169059 else (if page < 17 then 0x4985260497d2584949250493924c490d242490524048e923948e1237488d221487d21d48512134849211483d20d482120248011fe47f11f347c51f047b91ec47a11e1477d1dd47511d347451cf472d1c747151c346e51b746d51a9469d1a5466d199465d18e462d189461517d45ed16e else 0x4ced3394cc132e4cb132a4c893204c7d31e4c613164c5130b4c213074c192ff4bed2fa4be12f64bbd2e94ba12e74b952dd4b612d74b592d54b512cb4b212c64b112c24ae52b64ad12b24ac52af4a9d2a44a8d2a24a692984a592954a352884a1d2864a0d27c49dd27449cd27249a9263)) else (if page < 19 then 0x50d543450cd43250c543050bd42e50ad424508d4225085420507d41e507541c506d41a504d411504140f503940c502d408501d4014ffd3fe4ff53fc4fed3fa4fe53ea4fa53e84f913ba4ed93b54ec53ac4ea13a44e8939c4e693934e4537d4ded3714dbd3644d8935c4d593544d21346 else (if page < 20 then 0x53fd4fe53f14f853c94ef53b94eb539d4e0537d4de53614d7534d4cb53254c353094c153014bf52f94bc52994a552914a3527d49e527549a5265498525d4915241482520548051fd47e51f547851dd47651c947051b946d51b146b51a946351894575155454514945050ed43a50e5438 else 0x587961b5865614584d611582d6095821606581560257fd5f657b95ea57895d757255b4569d59f56715995661596564d591563558b5625588561957a55e157755d957455c9564556155654f953b54e953454a95245489521547d51e546d51654555145449510543950b54295055411501))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x5c657115c4170b5bf96fb5be56f35bc56f05ba96e95b916da5b616d65b496d15b396cd5b256c75b196c05af96bc5aed6a95a7d69e5a7569b5a696965a496915a4168d5a2d68a5a196835a0167f59ed67859d967259c566c597d65e594164e5915644590964158fd63d58f163958dd622 else 0x602d80860157fb5fe97f95fd57f35fc57ec5fad7e85f9d7e55f897de5f757d55f497ce5f2d7ca5f217c05ef57bb5ee97b25e997a55e8d79b5e697955e4178f5e297875e197855df57795dd976b5d9d7635d517535d4174f5d157435cf97375cd972b5ca57275c917235c8571f5c7971c) else (if page < 24 then 0x64d192c64a1927647191b64659176459915644990b642590663f18f863cd8f263a98d863558d463498cb63118b262b98ac62998a2627989c626589562358896221887620987961d987561cd87161c186c618d8626185860617185a6165856614984d612d848610183b60c582c608d812 else (if page < 25 then 0x699da666995a636989a5d6971a59695da54692da426905a3d68f1a3b68d9a3368c9a316895a216879a1c6865a136841a0f6831a0368019fc67b99e667959de67159be66d99b366c9998665d994664198f662598765e997965d197265c196d65b1964658595b655d956654994964ed935 else 0x6dd9b746dc9b706dbdb6e6d99b636d85b5c6d5db566d51b506d3db466d15b436cf5b3c6ce9b336c89b206c79b136c45b0d6c25b086c19afe6bedafa6bcdaee6badaea6b95ae16b79ad16b31ac26ad9ab56ab5aab6a95a9c6a3da846a05a7d69f1a7869d5a7269c1a6d69b1a6b69a9a69))) else (if page < 28 then (if page < 27 then 0x70f5c3770d9c3470c1c2f70b9c2b7099c257091c1d705dc11703dc0d702dc097011bff6ff9bfd6fe9bf96fe1bf66fc1bed6fa9be86f7dbd66f45bcf6f39bcd6f31bcb6f21bc76f19bc56ee9bb46ecdbb16eadba56e85ba06e7db9b6e65b966e51b936e41b896e19b856e09b7f6de5b78 else 0x7471d1a7465d167455d107435d0c742dd0a7425d0873f9cfd73edcf773d9cf573c5cf073b1ce57385cde735dcd37341cbf72e5cb772d9cb1729dca67295c9b7249c91720dc8171fdc7d71e9c7771d1c7171c1c6f71b9c6d7191c62717dc5d7171c5b7159c55714dc467111c427105c40) else (if page < 29 then 0x7841e097815e0377fddfe77f5df877dddf377adde77771dda7759dd57749dce7725dc876fddbd76c5db076b9dad76b1dab76a5da87699d9a7661d96764dd8e762dd887619d8475f5d7c75ddd7375b1d67758dd617559d557551d527525d4774f9d3974bdd2e74add267495d227481d1e else (if page < 30 then 0x7d41f4b7cd5f347c9df267c95f247c71f137c45f0d7bfdefd7bedef17bb5eec7badeea7ba5ed77b4ded17b29ec77b15ec37b09ec17b01ebd7ad9eb37ac9eb07aa9e9b7a5de967a51e917a29e877a09e7a79b1e6a7989e567929e477911e3d78e9e3778d1e2e78b1e2b787de1e7859e12 else 0x825a08581de07581d207381ca07181c206f817605c816603f80e60308062014804e012804600e8032008801e00680120038009ffd7ff1ffb7fe1ff77fd5ff37fc9ff17fc1fef7fb5feb7fa9fe77f99fe17f1dfc47ea1fa17e81f9d7e6df967e31f877de5f787dd1f727dadf667d7df5e)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x88aa223888a21c885620f87c21ef87b61e987761da873a1c9871e1b786d21ab866217f85de17685ce17285c616f85ba16c858615f855614e852a1468516144850614084fe135849e123846e10e840e0fe83f20fa83da0e783960e2836e0c082f20b482c60aa829e0a6828a0a18282097 else 0x8dc636a8da63688d9e3668d963648d8e3618d8235a8d663528cea3388cce3268c8a30b8c123038c0a2ff8bea2f98bd62ec8baa2e88b662b58aae2aa8aa22a78a962a08a762998a3a28c8a2e28a8a2228389fa27a89de27589c225f897a25989622558936248891e23f88f623688b222b) else (if page < 34 then 0x921e47e91f247a91e247091a6464918e460914244d912a448910243890de43690c642b90a24239052412903e40d902a40990163ff8fea3f48fce3f08fba3e48f8a3de8f763dc8f6a3d28f163c38f0a3c18f023be8ef63ba8ee63af8e863918df237b8dea3798de23778dda3748dce372 else (if page < 35 then 0x97ca5f1979a5e597925dc976a5d9972a5c796fe5b296aa5a7969a5a3968259f964658b95ce56d958a561957e559951254094fe53194c252c94aa528947e51e9472519942a4fd93ee4fa93de4f693d64f193b64eb93964e4935e4cf93124b692d24b2929e4a5928a49c925a493924a48d else 0x9ee27b49ec27ac9e9279f9e7a79c9e5a7909e3a7899e0677e9de67769dd276f9dba76d9daa7699d9e7659d8675a9d027359c4a7119c2e70a9c267089c0e6fa9bce6f29b4e6cb9b0a6b99ae26b79ada68f99c66699966621988261b9866618983660b981a603980a5fe97f65f997d65f3))) else (if page < 39 then (if page < 37 then 0xa47291ba46a919a462913a446910a43a90ba42a902a3f28f8a3de8f6a39e8e4a38e8e2a3768dca3668d8a3468cea32a8c5a3028bda2ea8b9a2e28b7a2d68b2a2c28aca2a68a4a262894a24a890a23a88da22e88aa21e883a20a881a1fe87da1da850a11a841a01e8019f627c79f127c2 else (if page < 38 then 0xaa1ea86a9daa74a9cea72a9c6a6ea9b6a6ca9aaa69a97ea5ca96ea5aa94aa43a902a3fa8eaa38a8dea36a8d6a28a87ea1ca8629daa7529bea6f69b5a6ca9b0a68e98ca62e982a5fa97da5ce971a5b695da55e955a54e950a53e949a50293ea4f6938a4da930a4ba929a49e926a496921 else 0xad5eb55ad46b4ead32b48ad0eb3dace6b38acdeb21ac7eb1dac66b18ac56b14ac4eb10ac3eb0eac32b07ac0eaffabeeaf9abd6aebabaaae9ab96ae2ab86adeab72ad1ab3eacdab26ac7ab0eabeaadaab2aac2aafaaa2aa7aa8aa9faa76a9caa6aa99aa62a97aa5aa91aa42a8faa3aa8a)) else (if page < 40 then 0xb026c07b01ac05b012c00affebfeaff2bf8afd6bf3afcabebafaabe8af9ebe6af8ebe2af86bdfaf6abd1af3ebcaaf22bc4aedebb6aed6bb4aecebb2aec6bb0aebebaeaeaeba8ae9eba5ae92ba3ae86b9eae76b9aae3eb8dae2ab88ae1eb84ae02b7dadb2b6bada2b5ead76b5cad6eb5a else (if page < 41 then 0xb356cd4b34ecd2b342ccfb33accdb322cc1b2eecb9b2decb2b2c6ca9b2a2ca7b29aca4b28aca0b276c99b262c8db232c8bb22ac88b1eac75b1d2c72b1c6c70b1b2c6bb1a6c62b17ec5eb176c58b14ec51b12ec49b122c43b0cec32b0c2c2cb09ec23b07ac1cb06ac19b04ec12b02ec0a else 0x2d49b386ce0b37ecdeb376cdcb36ecdab366cd8b35ecd6))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2637 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 13, refAt (2624+i.val)<11594 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2637) : refAt i<11594 := by
  by_cases he0_21 : i<1344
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
      · by_cases he15_18 : i<1152
        · by_cases he15_16 : i<1024
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
          · by_cases he19_20 : i<1280
            · have h := inPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := inPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
  · by_cases he21_31 : i<1984
    · by_cases he21_26 : i<1664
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
          · by_cases he29_30 : i<1920
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases he31_36 : i<2304
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := inPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6540, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2637) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6540, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 370641433385838897 56789387225535418 365148793149005766 352202357204756787) (.w4 114211772643089378 62285235800973542 303790400664834950 106471202247083846)) (.seq (.w4 3030930632283546 105634796089573378 59326274080933506 109144497216623518) (.w4 96205393022751766 66368869318723150 225675995658430766 311391114039334822))) (.seq (.seq (.w4 110701319724406422 371059909335787290 176279096841933754 166145980318814990) (.w4 16823466638253834 56790512216770014 166285562478403526 303359658300221666)) (.seq (.w4 99688646932899978 82967856884419362 315326304892946002 283806282895395406) (.w4 124632548842999546 73679393344127390 222155613751941858 304776216102636854)))) (.seq (.seq (.seq (.w4 134626662616335350 52848423689196146 106476643809691286 279578463379595282) (.w4 368244712914359706 370641433385828438 238174271044916102 89723024650734210)) (.seq (.w4 311391169917945426 118999183808203794 58487681573390398 279580387448523910) (.w4 286191415679452822 368244712914359706 365152671339970646 120517730785241382))) (.seq (.seq (.w4 279578686481572202 55250706363361527 175852889992141250 303359658329972490) (.w4 225682064462293130 278315725570510542 279580387522579886 166285562637263290)) (.seq (.w4 360791715435751650 368954567928647098 138283114601714566 276173380018836086) (.seq (.w4 120123021904781714 304637556301995786 642456438902478 45531904164168730) (.w4 311391114196093954 368387022310677130 166005242830459662 174734862740427378)))))) (.seq (.seq (.seq (.seq (.w4 224689622820524906 68048832834509066 202454070506752958 286191415645111934) (.w4 368244712914359706 365152671339970646 120126908929059047 190638227934125834)) (.seq (.w4 279582483232263606 81707386126173266 355999546617040502 116605207610468586) (.w4 299420194262158766 303790400731293926 224835020541984978 104644857448302646))) (.seq (.seq (.w4 56789386934556282 166285562478403526 303359658300221666 301819293315868810) (.w4 118684664330394698 108165962058504158 117167637733121098 279580086629110662)) (.seq (.w4 72842888160677722 286191415679456278 45535077078771850 203445542320285946) (.w4 171633140522487222 279580090990793606 368244712914359146 303359658346611166)))) (.seq (.seq (.seq (.w4 286191415679456278 107596478439860362 288725064268319022 368532381142945378) (.w4 103660047261306582 303790400664834950 106470592154768206 213007376273839126)) (.seq (.w4 213217251361246 311384993897579534 60173490559586926 108729186686010954) (.w4 202454070651068134 107882292406590514 370915435328637886 138280520300824462))) (.seq (.seq (.w4 303359658300215926 56789387089488166 368250893312401350 116714777757422346) (.w4 355996716192701674 52536769071619850 109711372734628646 289855495242326586)) (.seq (.w4 54255833018342882 94223759191513714 57070170401081870 92819210625287762) (.seq (.w4 45538080387304450 38925179341179922 368383706685709362 202454104764519154) (.w4 224694261568964494 171493858752530046 174734123900277638 59322464141775722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 229621946120604334 166285562478398458 303359658300221666 368813907966634122) (.w4 102248871477815527 114211222813090562 108730453905187450 360782039708146402)) (.seq (.w4 45811141517713810 171359048447233078 110973122374079090 368244712914359706) (.w4 175860749502054486 311354822857402506 108723195225250062 110697806666341046))) (.seq (.seq (.w4 370213453124666498 110979822546392086 194580897381034214 138283853256397702) (.w4 70461428929142 286191415679459758 370960145828096138 28359800154559669)) (.seq (.w4 315753976263680046 130114361542773010 211746893480660682 123078595124858094) (.w4 225538686499096462 104921582337070010 171634746655445918 166146959508050830)))) (.seq (.seq (.seq (.w4 138279918968705870 71981847351926 109144144920388014 96199594599188538) (.w4 365148780366071374 50595540678450954 79449866266152422 87612748172692454)) (.seq (.w4 28362574796753226 52571759184251886 137015476324861402 103656332105551674) (.w4 180782408516701242 113786291715775154 74103808927406774 370643495173295854))) (.seq (.seq (.w4 166006222083003142 173745736067125874 368244712914359122 13862786488008790) (.w4 87899819279975902 229621946120604334 304461683894848506 227083469334882338)) (.seq (.w4 7112829055863742 187820511239538978 132225058675295990 271417776220737274) (.seq (.w4 58339320319252930 76220381836941818 311391199979439706 19776917831751850) (.w4 303783266909232678 16818355499110234 303359658343072738 286191415650879126)))))) (.seq (.seq (.seq (.seq (.w4 370636077845515398 365148780359919842 9781438192591275 36668173768264714) (.w4 108158497344391670 313502339821013582 166003056868397966 138279914672821070)) (.seq (.w4 231762678370079350 286615255949052577 30058434094769942 166004942183404434) (.w4 71981667128138 286191415679459758 204706037963464659 56790512504474642))) (.seq (.seq (.w4 94199665838596038 310543734215740130 107596273111476322 286615930440196850) (.w4 229194322159668986 170930900437113002 184019903267672822 166285562580112134)) (.seq (.w4 105492001154730670 59327991993927278 304911211204642382 279586258744970802) (.seq (.w4 337110217097810822 105764551171835562 279580404523275166 286191415647471298) (.w4 270684476059885586 130932369030586746 107595715007284066 370917685965038322))))) (.seq (.seq (.seq (.w4 129841433647585450 74665040946200938 233984890078038998 166146959508048822) (.w4 174031162153443770 56789387034955610 127869313322524614 303223027140733222)) (.seq (.w4 286658222864146186 57076333746660021 98445884144419350 134898216276658794) (.w4 251716662580154030 250584032405563662 173745804686070538 211320562187703146))) (.seq (.seq (.w4 58337486526026478 60450747880248210 193444066559857930 107880359457002322) (.w4 106617905231237746 184016544620812062 112810350549206678 368250949197177306)) (.seq (.w4 286191415647472574 286615526441159898 189546744735142790 14290384880868997) (.seq (.w4 166285562557567602 303359658313066722 80688866617534602 314762001974233194) (.w4 189509808015085230 189544115886952042 0 0))))))))
def a0 : List (Nat × Nat) := [(2621,76775644910512728305147932),(2127,5111761493604513460562556853911564),(1810,25590215017639225631332084664366088199),(2633,788224497957732397),(2568,42014341632660520386797599),(2154,58034785530423645846372397),(1646,23295503717300463571331080897533955842633554460703),(2635,240183641620323354262555058183),(2036,58034785728582029450674221),(2584,3488886446570751242283939411632157),(1346,4305799079844051934353567974946259315400440954160929100514996978622698367889806744470421957222408)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74666441101872597 184020714972842966 107880664435461054 79639585822494) (.w4 166285562459267502 134624141480756886 58344435735011754 370636077845515398)) (.seq (.w4 368250781738147594 37093049346594059 103097565477276690 110138369790253458) (.w4 166285562567659262 71981544188130 56790512250069422 303223027142959046))) (.seq (.seq (.w4 175860023919447350 27239916446394506 75789599694881174 132232476083816686) (.w4 135044614532566774 170366262607941226 184019903231234798 13018443441574514)) (.seq (.w4 59330109143843294 134624141480757934 118994733964009898 304911210992443346) (.w4 175860023997697586 115797552060770442 130956948049298061 209769241526209498)))) (.seq (.seq (.seq (.w4 62704884066621738 82261270290434798 15277699323072174 250590749626534862) (.w4 176138204733712458 174871635996512878 1197881418121326 189511774882169938)) (.seq (.w4 174027807795777130 166143897250762586 208224367741960194 134618940292009430) (.w4 127869313322525098 365148780442495270 75789599745875722 75648866446575854))) (.seq (.seq (.w4 200481044248333294 58908141534250854 106332375872118406 314762001957718122) (.w4 189509808015085230 124628949383057002 58339221633173578 107880664434807710)) (.seq (.w4 174031175193007902 70882147635034 65515158458016174 304911211204642382) (.seq (.w4 134626645738982962 286615526431596970 112847424745316106 319124765324544249) (.w4 19355401232000306 18085323552129890 229198269216132122 303787256811033502)))))) (.seq (.seq (.seq (.seq (.w4 71004195488600906 127868742039702190 132224792600848678 56931189684117258) (.w4 92536627382389326 36802868254941818 365152916253776718 166285562459918958)) (.seq (.w4 75650395500423394 107594739783372394 16122703886353182 108158681915001814) (.w4 14429627968201458 350513494456075534 288874464489446494 286615526431591558))) (.seq (.seq (.w4 175855393960169202 138283853256395674 70882335724150 127906503679353262) (.w4 175855424078941285 361246480531531914 304911258519279485 107880651545585690)) (.seq (.w4 166285562557573258 361347166315587810 303226059154460002 138283114362114950) (.w4 56789387223044726 184827616132669382 286658317529712718 206676517268688413)))) (.seq (.seq (.seq (.w4 128997184525632590 175855088839102038 71981507223306 286191415647478190) (.w4 110411830532803895 284925603040266682 199498806586051710 114069759425189618)) (.seq (.w4 119002851554167982 279580086725710726 368244712914359118 71981508788334) (.w4 286191415671726510 119032633099495562 175855436911414449 199539106411260042))) (.seq (.seq (.w4 110130247978257717 199498325517606974 59324753444937682 370643319142942286) (.w4 112529236416564535 62279583458337350 111678575339707346 199499021237818778)) (.seq (.w4 175856729537978322 303790400722244494 368244712914359146 59330109143842902) (.seq (.w4 370643319142942286 370776698122898994 279586164074286670 137577288050316699) (.w4 250594125358506566 171640652257110090 166143897259938694 138279919088901898))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71981847351926 311352447820177838 108160975435929410 45817687016805406) (.w4 74385700508471114 303225775749008342 16827400805749638 56789387162615810)) (.seq (.w4 171358678884097990 368244712914364554 308714211309950363 106619722235707798) (.w4 369791236116127806 194578324537936998 171634596282836798 279580090990793606))) (.seq (.seq (.w4 166285562460053946 303359658346621154 286191415679452822 119032633099495562) (.w4 118712507551393985 117871230926658186 303790400731286870 368244712914359114)) (.seq (.w4 365152147406785246 110133936463514678 48769480466042450 35685236478645386) (.w4 128848956828484886 16826661965730694 97892180953204082 185045756374353486)))) (.seq (.seq (.seq (.w4 16823659671529569 367160066322137090 107033173023066349 149397377256198254) (.w4 150664053416726670 152352963407713082 155167790486327550 157841888667177286)) (.seq (.w4 159530467946467466 160515596006658150 161500728361160774 162345127522537518) (.w4 163048789195034646 163611721969242114 163897603718713318 164456095360552918))) (.seq (.seq (.w4 164596815680835522 168538290105159602 35684033804439854 166004624474313618) (.w4 171634437408363274 34978632678314266 76218543604432898 232050440919123546)) (.seq (.w4 314761705558445685 232009574346331514 31323228874287298 356695017980438) (.seq (.w4 140668453531488166 56655040537496074 143486153709388858 140113672553439886) (.w4 139690090026568606 58338942430283402 225537466746865522 176278933385451762)))))) (.seq (.seq (.seq (.seq (.w4 279580090990531338 173749687176733114 69878162330948434 174730374505760334) (.w4 138279918956647306 138982515455890318 166286614693089122 176707154605969258)) (.seq (.w4 370643318976878974 118996129929694138 102248449391693362 111256469984446770) (.w4 114069450430425110 112526496139778542 303785160769214314 71865702355786))) (.seq (.seq (.w4 56790563782992302 127863639644512198 352417117438966 311385011082822874) (.w4 304911245530827778 166285562557567878 365154724482328602 213994784075917538)) (.seq (.w4 369365575037692058 250164186523967810 361212069016699442 303790400731287974) (.seq (.w4 368244712914364554 118996903040461094 115196071693816231 369506647290875334) (.w4 111677222362219082 138283114425421078 70461428929142 84664910123966894))))) (.seq (.seq (.seq (.w4 286191415645118418 127864859432265866 56931188721814838 310539795730732934) (.w4 171354886617500078 102952408423934090 110418405933484463 87330882216200410)) (.seq (.w4 12740159538530602 106610921717962106 304911146575399342 208224406277923022) (.w4 173889698970276462 368244712914359122 303359658301784174 286615225861605826))) (.seq (.seq (.w4 365152147406784150 118997448530266990 319124778414416079 19354800091375882) (.w4 499047300137478 245940498249484918 69457251272163738 311391170119011354)) (.seq (.w4 289010679456795090 176138204553484658 173745499738149786 7394054798250834) (.seq (.w4 71004195609051138 102952803568650690 38913952135712054 171356909685640294) (.w4 344297306 0 0 0))))))))
def a1 : List (Nat × Nat) := [(957,49851972572963885329739076185360670732),(538,1094414559602607097991404929082),(908,7084324396771857399853),(2566,594263813476464301354588160045),(2154,628946081926391693357416554541),(956,5152326303141000819537950825357340),(2036,14758480732592253690001),(1417,628926134576454964996024672301),(845,76773135941615980913360941),(2608,3488886435991986188329134797856780),(1129,72541895572964778801889325),(619,90392676324568647150322161119984328768),(2099,51989676744935993497722908),(2626,223800723310756596614908104144799890854507013792777469355821998084)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 279586258554661129 59324753467613138 175862802762892878 66790174549715082) (.w4 71715253229261790 111963322814108410 193453283497148778 74531600530738302)) (.seq (.w4 353465610405219286 158966324111417550 105627116507957606 107880651549905670) (.w4 303790400722245406 138279893318696962 60870774385349238 365152147406784326))) (.seq (.seq (.w4 129095093781604646 352058707719428334 242144035152662098 48626290548475110) (.w4 117874507807131714 35686138421644890 128854471622591766 279580090990529910)) (.seq (.w4 16829367795257178 303359658346612082 286191415681025686 202032638788610186) (.w4 193444006321261810 366554548782048098 166146959508050822 166285562459266826)))) (.seq (.seq (.seq (.w4 61863383934240114 106619958336366606 56789387089479746 127871246292819910) (.w4 123648915271887027 365148780443150514 119004556813478114 120095449600429618)) (.seq (.w4 224831365424686018 279586258563568750 365152147406784150 224556238359537431) (.w4 102671706519308586 89020226187888210 122099278271938966 361487539558485354))) (.seq (.seq (.w4 171349290117700550 166285562557567878 71865555953890 286191415681032622) (.w4 222214305327242 270718839194323970 123219740564586902 175853259371911542)) (.seq (.w4 173749700321938426 166285562460050278 59327734124583154 368250781840901710) (.seq (.w4 352057097066056662 117174990791157527 368245005184739094 365146705844182794) (.w4 370636077672376334 271564015520229555 49055546987320198 271599311728869378)))))) (.seq (.seq (.seq (.seq (.w4 271556744354139977 279586258739860358 122098294714181399 181202817054876230) (.w4 250171917427876166 171630765094404658 279580090990793606 166285562460053946)) (.seq (.w4 71436059224290 56790666865484206 271447467512635334 125329965442605129) (.w4 107459126294151626 45529017841295806 10352003233680402 1207012764487086))) (.seq (.seq (.w4 104502952001480882 70882275696394 370635467890041262 225535027196792118) (.w4 286191415645113906 238174026234669194 303924343591733878 127165797650467406)) (.seq (.w4 190640174450413098 115201431733077074 176138333351251222 303790400910461850) (.w4 95077431186096338 365152147406785198 279586241329006867 123649168661719251)))) (.seq (.seq (.seq (.w4 28365816568848138 138135234256120042 366560514612858106 103945855753585746) (.w4 175860354467564418 138283114416376730 13018443501605494 71981544178142)) (.seq (.w4 286191415679459758 192039924919937162 368525224794754306 295732931431828878) (.w4 368523525003217198 30473190365400706 1197456462259946 18085323469952338))) (.seq (.seq (.w4 499047300143754 245940498249484918 109004485500010906 108869950147207750) (.w4 102957961952171610 105766299191813910 109144205166057718 104926654694238222)) (.seq (.w4 175856729576772358 166145671081825166 174027206771416842 166285562460050278) (.seq (.w4 16818527149828322 69877973579661314 56790512243378146 127871319307263942) (.w4 361487624684670262 175862781127632922 369972204809562250 171351592410614885))))))) (.seq (.seq (.seq (.seq (.seq (.w4 271806605082039174 306428993656915022 106610921717956970 271837944220819518) (.w4 10769787449183342 352908978033200202 279580090990532134 96195961083858778)) (.seq (.w4 109153065778742862 111228571219993050 19354074075564230 18085323552129890) (.w4 499047300139314 245940498249484918 109004485500010906 95781363730162246))) (.seq (.seq (.w4 176278933501187770 166005255715623694 174730902682014322 56790512243381098) (.w4 352902393921216454 279580387463466066 368244712914361002 360791840839510154)) (.seq (.w4 112487108309093686 308715512776694746 166145980318814990 174877472857071370) (.w4 109997585086484314 112529227976050887 107594739736054902 311384993726799374)))) (.seq (.seq (.seq (.w4 12740159416241170 106610921717962106 166146959508048310 174031162153443770) (.w4 304911155432197150 138281911931179910 369939631777583734 370636077897551158)) (.seq (.w4 229198363705379255 96196755561845510 94226310502357374 365152890469680722) (.w4 111958980636084423 114214963671799918 106614697170247182 311384993727187142))) (.seq (.seq (.w4 108721099189849214 1196584569087722 110982279280135242 360791840944103898) (.w4 104502951784549686 138283853256397426 286191415932818038 365152671339971038)) (.seq (.w4 39202087553837350 110130248117718842 52851116888490862 289711055672115202) (.seq (.w4 224831799452438090 134479899449428046 368248372150601366 279578922696120702) (.w4 75753150669460358 134760210579917138 130113004391959574 116466733393444970)))))) (.seq (.seq (.seq (.seq (.w4 224831365378936146 224694282914042990 303786939017792422 166285562459919182) (.w4 70882004904162 56790512216777134 134479899449434054 229618578932436554)) (.seq (.w4 370640707876359162 206679167196496987 137152872270466286 102952644575038802) (.w4 180786295462103938 1056130478840498 289712047563541666 370636077764775662))) (.seq (.seq (.w4 107880651545581950 138279884706617118 52847019562177142 56789464472027138) (.w4 330357381752233926 117449057124943918 370783876077651234 233979740257590546)) (.seq (.w4 107880660139709198 138279919066354290 71865883234934 56789799252205998) (.seq (.w4 127906503679352774 123219444529171817 370816629736805254 303616623295275477) (.w4 349807230211130186 190208964272917438 127871267481523478 56789387140469638))))) (.seq (.seq (.seq (.w4 368250421137186758 349806726466873638 175855393797770994 368250421057497226) (.w4 66645704509597990 231589736982580714 123218271728373366 353044187936400126)) (.seq (.w4 359374871224323790 367399416075191934 358670337655505234 127863227249919058) (.w4 107880651550167814 166285562580115210 52847921169246434 56789387162615810))) (.seq (.seq (.w4 370635463721295814 230887136087805491 358846764745594 105765341377275198) (.w4 279723263827314362 311384993727058910 261843581221800978 21041978981155830)) (.seq (.w4 105626107306118486 166003159771321226 174871661743772274 37366797598134106) (.seq (.w4 71865581634750 65515158458016174 107745690895189582 127863364788889894) (.w4 204246765303563902 114912926155741018 169943744919702890 281304859567135458))))))))
def a2 : List (Nat × Nat) := [(1929,628925529596896696084860362797),(2612,479159780644095188395521928496638696464412),(2604,517271405820369934715849512608481732173831),(561,49693899342334597419005313962956521959315714080800),(2633,94563167895597),(2485,279803768170712943503526322192),(908,628946081852483094032773660717),(345,39880389721127548894931571526288646172),(1998,1834955693790766163648966023358437027567553452792515507389599682692646056518653205276114036220007221385297924)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 56507499848473873 117167719353619734 166145671111316358 166285562459135754) (.w4 71865544671342 286191415645118894 370643413694752906 281300538880494646)) (.seq (.w4 267049798653122809 67346712954995402 189931045283104814 11199305808021102) (.w4 107880651431288634 138279893296551710 13862786488013430 303359658338747294))) (.seq (.seq (.w4 365152147406784150 48671297738188602 128852311298215285 59329383458089162) (.w4 353332608075236942 210167467917650146 36662560246005930 108158149452044862)) (.seq (.w4 286755525474460230 66644404197722118 175856729583981718 166145671014716302) (.w4 138279918968708874 59321364602491510 353330198384936982 1199488071960190)))) (.seq (.seq (.seq (.w4 107880514281079890 7390202375766806 370643319158931458 367399115409394618) (.w4 272117065668404951 12743144368308610 106610895961265530 166145671111316358)) (.seq (.w4 166285562459266826 13862786488019170 107880514281080046 11893505350369474) (.w4 48624838832236838 303359658304284874 280428912991643786 199637868957993074))) (.seq (.seq (.w4 106892727478461098 133352968648459534 358117407772841802 68333254064147374) (.w4 281269486319904470 349944127726619570 1197456543515414 367396997955783606)) (.seq (.w4 175856729572183602 279580086629108730 368244712914362810 70881999650926) (.seq (.w4 72833744075694510 107745690895189582 307409762092788006 32025657816845214) (.w4 107462248726069754 85500337090923806 118714259771958002 229056329277055558)))))) (.seq (.seq (.seq (.seq (.w4 56507499619753234 171634746621234518 279580090990793606 138279918967792058) (.w4 49048369784361590 107736847573516290 370636077579701202 286191415645116922)) (.seq (.w4 134661829820229770 130228140446656309 170507025593475030 107880900666132326) (.w4 166285562460053946 286191415645116922 133349958118082170 300729360535851910))) (.seq (.seq (.w4 107175615351429853 116603042826623286 181662296999924638 235526499701555665) (.w4 106191977886453366 314762002179360854 353184929995099854 11895532555406250)) (.seq (.w4 38924861280298714 233977854780047394 166143897259676422 138279919088901898) (.w4 13018443501605494 59330109143843294 56789876567377630 106471198078345158)))) (.seq (.seq (.seq (.w4 134661902899413546 204281441478448985 67344170332789114 173886232970857406) (.w4 32580872439272298 107735902437966886 56512168234126350 45819310261732722)) (.seq (.w4 171358837905884150 123223305394916346 106479221032816370 138283114601714566) (.w4 229511561456194166 218919759635882609 358953479032343746 106189280421153390))) (.seq (.seq (.w4 184023648450581246 93522936563702138 89299673729009442 62426681814223330) (.w4 57915664744522390 308715508386041230 198802759804324890 261849087377350182)) (.seq (.w4 45820998516409334 317437513236416070 171351794149556778 176138333398176658) (.seq (.w4 279580090927223706 166285562460053946 49048369793804514 75366735625519106) (.w4 107745690895189582 108166261461592358 28791895338068070 138279914608339082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 370633870291309174 280420336863979599 199636881108179362 16826661974770446) (.w4 72840908025955230 59327992070081526 58346832482469454 27942500066109666)) (.seq (.w4 248896561289825630 308709070239632670 118714672251210366 176138204441028686) (.w4 174875600123138670 109144144914351498 170367933104458682 267050515932451970))) (.seq (.seq (.w4 4717933682691930 370641433385828462 74244640839240890 368246778783927574) (.w4 279583754486744726 237040730391253894 118434275170519682 117869912264872686)) (.seq (.w4 127862231076770694 286191415645116922 118477018659367050 14569897358334525) (.w4 175862463528633614 7397250245929186 303359658313056626 27796841509759114)))) (.seq (.seq (.seq (.w4 51017521223018790 363919466165896210 133492830199942869 94512484263601326) (.w4 363880077115067410 74244640839244706 279580086629110662 72836724856525670)) (.seq (.w4 233979297882770094 286191415645120738 7392332679545622 370643319158931458) (.w4 124063328260103075 356986692984572886 43699000885713438 167269822839331826))) (.seq (.seq (.w4 363880077072736914 129278350305070634 176560545867963298 174734123900275610) (.w4 16829367795257178 56789743427454142 1199492125106118 70594555872022)) (.seq (.w4 118430959715819950 170510701172992294 74241647273120898 58337911624116362) (.seq (.w4 14577300620814562 314762001969883115 127163534461439530 170506789406976234) (.w4 184019903382620006 303790400722244486 233979010016543090 1207506487281302)))))) (.seq (.seq (.seq (.seq (.w4 349946979604431954 303359658304277798 127867603976268070 359560241934960206) (.w4 32018193117681913 193444066634302154 359517167510949318 11892526303744658)) (.seq (.w4 118430632994472726 208224406277921274 174030436458631790 3881518866567002) (.w4 44403671873945810 56789387162615810 370635463721295814 303609562162334750))) (.seq (.seq (.w4 121254470886556490 368250781738143322 299006059560935178 117167637793801034) (.w4 248896513951601774 59329383637259142 248940576087672398 32443777102974153)) (.seq (.w4 58901892383967098 89726207037216018 129129860435478098 255658841075950202) (.w4 301539279459919646 176706892444009262 166285562451792786 303359658346611614)))) (.seq (.seq (.seq (.w4 11190398032350198 127871246152699254 175860225568867990 370635790059120778) (.w4 102389484359297007 38774778037341218 267053324821268026 171069739360393658)) (.seq (.w4 189791497464124154 138279970509886574 52847070762439286 97885859043803138) (.w4 214698738610805666 286191415645120738 255693364262146950 74665023598040441))) (.seq (.seq (.w4 127157160633240534 107594696876959930 127587799644185330 214698738610808814) (.w4 166146959508050822 303359658580320010 368244712914359122 365152147406784150)) (.seq (.w4 127863622617599006 85360908753676582 237073151721676510 95777064290815034) (.seq (.w4 74241913644980626 248905224055096958 368245026481968018 303359658346618634) (.w4 56790512229353110 109153233356005318 123610295981772338 359695202759288806))))))))
def a3 : List (Nat × Nat) := [(2509,38386973787927684539850781),(908,8855211854237595705389),(2579,3488888922451567763878278131458078),(2585,27204004159644091023581194),(1188,1346955840655613039731599876142),(841,51989676961119771600207917),(1768,51989160236101928422318108),(2555,2832468255818000447769379255669812102160556061)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 279586258734753929 108166261677467942 175862678281198186 138279914665610138) (.w4 96195686394040950 349947667039848014 365152671339970770 118438192435636518)) (.seq (.w4 71996693747771571 292531427340001850 56650672403711574 317298759994903122) (.w4 133639863987151482 138143038299505934 356143032781711154 105207674293921970))) (.seq (.seq (.w4 184720038831788786 171631151677379694 166003056628798342 166285562580115210) (.w4 59321364593977570 56790512229353374 127863321838428102 11893505350369474)) (.seq (.w4 349946979579661238 365152671339970770 118438192435636518 129278157092726963) (.w4 107880651720960178 1199883126384778 359701146892305174 226098058645150113)))) (.seq (.seq (.seq (.w4 170506828267464010 368664773773035414 74241913644323970 176138346287138430) (.w4 71363372061594 61855983760777646 96196296001521566 107745690895189582)) (.seq (.w4 124034776180926758 106896215088242762 184016351329195850 166292580437529358) (.w4 16818248230441582 68611336184463362 370635463647757902 310540092049786798))) (.seq (.seq (.w4 226661608991336586 127162722454413098 356984425325995934 314768268355897418) (.w4 127582473927853326 121256275094084702 105345216562013154 27806333397434562)) (.seq (.w4 248897467235501138 208224303198702886 174031175298650734 3881518866567002) (.seq (.w4 303359658313056466 127863322083272842 120260650142698791 74664383745434118) (.w4 93804862655501250 251718419046408742 55531811893356618 176138333398181598)))))) (.seq (.seq (.seq (.seq (.w4 173748961481919482 368244712914359146 303359658327736690 365152147406785198) (.w4 118431191423061022 106193303704807718 270709050844709762 311391114097656218)) (.seq (.w4 120267049400211130 108863945742418974 229194227516640158 176138204560692374) (.w4 138279918960708602 13862786488013430 303359658338746846 127863339247012526))) (.seq (.seq (.w4 120552969683010090 59332089341608370 175860023919052366 108166261454514314) (.w4 333196873513377294 138283114601712634 370632770779681398 114631451107296043)) (.seq (.w4 170505264684795750 12740348517091434 314762002008708474 118715750136743670) (.w4 176279096510713178 166006222019695494 173890437810295410 3875355562414930)))) (.seq (.seq (.seq (.w4 353330722318123142 370632770555808798 59327991835198250 58346832482469454) (.w4 368524679169288418 296325094634100898 303790400731287254 108588230068207826)) (.seq (.w4 133457994492477474 107597480085235578 352417112988194 43702235263469890) (.w4 256643200566494802 311525748419664882 105353114772644498 15270866068514614))) (.seq (.seq (.w4 104502951883376250 303790400722244206 7394050502628170 96195883902107650) (.w4 107745690895189582 317433999957494814 368244712914364710 15308816100166610)) (.seq (.w4 303080640112691597 123500390971279654 356277851905139270 176138204504467166) (.seq (.w4 86207048397427314 19495430201214542 15270887331137262 166285562642375486) (.w4 175860023762815954 36489199602444426 221739418376537570 308711007260311962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102392769897636498 114920308977110450 176279319933290362 166005255715623694) (.w4 174730902682014322 70512629191530 56790512216777134 98449775183994822)) (.seq (.w4 175860023666740482 138285893401127050 118433845936722550 14991826231528795) (.w4 71705761125040662 171638788299104430 166143794117153678 173751572950228746))) (.seq (.seq (.w4 166285562460050258 366835979728693474 108165021270868790 121530426921132690) (.w4 74664924982083946 98449229914639706 208224406223259374 303359658580316786)) (.seq (.w4 19496044216652626 317433871015939470 368244712914364710 175860023762815954) (.w4 356421457111656586 108166262517470826 349954543354842554 28499807487593398)))) (.seq (.seq (.seq (.w4 127863622484960062 279580086629110662 368244712914359142 96203331092938962) (.w4 370643319142942286 71426876219362867 261853060090629246 279578312874069158)) (.seq (.w4 72840908025955698 365152147406784606 127871319296248822 358786006510536322) (.w4 207381944188084850 359095071002134326 71363312028790 286191415650886062))) (.seq (.seq (.w4 110691935169088442 279578922700441974 175862802839316282 12742645248141450) (.w4 297452076914901574 208224406277922750 79639691465330 138279893376246190)) (.seq (.w4 127871319296250486 368241818079266538 112239038362196051 57071003661572178) (.seq (.w4 311391376280716874 72836888003807870 110691823711880782 112522222609303082) (.w4 105634448016353358 368250421057490022 365148780218624294 335316143524190291)))))) (.seq (.seq (.seq (.seq (.w4 111255185895784810 219061154131544082 363035785105443190 107880660310494238) (.w4 79639585822494 166285562459267502 286191415657695170 62279746708376506)) (.seq (.w4 370642958218234954 368248170574320518 105769331529394147 108165296369901486) (.w4 108728615659179134 261845423762776306 166144081832117238 16823204491105126))) (.seq (.seq (.w4 303359658343072958 56789876574193478 58620387373293510 279578428780906890) (.w4 127871319310149434 278000630902363014 95775346294326350 176560545867569554)) (.seq (.w4 303359658346618634 365152147406785198 109145824540305210 278002804160922362) (.w4 251149533371500090 279580387280754282 96203331092940254 353332608075236942)))) (.seq (.seq (.seq (.w4 370632993894115554 114218094887475283 311391114081806110 176138333398177874) (.w4 138279919066354290 303359658346615414 365152147406785342 127871319310149434)) (.seq (.w4 111253373419558995 75790390985821294 112521801929132038 291822512940062802) (.w4 62287301607754122 166146959508048970 174031162153443770 56789799351816026))) (.seq (.seq (.w4 279578428729008070 175855394022958906 196374944948496522 363883895151723634) (.w4 104501075099454590 166285562459918958 56790366196533062 105626798678286278)) (.seq (.w4 353329996572591746 105493985468026418 303359658304284378 370643138498865290) (.seq (.w4 201890472144971751 311383872975210066 310962261617215970 85923125180438610) (.w4 11903525581301734 359235658130859738 359272856920721026 0))))))))
def a4 : List (Nat × Nat) := [(202,774661471065202733),(839,187089292897193461110302878682951325625172936842666025),(908,774698857010929709),(2579,596759036515848949350424600621),(2552,919025992812779443894886428611348235803977038838818351002031961485480741497454608)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303790400731293665 65522558631477458 286191415679453086 353324778183665802) (.w4 105627387333650658 112243900178278371 84935789430508506 109001199929329906)) (.seq (.w4 93804050985722278 307585025751450846 353188408864214190 55531811893356618) (.w4 171638620742166238 303786938924340110 138279918968050506 286191415679455862))) (.seq (.seq (.w4 112521535366171602 279578922930209578 365148780444723002 49757463768312034) (.w4 111959951243021322 75789600749460234 308708842562855334 261849087377345562)) (.seq (.w4 113928721295672310 166003159771583246 138279919088898674 49048318249210486) (.w4 101269880673732062 107743281204890518 314762749282028558 28502775500704126)))) (.seq (.seq (.seq (.w4 353329996587673570 365148780444723426 236793227296546067 235386574033584950) (.w4 109283233100008618 56085488985245062 38072907346674970 75789600749454554)) (.seq (.w4 201895608828632190 176560562984519670 173749700216294298 52852001510069074) (.w4 97885859043803138 62707284931185470 303221528147332150 127870971101383806))) (.seq (.seq (.w4 370643413694750474 38108006059414406 110408935458938277 112241108532923562) (.w4 91135785270051638 261843259163741186 3875355562413130 65522558631477382)) (.seq (.w4 19500876006099774 85507629972653814 359233308862652842 368250421057490482) (.seq (.w4 303265246490077478 363877938032091793 303222138065463494 104500808811348778) (.w4 166285562459918958 365152671339970770 127871319310149434 298997698384275427)))))) (.seq (.seq (.seq (.seq (.w4 11197162619742346 23857622163300659 32443386531223906 352339555604040878) (.w4 301822524199996426 166000685733060986 101262235786743642 94649248982959694)) (.seq (.w4 279578407210002638 71363148195810 370643413694751150 111227003554042758) (.w4 56087305959839374 114210784744768282 62419681276396346 112528888653481966))) (.seq (.seq (.w4 299000283759976826 56789799479872586 11199846731685830 71363363671122) (.w4 353329996572598702 175855394022959330 212728108027848842 75790390985821294)) (.seq (.w4 101967198758439586 45530757285356290 105345444189113518 349954693671492702) (.w4 111684398978499350 104500877360698258 7393792771301818 286191415679451614)))) (.seq (.seq (.seq (.w4 110971851360373790 32584630866616074 368250421079638018 301576396629813542) (.w4 110980711634772797 175862274334468066 166285562557573258 120376520850221282)) (.seq (.w4 238060740786591362 294352467646552606 64953123567373330 117456349802465654) (.w4 73679741006058222 185991546757912578 119982305970292598 176699140220978810))) (.seq (.seq (.w4 104500877360042898 166285562580115210 303359658313066722 286191415650879126) (.w4 104930580429482122 125186762652159243 105766277704123290 189931045283104814)) (.seq (.w4 71363289486214 286191415645118894 353332775412770954 32486413273861030) (.seq (.w4 32443923388763509 279586164074283826 190180515483157242 294356401950492554) (.w4 368245005186958958 286191415645118218 117448636259707018 114640483429294255))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117169574789057470 175852481759087954 368244712914362122 59330109143843742) (.w4 370643319142942286 358251216274040634 67911453970074582 114634612122783094)) (.seq (.w4 279586258563564338 286191415675520662 370632994104092810 129273935139212475) (.w4 368245005117492410 286191415645118218 121219145953257610 57919281226522986))) (.seq (.seq (.w4 365999003579123594 59329383637259142 104930941128083022 105765126872403131) (.w4 74245577251425538 59329383637259142 358293604539762254 193451694531876409)) (.seq (.w4 45951642836731418 106610926029573574 121247418711217186 175862424659102998) (.w4 166145671111314426 166285562459266826 49892433919027426 59330109143844318)))) (.seq (.seq (.seq (.w4 365152147406785078 294355955247687974 120507998372957450 114632206951716822) (.w4 368245004952740014 286191415645118218 238307337710676106 119982305920620406)) (.seq (.w4 175856871311088122 65515111418505442 294398784826443342 190207589601316265) (.w4 368245004897289114 286191415645118218 26813693758875786 14572043455277350))) (.seq (.seq (.w4 302381093212720030 367821091597913022 176279096526703874 16826662153950086) (.w4 59330109143843742 26821635090875982 108729211326146854 302382746537762682)) (.seq (.w4 128849098446671222 279586258563564442 365152147406785078 117454417059064102) (.seq (.w4 268460419453921082 279586258563569622 286191415679452822 108727454828701834) (.w4 28649581776014346 121247418791696178 32445705639759126 279580090991055750)))))) (.seq (.seq (.seq (.seq (.w4 91983186577002330 370643319142942286 32485958062776494 365145180980188445) (.w4 120087761361512674 114634260168253894 279580387353897122 59330109143843742)) (.seq (.w4 370643319142942286 23855705604073274 226665196192075298 21885394627790954) (.w4 43840116317687326 108723496002590074 128848424096568058 314765008431293074))) (.seq (.seq (.w4 67914091194287854 117871346730731118 294353447059525194 175856871311084810) (.w4 279580091020676090 173890424665088442 368244712914359122 286191415675520662)) (.seq (.w4 104930580429482122 5559811548810507 350233243458536522 7389360278930982) (.seq (.w4 303359658327736798 27795690555648138 28792054479658870 12742645381179686) (.w4 185987844367912426 208224406277918514 303359658557772402 368244712914359122))))) (.seq (.seq (.seq (.w4 365152147406784150 185958390585042746 350229073158408238 279580387222169618) (.w4 59330109143843294 104930941128083022 370642958363066402 3735986996357346)) (.seq (.w4 184017493754580206 32448974059149646 279581375122445190 166285562459919182) (.w4 303359658332192902 365152147406784150 368250949407154038 124060484859888539))) (.seq (.seq (.w4 184018198166440010 128708378091005666 208224406277915546 303359658557772402) (.w4 59325925974414162 283386076362638926 368243222777112378 114912273255400347)) (.seq (.w4 74244640875677586 123078634007236014 283385861377953210 279581375122445190) (.seq (.w4 166285562459919182 71509062396130 286191415645118894 117456216893106314) (.w4 75798027490067355 64952599451733478 356881440672522470 0))))))))
def a5 : List (Nat × Nat) := [(2124,51988496153315276153413660),(2510,94564510179373),(814,14758408665102611095697),(834,6346333025636339523612),(2488,51988496225372869788803101),(2091,4868211635879827745971572939595821),(230,76773135878554589805789229),(2535,16610792386222425756452902882824835759579079450854824901478461250675938964774251313773338740621354013051054170124)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138279893319100317 56789575913902710 105623521863081926 368241551756166778) (.w4 279585803257317750 235499893693944710 32021332709278410 15843857428055910)) (.seq (.w4 136867849565832742 13026749780136838 303359658327736798 1207051266762890) (.w4 14964249446253334 251716194181907882 203862324759858074 305198746198283770))) (.seq (.seq (.w4 238059151797062674 174871661743772550 16829367795257178 65522558631478750) (.w4 365152147406785078 82166819649683490 137574212772374593 75789910174278290)) (.seq (.w4 294355057619175222 216248354287324878 176706806582286198 303790400731288466) (.w4 65515111312985946 27806797509363278 105624475345816842 311357399920346746)))) (.seq (.seq (.seq (.w4 187253210485426710 67209415685245302 356844091593789142 70882253149062) (.w4 286191415650886062 27795690786465930 105624475345816842 197922984305952378)) (.seq (.w4 305198746233932310 238059151797062674 128708378148407158 174734123909457822) (.w4 368244712914359146 303359658346611166 365152147406785078 117446282289686330))) (.seq (.seq (.w4 337112359976642854 6969733448534954 241868478406399058 48767032316990094) (.w4 187254546162066066 300974383836627394 175997621539374358 166003056692630406)) (.seq (.w4 138279914771386994 13018443501605494 49048369784357342 61855983988047874) (.seq (.w4 107745690895189582 370633023840914358 116610808198235687 197950079901436790) (.w4 213848795057162 245949663709433670 10210286208754034 55383961939287082)))))) (.seq (.seq (.seq (.seq (.w4 176284594395490462 166003056692630406 138279914672955146 32580954382996086) (.w4 56790383595028482 353332775652499398 356876076196367270 363886394944458553)) (.seq (.w4 311385663784159338 237078743820992618 170508666279759086 185425706193192806) (.w4 175853757507507310 166006222016547834 174730898508160778 4725943796698970))) (.seq (.seq (.w4 303359658332192978 286191415657694870 104930580429482122 32443575217228726) (.w4 127269109889836958 177829176083551470 244816020236077346 45951457837256278)) (.seq (.w4 356983699377949718 251714712430511326 311391199997528546 166285562459267514) (.w4 370641433385828830 127580446931095114 175860023770949858 110136397319350410)))) (.seq (.seq (.seq (.w4 204989561534746198 193444066557365250 106610926068108742 129269434072630922) (.w4 176697697114852938 107880668729643922 174030436458632990 166285562460050278)) (.seq (.w4 303359658346621154 286191415675520662 104930580429482122 356843232502287626) (.w4 137010395258460755 199643078907858406 108297705790704606 57071162798055994))) (.seq (.seq (.w4 357264951068659514 45537771149665082 253686141119040530 123078998816916298) (.w4 175856729577164606 138283114416247706 7388836593209974 303359658327736798)) (.seq (.w4 286191415655991198 105493530138060938 105775533321289762 123500468526685227) (.seq (.w4 108726970587486414 279580387469500786 96203331092938962 204879447195846222) (.w4 226661489710665093 244818154617906578 108308670761864574 211182187104632938))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176277430156208230 104500877360567174 173890437810296606 37366028648518482) (.w4 56790383595028482 1199488058073030 211817394799382 36943610041140238)) (.seq (.w4 138279914665614158 92818110978003574 108164424271471226 137817897702861026) (.w4 110130252285154754 242564370749134326 211817077221290 251153553467835406))) (.seq (.seq (.w4 175856871337298946 279580086629110678 166285562459919182 91981206442279838) (.w4 27798856177355438 170506694912059686 170367937538230162 32447225992778882)) (.seq (.w4 356842167491562762 365152147406784150 170082316798896354 3729738904836670) (.w4 223428904071273442 68193564548205818 105769421715872810 58478692178269314)))) (.seq (.seq (.seq (.w4 166006222083003142 138279914672951922 7388862363013750 37366870473376114) (.w4 1205002519905942 32451301971657494 104930687560123390 353329996632755194)) (.seq (.w4 365152671339971586 108444270310824530 357262120752716526 301256099322332174) (.w4 29625552892009482 32443918933888374 175856871478860370 279580086629110678))) (.seq (.seq (.w4 166285562459919182 303359658304284898 365152147406785078 117448636259707174) (.w4 211325806410114975 7117493199902134 106328351426153094 238068476230574662)) (.seq (.w4 85929219607701070 175856729576772510 174874861388764046 16818355499110234) (.seq (.w4 65515111440646146 286191415657695170 27795690555648138 353330112487040926) (.w4 294398879158577446 197954941948071509 67204927428699726 175860474743950926)))))) (.seq (.seq (.seq (.seq (.w4 52847440386402530 56790383595028482 353332775652499398 294398531266215970) (.w4 125188029820249405 311392707690304478 187253541197909618 238059641307341554)) (.seq (.w4 175996406168093974 16827400805749638 65515158685286402 365152147406784534) (.w4 117446282289686330 368241418644039974 222481674687291566 222437651389291125))) (.seq (.seq (.w4 59332089287873438 365152147406784326 85500005436729246 127580584125728502) (.w4 58344672054545994 279586258563566522 365152147406784326 114885959200220986)) (.seq (.w4 38632610417284178 345028967380618602 358110295183787286 279580387343671158) (.w4 303359658313056466 365152147406784150 370633023840921402 121502167351756414)))) (.seq (.seq (.seq (.w4 314760791054682218 122093531504642426 16827400805749638 1207412226195458) (.w4 75787526295165107 125329338571232634 170510255621476046 211323938082064430)) (.seq (.w4 175856871311086702 279580091020676090 174031162153443770 59332089278566234) (.w4 356851045284120142 222474369142040142 108722022653043345 211176715268197758))) (.seq (.seq (.w4 71426880531143278 175855217698868418 303790400761433082 166285562459919182) (.w4 37366316411332834 353332608091226114 187297723451113506 211176715164388981)) (.seq (.w4 105344189809369842 223428903998786802 105766303585083842 175862021153167538) (.seq (.w4 279580086725708794 138279914672955834 7388862363013750 365152671339971622) (.w4 109989931628964134 304742377121589150 283879362 0))))))))
def a6 : List (Nat × Nat) := [(583,20554318324311549943540303855018121889684654497821),(2535,9371720688300120719405),(2091,72541895572991167080808493),(2451,72542006312002404493934637),(2165,42014341542581930635288605)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 345021653101252173 368250781738148014 294391225762651914 128706484032575281) (.w4 279580404523143826 365152147406785078 358109144141829939 239468592544294218)) (.seq (.w4 94654153741117678 176138333292791870 69877973557520610 286191415679453206) (.w4 208928385958881418 368707817966608558 115193842528230509 129128726578535202))) (.seq (.seq (.w4 198937849343969842 223429956375480850 128708133311021346 109143019778287854) (.w4 1197117239402670 175856871255903158 279580090927223702 368244712914359142)) (.seq (.w4 303359658331013330 365152147406785078 117483820631796006 175855157787168097) (.w4 279586258739858426 357125552815974694 365146705794109246 353332775572809954)))) (.seq (.seq (.seq (.w4 28932478387789999 227081812337429478 176419808379604218 11329481825888191) (.w4 60173499320175534 88736315753168902 235533693907176414 191618168567955866)) (.seq (.w4 45820951172160110 208224406277919498 174730898485613170 4725943796698970) (.w4 37366797458932082 65515188750057474 353332608075236942 27795690483941930))) (.seq (.seq (.w4 23014596547684646 116601685580519734 235529334451404998 189084137941048214) (.w4 57076333732367386 502491863777946 43843028341030922 251155469108970714)) (.seq (.w4 350085402412391410 357966899120115530 58900930400685002 294354507913434998) (.seq (.w4 176706806520808214 171634600631145222 166143897259938694 174027206650437386) (.w4 166285562460050278 36099679023857874 75366924604080130 106471112167984118)))))) (.seq (.seq (.seq (.seq (.w4 117446304108577322 56789387098000314 368241418885734342 67204927446491311) (.w4 118715732945734014 105625484578329478 286191415645116922 118758493636077706)) (.seq (.w4 176698285377394081 3733096525435802 219342603331764418 125188321905805470) (.w4 130114533477385818 75789592151794326 191617391114128334 238059375254112638))) (.seq (.seq (.w4 136871272654773278 7397989085942662 65522558631477726 233979297848821730) (.w4 365152147406784150 27795690800350842 117446304037539118 270681104691963706)) (.seq (.w4 267332841359084530 253259161227040630 105630625448140974 138279961915233182) (.w4 65515111501075062 353332608075236942 294398952173011498 301958751733093881)))) (.seq (.seq (.seq (.w4 251149808342076418 365857785043429294 166285562557565946 56790383397644514) (.w4 370632770535890886 175862274241931426 49759151748786314 312791380811124094)) (.seq (.w4 186266072368221170 291404423604275830 56930055808287514 89019182301384118) (.w4 57916231972882422 117167685229945494 45817687047605250 107880660135777030))) (.seq (.seq (.w4 166285562580115210 71981534740838 176702365621232046 91977332641565702) (.w4 353322334587786130 106195418228921222 368241448781809750 286191415660055542)) (.seq (.w4 106479220755343498 43565933133008138 311382262170583046 120120342063816202) (.seq (.w4 279580090990529966 368244712914359114 365152147406785078 67909412889398326) (.w4 279583913631220070 28510510799585834 365858244436109114 114885868782952622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175856862721156462 61855983965901718 211150710407104078 304488766555357290) (.w4 106193622691421674 208226347610736726 4720038223745650 75366735377793394)) (.seq (.w4 353324752580052558 45815900155871786 60165312794788630 108166266793821770) (.w4 291407773744700358 106477167742877906 175860474724559142 368244712914362122))) (.seq (.seq (.w4 241966190296370442 235526499625929714 114915374028623230 105766303417303234) (.w4 191615269463329758 45817686985745138 27806458055167374 365855993807700002)) (.seq (.w4 107880651660142754 138283853256397426 13018443501605494 365152671339971038) (.w4 370632770535892794 238594211241591594 357274724535322 120402254971734634)))) (.seq (.seq (.seq (.w4 29495411114320454 171633028621215454 279580090990793606 138279918968050506) (.w4 56790512504476278 19502924992683974 366032006109400330 249320281009234437)) (.seq (.w4 312655359195940938 89164481043303450 351863338369558 43983766086945386) (.w4 308710925682935002 362902521028090850 137293485403210566 176138333398176518))) (.seq (.seq (.w4 174730902682014322 368244712914359146 19500876006099630 35962012451547430) (.w4 107878486996618270 36109948538917778 1207412226195458 107875673699027967)) (.seq (.w4 303359658452129566 166285562459269258 370635759752128738 238592837016816670) (.seq (.w4 357274724535322 125468804552526442 29495411114320454 175856729529591518) (.w4 173748961481921422 166285562460050258 286191415679461602 370635759752128650)))))) (.seq (.seq (.seq (.seq (.w4 168680306255700142 251146518304988054 171358576141736946 166285562459918958) (.w4 35962012443158754 107878486996618270 36109948538917778 1207412226195458)) (.seq (.w4 302058933165687574 108157230202166382 279582685243051294 249317558011495210) (.w4 166285562459264378 303359658452126714 19501125162969226 368245993031011594))) (.seq (.seq (.w4 45529018049531167 35962506552872222 74665071010978734 108018073330980726) (.w4 175856871311091874 279580091020676090 16823204491105106 370632770719252482)) (.seq (.w4 294355787751686954 56789387223046650 274898796931260358 279580091159217422) (.seq (.w4 16829367795257178 19503285712388098 109995330175445286 117446303863999790) (.w4 314770242901354298 118195543968384758 118153186723437201 270569558777596226))))) (.seq (.seq (.seq (.w4 311531894452455906 43702291004719114 14433274339336774 118712919717252046) (.w4 171355032556342326 176138333398176650 303790400722244502 166285562460050250)) (.seq (.w4 96196880107251938 107745690895189582 28510652206491450 108060189710552330) (.w4 82404425875261681 106331358191624506 29495578716473070 368245004971216586))) (.seq (.seq (.w4 56790207501770506 353324752653590470 28510652206484434 133456955174751498) (.w4 365148780223997870 28510652448712930 10635999138450735 130396583924802198)) (.seq (.w4 350095409587228086 138283114601714566 117446028984652406 368241405761366310) (.seq (.w4 31883906630321151 301953683825428018 35962201532203842 74665071063010606) (.w4 125645465222321186 0 0 0))))))))
def a7 : List (Nat × Nat) := [(834,774698855668498477),(2535,628946081852532622631545184284),(551,128153553294525473200832663),(2163,60754426105388813238124568),(2091,1080958478300323885),(2600,76773135928131570310160412),(1771,51990009002502101645238313),(839,40561599247751320083784108723931357133109570535482),(767,774706556813549613),(612,76775054461579431774887981),(843,76776087542306196066525229),(892,2201982670433727079120147639894260511707032102678456879159186932836829723235357484139595130540977495694442503)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107880651502979473 138279893296551710 44403100973339254 91973759251447810) (.w4 353332608075236942 117446028984650662 108025005338470694 18791781369810419)) (.seq (.w4 43701852730364866 251718419049293990 123648567278774190 171633200648496974) (.w4 166143897259938694 174871640170372874 7399956075450202 56790512444047362))) (.seq (.seq (.w4 106478692796276678 294363767800922666 249320280038149118 108162375750977610) (.w4 301960542734450990 279580387294118722 59332089278566234 353332608075236942)) (.seq (.w4 370635759752121298 121500818489680046 122093458448260014 14996799922310130) (.w4 106332435935199766 256643200400295130 311385010936290290 184020715083073610)))) (.seq (.seq (.seq (.w4 176419808379212702 303790400722242458 166285562459263818 96196880107251938) (.w4 353332608075236942 117446304108577322 102812091861109790 117136607747317934)) (.seq (.w4 256638037747114374 279586164074291558 106479147877601114 108027333218468394) (.w4 168816019827499367 38638601690746294 176138204623217222 56790512324383346))) (.seq (.seq (.w4 105486581054775238 211176715119689762 174726732111350718 166285562459133726) (.w4 256636891034626274 7399522457947562 117448683457806338 365148780200012070)) (.seq (.w4 108060387437775870 108017411748079521 16821714026832230 370643319158931458) (.seq (.w4 136875138188610827 20905973557862154 365148780259123150 117456216893106402) (.w4 114209324689039311 114360125052884990 175852889953864806 166285562580115210)))))) (.seq (.seq (.seq (.seq (.w4 303359658300221666 117456216893106314 137405889841269690 362616982906018002) (.w4 175856871171496810 174734123900408430 286191415675523946 216106610835292990)) (.seq (.w4 224276270981514010 58620722471440030 242285103303172942 357690784258395978) (.w4 251710331511178758 171349792872401938 279580091020676090 56789576020468154))) (.seq (.seq (.w4 136870431143698374 70461415034122 368244712914362798 357728253773157254) (.w4 279578398851665237 224302161178561879 224268595992792653 120121346896242614)) (.seq (.w4 138283114425421618 70461428929142 286191415650886062 357723095506430090) (.seq (.w4 137010807605630121 308715074831978298 26821184082749506 166145671081431822) (.w4 96194586702320486 128707764114622030 175854964477198930 166285562626252554))))) (.seq (.seq (.seq (.w4 303359658300214538 29214266809591946 281408792664713510 172195617984289762) (.w4 71426876003524838 205128903251136202 167128995101084910 20899549401256978)) (.seq (.w4 137292892426274538 208226480703212882 138279884729163530 52847019562177142) (.w4 56789576141176834 353332775652499398 350412077390433546 114352694697470017))) (.seq (.seq (.w4 16580371221774930 225078361411364929 235531052366758566 205128911781439574) (.w4 317996838133894390 128848655956251666 175852309918063466 166145671111314426)) (.seq (.w4 174871661645209354 13018310169530202 71723822023050 286191415650886062) (.seq (.w4 105627069506070666 251710335806276250 362578887834666626 335282948734255898) (.w4 218497151911139014 94509155597486454 65518676035569650 286191415657695170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109146992654093242 173745946271354102 303359658300217118 108730775847111854) (.w4 368244712914364710 129135177858618246 279586164074293314 370643413520551770)) (.seq (.w4 302237781821459474 205126592262112134 12044138526351070 58622680811504710) (.w4 129130590599974742 251147377262658006 297172740828896242 279581375185749738))) (.seq (.seq (.w4 368244712914359114 303359658346610774 286191415675520838 105627069506070666) (.w4 362616334349926871 176138333398180422 96199410048111218 300513663983486542)) (.seq (.w4 108728297831598614 1061043908841046 110693631738839634 138283114425418198) (.w4 52847019562177142 56790383595028482 353332775652499398 16582531908046090)))) (.seq (.seq (.seq (.w4 66501841259140113 175862184036469694 138279884706617118 70461428929142) (.w4 117456745168970158 72130215804708583 60456253930407942 12038495090969838)) (.seq (.w4 62276976568241086 113788048269183618 176138333358198098 138279884706617118) (.w4 70461428929142 72833782736167342 370643319142942286 357687550137411386))) (.seq (.seq (.w4 105769738430686950 90990164298891858 350369905259645802 176419808379217846) (.w4 138279884706617118 70461428929142 286191415675527598 117456216893106314)) (.seq (.w4 180777636767115191 279581375185755354 368244712914359114 365152671339970646) (.seq (.w4 286515084434680102 108722937613722257 302383777583538042 113930383745810694) (.w4 136870873446951118 166285562557567878 71363031935202 286191415675527598)))))) (.seq (.seq (.seq (.seq (.w4 117456216893106314 10908059720916943 137293175945504858 279586258739860358) (.w4 363493332528998694 108441716069048657 289854438806850438 52568769863812166)) (.seq (.w4 27943922714880066 114352694682256666 175856720926674002 174734123900408430) (.w4 52858164814221146 56790383595028482 117456745168969670 357695418674908190))) (.seq (.seq (.w4 123505734156584475 180782404076244410 54958627006387214 173748961521111942) (.w4 3037093936435034 365152671339972062 55004089343617318 54964245020087801)) (.seq (.w4 91414382592070546 365152147406785078 357695418674915130 110418358778627611) (.seq (.w4 32589260610145458 210508736178463655 210476291890160549 175862583504210878) (.w4 138279884706617118 70461428929142 353332775652499886 180753212580236554))))) (.seq (.seq (.seq (.w4 123078406057951826 173748961521111942 3037093936435034 370643319158931458) (.w4 337105226115131194 175997621622605482 60877495830516614 55001907443730142)) (.seq (.w4 54961199700711281 193444066543212378 111678583660416090 166006222019695494) (.w4 174027211043836530 368244712914359142 71509062385774 109145506714952110))) (.seq (.seq (.w4 176000744149033582 311387940115387142 176276511090480046 286191415679461178) (.w4 286474913591928970 121501437202868150 60028226027716970 114921451472618266)) (.seq (.w4 10907522680163766 108870246211720210 204712140986321878 177268369386703482) (.seq (.w4 176279075181240058 279581375186277254 368244712914359114 303359658313056342) (.w4 288852534 0 0 0))))))))
def a8 : List (Nat × Nat) := [(834,94567731404845),(972,5517409691119557943394334115471367),(853,5517409685677547080710684366045191),(1593,1025091429851118351302052233355),(2541,6346396076031122710556),(2035,8855211861383078846492),(1495,5517171962198788851823593711058952),(2582,9371720650914644992028),(874,1008900885134811181),(390,4077212512991069725729681699962896),(2203,223813528904836305599164342631343538058762252277583585687128875036)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 286191415679459949 117456216893106314 357693069175622506 210338620160583770) (.w4 111256354126889322 318139345200548822 105770645726628938 109153014087230062)) (.seq (.w4 107880651719122894 279580090981357342 174730902682014542 3037093936435034) (.w4 71509062385774 286191415679459758 117456216893106314 20899871523907511))) (.seq (.seq (.w4 113796947437846859 11614250900465466 70461431162806 166285562459005358) (.w4 175855076110571294 311357198056892554 176419821290854026 194399912573995574)) (.seq (.w4 166003352923872102 211565033011090034 56792806000236226 111685979631329222) (.w4 3026210377244426 117456349885829962 303359658346621222 175862729636777818)))) (.seq (.seq (.seq (.w4 82263524359907466 71426188827632382 3738191462337662 105766264858810226) (.w4 303785160750212834 37365947202474830 111685979631322590 3037167129133386)) (.seq (.w4 138279884728762370 279586258593714806 350271567600749834 175997458571535065) (.w4 368250781738668946 82299023097792326 71426189041404009 3738191462337662))) (.seq (.seq (.w4 105766264858810226 350228729513183522 56796847338751618 4720038223749062) (.w4 353324937095349286 370643091253955686 173749687176724566 368245992840695642)) (.seq (.w4 365148780208922378 197809849381594851 176419821142737738 91973561562368922) (.seq (.w4 353324937263646286 32581040281690482 223428268253446150 173740521727265874) (.w4 175862179835483934 7399634143223562 166011011090284546 368244712914359142)))))) (.seq (.seq (.seq (.seq (.w4 114352097856099831 112528815659881974 110982438320537890 11614315374388962) (.w4 279581375185758134 368244712914359114 71363035988054 286191415684178350)) (.seq (.w4 117456216893106314 137011091147237303 238624425328970778 18789169886596058) (.w4 351859052447986 43842590511925542 308710925682935002 29495578716478450))) (.seq (.seq (.w4 176138204553488094 174027206771413618 56790512231715690 19495391380316102) (.w4 70461328002866 62703625694945710 119982464798363338 368250949184071494)) (.seq (.w4 353324756941606154 131565510696574730 321242819945374569 65522571859269226) (.w4 314768126575577774 97566619290511498 137017417559640298 271976925245803202)))) (.seq (.seq (.seq (.w4 108157148785479142 14427905630211698 27942239051516878 314762001910140730) (.w4 227646441622671166 62702212620419414 287323513430676498 123078999082729502)) (.seq (.w4 171634600572948274 107880673025135494 303790400722114334 166285562459919178) (.w4 37366316409759970 303359658344776942 365152147406785246 370632770546116410))) (.seq (.seq (.w4 114176761316180778 357132283968164898 171351270170888034 279586258500260742) (.w4 365152147406785078 113797175104055590 23443583039082291 496775323910766)) (.seq (.w4 43846550471779242 357405040198618950 116605078860670686 175856871478857546) (.seq (.w4 174027211066384138 28508075260840502 12036283164331170 166285562459001874) (.w4 3037093975493898 19503285712388098 356879263297906614 60450580285818581))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130402721330299242 201749502497328090 303787252521044214 61863383934239198) (.w4 106328042449864270 57212114759395402 251149348942580202 357406414411736798)) (.seq (.w4 175862729815042342 131776549379975306 65095295341111106 270291910617533318) (.w4 176284778840396582 96196373306872654 28502590644095990 166150026248129466))) (.seq (.seq (.w4 37793390934823786 43839742676894318 352417321258010 19502826102785242) (.w4 138279884608308038 181343816479216246 113794993204169270 368250554286286766)) (.seq (.w4 116785463255438214 215687337064604277 131811449078483846 118715634182201958) (.w4 171634600630883362 176560563047306118 138279893198118666 97885888911708790)))) (.seq (.seq (.seq (.w4 113787129332696654 493296341690286 56649796382426334 251149348942580186) (.w4 368250554286286558 93807099067082890 109001899955391358 18788637453786962)) (.seq (.w4 251718418974965770 176284387923666862 104502960419181326 174871640268935794) (.w4 286191415679453278 113787129165319158 318001975145597882 105764254879519374))) (.seq (.seq (.w4 138279884614598998 368245992795214454 365152671339970646 136878518555050538) (.w4 49754912538077086 52433792049027234 270568704008457894 27937725026206230)) (.seq (.w4 108721898168982514 133632145993176098 356848511099145466 180782404164583766) (.seq (.w4 1061043995222862 208226480747908914 173749700321940082 3037093936435034) (.w4 61863383934240222 365152147406785078 28510652206484746 114177465463678902)))))) (.seq (.seq (.seq (.seq (.w4 110693524421289902 91980480935695238 370643319142942286 286474630361451786) (.w4 357406619439435570 287319158152827938 173748961490960414 91983186577002330)) (.seq (.w4 370643319142942286 136875949937469366 210482128791044127 175855668556663742) (.w4 138279884706617118 70461428929142 106471494431089070 136913702927139370))) (.seq (.seq (.w4 355170190563965 103515285321749566 45958471784535934 114359893047322534) (.w4 176278933415208774 107880660139709198 174027206748869234 368244712914359146)) (.seq (.w4 75374182816351710 365152147406785198 19495391389354998 136905864623892406) (.w4 52426232753884269 85500212504363802 113930482295841522 279586258563566718)))) (.seq (.seq (.seq (.w4 303359658346619322 28502925887350922 130220839078012854 27937991360186474) (.w4 137439763152963574 259881476850913094 108300858196823206 199216691723179134)) (.seq (.w4 286473058132238590 176419808379211094 138283853256398622 52847019562177142) (.w4 56790383595028482 353332775652499398 113797175021210890 105769738422685490))) (.seq (.seq (.w4 270007648209144366 208226497926992786 166285562459004682 303359658300221666) (.w4 365152147406785078 357684921617426234 136870873275902246 43565933388074146)) (.seq (.w4 311382262170583046 184578111563177482 166145971668192338 166285562459004682) (.seq (.w4 286191415675529442 19495726616488074 109145279081686966 113790436302850922) (.w4 75937342252490702 71708209260988534 311383524848633434 58952170))))))))
def a9 : List (Nat × Nat) := [(1456,1346955236192928428342373515360),(584,90392676284953658534670429956655399008),(2541,94563167748141),(808,123156845666349),(972,139649520082989),(853,1080958473736658972),(2035,774706552249884700),(786,774661470125522960),(449,42662507844603695459169354227940254578443008696378)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 177262373483258317 62426682070998778 117167685038440790 286474535806637074) (.w4 175856871258393450 303790400761435030 368244712914359114 91981206442278998)) (.seq (.w4 353332608075236942 28510652206484746 120158807645038518 111956880296053825) (.w4 313917280714950510 238060762271386574 176279075181239238 166285562580112278))) (.seq (.seq (.w4 286191415675519454 27795690555647802 112522231425861366 354028538624279338) (.w4 106477167742877906 368250949189969734 175854784125537546 136870680167000202)) (.seq (.w4 7110544183172039 94367713711039122 102811808378063410 85500801105205118) (.w4 354028585887539954 105482784055437126 113790436293414230 117456349791060778)))) (.seq (.seq (.seq (.w4 176278933632919354 104500877360567174 138279914771386990 70594572915318) (.w4 56790666866008494 224804265485737926 300970973698918478 120973593017655602)) (.seq (.w4 56789387223046650 175860023762034630 270684158413711498 30058373726936110) (.w4 314481781333500866 225535662741981262 107879139816315126 166285562580111986))) (.seq (.seq (.w4 120967073436208650 56789387223046650 365148780359917510 25125418301892902) (.w4 106610895951692690 28646678274443130 56514380407574006 49048009140933534)) (.seq (.w4 107736314997571586 120973593017647422 56789387223046650 365148780359917510) (.seq (.w4 41597163315112230 115059968642846230 170790158516298114 189793709372279830) (.w4 106617913992485234 214698876320547650 301108198038769166 233979766244183578)))))) (.seq (.seq (.seq (.seq (.w4 368244712914358894 303359658301784174 286191415679452822 279578609359719946) (.w4 3916776438305670 195838871664135053 48769317240900566 45107776217360394)) (.seq (.w4 179519709551598562 107880655735556446 49048369793795110 65515158685286402) (.w4 286191415687055810 55239582394811386 368241539101429258 126602555675838302))) (.seq (.seq (.w4 175855346542644762 104400564285286538 20342092698817549 126595056647474678) (.w4 3037093936435034 35826948588504434 318563163924008030 175860023997697562)) (.seq (.w4 227505660085643402 179097054608428538 246784858821559482 126883888906961998) (.w4 58623883454911830 166003090946066270 368244712914358898 65522558631478462)))) (.seq (.seq (.seq (.w4 117594905389763010 126452751502607354 104359109034058590 370643319040183814) (.w4 110133330630385418 40614067862577810 74099470995226938 42725065652637530)) (.seq (.w4 56790512444047362 111394815211937734 127025305016926318 370643319040183814) (.w4 70686587960893194 106609259577280734 279580408818111390 365152147406784482))) (.seq (.seq (.w4 356562297653405990 237362293471380186 109008720337895438 252280239364441310) (.w4 311525748419795954 283659708499829394 184163265038586518 336715375111377934)) (.seq (.w4 166005242914213374 138279918968705650 70461428929142 96196205799743918) (.seq (.w4 111394815368955470 175855329549946378 70764304568363146 103935917232688657) (.w4 255371426328939578 173746783790109714 3037093936435034 96203331092939966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 111394815368955470 365148780359912970 37195502681531230 255376876411487774) (.w4 70724279433233538 104358031050476742 166003159771844102 368244712914359142)) (.seq (.w4 303359658337174566 126452751502607354 279586331532534622 335415805254898566) (.w4 71989207481517914 94232675809696370 92819197564356170 251149825495081594))) (.seq (.seq (.w4 58620473271583326 227224512620857066 268319713240618002 55521319525228030) (.w4 175996105493520690 166285562459002654 71672269580514 96196072654840238)) (.seq (.w4 35821279498143310 279578879649582174 370641897582302086 180784315433651095) (.w4 72277752013330170 279725260809635826 208224406231254658 368244712914359114)))) (.seq (.seq (.seq (.w4 61863383934238806 56789799262029638 66357843974889414 365148780359912718) (.w4 299035163180083494 207132423641175805 210898976763878165 48768840440816274)) (.seq (.w4 49056285430848526 20342079813913494 125899405110084602 61857714684499566) (.w4 212872462938080846 303359658300217118 166285562459000334 107875403039713506))) (.seq (.seq (.w4 279586331754304390 82827132393265059 106468530761829910 75366950170206514) (.w4 117594905389763010 126315080520764510 175860023997697550 76774246661990538)) (.seq (.w4 107457434015830982 51589229590159178 205832934082158594 104647550411280334) (.seq (.w4 62558211124303818 64250252160344434 141234388286246854 60879222374207402) (.w4 140253112811983694 138982515455889286 138842804463800162 144471432124634014)))))) (.seq (.seq (.seq (.seq (.w4 146301071014432794 148412193471008842 173322819106967694 153197409813336270) (.w4 155730770505568530 158827081151222114 160938216493617586 162627122190291438)) (.seq (.w4 94230485261689422 171357369004394066 161783367406128146 166145525052543850) (.w4 175997561536189198 154746102018937166 149397544895054842 123785697084506958))) (.seq (.seq (.w4 286191415655989858 84522149869980630 120964208602582518 3032210507499614) (.w4 126452751681388546 138279884564144990 175855346776085110 144610954263734410)) (.seq (.w4 80014756601637158 115054028572396390 84516639315789694 42013977926632034) (.w4 302381252108295258 126595670843261242 166285562459002654 71672269580514)))) (.seq (.seq (.seq (.w4 286191415671726510 3873680429747470 126315080813841930 279586331754304390) (.w4 204423983117404255 101263558775477866 91137025457753142 109708722801547114)) (.seq (.w4 49752302058013442 308855176444970542 12884350194224170 193447189099912578) (.w4 123783734322987354 106610921782580242 175994254344260014 166146959508050830))) (.seq (.seq (.w4 138279893197988282 13018310357619318 71981545750922 101263588604191150) (.w4 35821279498143310 318563163924008030 175855346530323510 109150454517278858)) (.seq (.w4 336723349882112094 123781320641677238 180780557248831510 125754059116708154) (.seq (.w4 126314195849778198 166285562459002654 303359658300221666 96196755564070850) (.w4 70223438 0 0 0))))))))
def a10 : List (Nat × Nat) := [(2633,11543355437),(27,94567731404828),(741,139649520082972),(1471,1109271353555622951712313286720),(1573,1346955841098654691010142519455),(535,406344134183783638025819736021790314062919185287315473)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 318563163990597573 370632293799103758 104367991071907594 58619184742565983) (.w4 167586387690064266 314761997792125733 120973107686082542 108439366608818842)) (.seq (.w4 126878206731027626 244960627285626386 125752723387124354 292666860492489318) (.w4 12464972462494738 35820875607115870 176277292613831774 138279884640162714))) (.seq (.seq (.w4 42713920400593526 72833649813684226 56790666870852270 175860023770292166) (.w4 117632666986031242 35684209687337985 125752809267856690 176701339293258886)) (.seq (.w4 59322348292608914 183313978315966030 368244712914357518 126461891089334358) (.w4 175860023997703006 228497136012470410 225676434720622102 115060166064151234)))) (.seq (.seq (.seq (.w4 68049451150935442 184016003339190278 74804807625933838 311391170060553730) (.w4 108729586294787598 278308699183056002 166145670920998254 42719164375441850)) (.seq (.w4 56790512250062486 117591765819531206 3037093936435034 318563164202926082) (.w4 175860023997697562 231164834689296522 325044235325613034 265927322034570498))) (.seq (.seq (.w4 176277567521367014 44403981133483002 286191415645111666 138280176607757394) (.w4 70461428929142 11896194025726382 279578879649582598 370641897582302086)) (.seq (.w4 99152293520444686 103095890605181690 200068211780423186 176560563047306122) (.seq (.w4 38916902770508990 127015701469922858 89729651542395934 237926200996464210) (.w4 138278170925010014 70461428929142 370641897360007598 56790512325304074)))))) (.seq (.seq (.seq (.seq (.w4 222828735148400582 51724869157716754 41456714710452926 175996097072794482) (.w4 104502973304607630 303359658304279402 286191415681026762 126313590273016914)) (.seq (.w4 279578879764267118 370641897582302086 353499731921850 36521384717386770) (.w4 138279914665614158 272089480300663414 286014537059992274 311391114098445314))) (.seq (.seq (.w4 171636627906041398 96199409942467470 25408775426478826 74244640839240902) (.w4 286191415645119462 11892410278546526 126452751516503310 370641897406013194)) (.seq (.w4 365152671339970694 200104762005983066 305196860870695905 25409222062316390) (.w4 74244640839240902 174871661638128238 59322464141770886 183313978315966030)))) (.seq (.seq (.seq (.w4 3037093936435034 127017277887807490 126452751516500306 318570448348716810) (.w4 200103391866071334 239187139102187449 107878538331627022 42714968060007022)) (.seq (.w4 166285562467912798 303359658300221666 318563163931477546 125749845942275342) (.w4 127015701469926966 365148780359919910 249606051172752911 103094082363138530))) (.seq (.seq (.w4 66642711895674386 200066601238077502 174730662156641254 52848230404395882) (.w4 286191415679452822 166285562467912798 303359658300221666 126312258841937450)) (.seq (.w4 175860023770284142 117597482613942410 278318259784025643 3874135714631022) (.seq (.w4 368244712914357786 365148780359912970 127054356403135326 325179565379885209) (.w4 174026970459212794 13873880539795290 303359658337174566 126453722170983506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175860023767802718 323451074345379978 233557373179463230 252273088308123386) (.w4 35686456014212114 106610917579884342 58338272463228430 177689825921664882)) (.seq (.w4 166145984614566842 97884922516014270 111400579066823762 166285562406704218) (.w4 126461891089334358 370641897406013194 365152147406784150 109007709920798946))) (.seq (.seq (.w4 45110202786580834 126594459849793938 127017805931938410 3031450298292490) (.w4 56789387162615810 166285562556391366 64954042410019042 175860023770287622)) (.seq (.w4 117597482613942410 239050327112843883 238204665231772698 21746224985084950) (.w4 310540100639984246 120972364548869138 126318752924239670 59330122183414534)))) (.seq (.seq (.seq (.w4 111402455902128814 166285562406704218 303359658300221666 279586331710918154) (.w4 126350956719051654 44125074725080593 73681562160139710 242141054493854678)) (.seq (.w4 106470532106618866 69877659919258510 286191415684171798 183313978103761930) (.w4 108166262517465174 56511567018925998 71672384652278 38917770274480558))) (.seq (.seq (.w4 175860023770287374 127018940102812510 368244712914359142 78463603483715722) (.w4 71707728444331766 109003098432276862 20204099773468162 311385011073912310)) (.seq (.w4 105625265540369410 65518633314226802 286191415684172490 166285562467912798) (.seq (.w4 127018939760453858 35678677894237194 303359658337177102 117587359196971346) (.w4 365148780359912970 304310823173694302 126594558446738130 11903555702820698)))))) (.seq (.seq (.seq (.seq (.w4 175860023770287622 117597482613942410 56790825849884175 117591765819531206) (.w4 3037093936435034 318563164202926082 365148780359919910 315710559503191578)) (.seq (.w4 14713649688021802 89586178151615234 211880304044999194 245941499030340630) (.w4 92819674337576530 109010795010531910 126737232941881018 170367937409123026))) (.seq (.seq (.w4 185428635324453614 171634746655446126 166005255715885966 174730902682014322) (.w4 96195883623977834 111402455902128862 368244712914359386 127024841042755670)) (.seq (.w4 318563164038037842 125752809270217998 370643319040181330 56372228554071818) (.w4 27655665963440382 74665015176403506 166146959508048854 32581151620666194)))) (.seq (.seq (.seq (.w4 138280176607757550 70461428929142 126312258823987630 365148780359912970) (.w4 109145511009919838 85078123518332430 335034398128678242 19917599565356978)) (.seq (.w4 94649798753458334 499850459024410 56647962284722094 92819197740385874) (.w4 310546873851119358 241579216741671570 38916000849534694 11896181130466414))) (.seq (.seq (.w4 111397598358866934 126456221830681690 71004998830596958 13020028065482690) (.w4 173745740264439894 303786088420410958 166149137238532038 171634759535628910)) (.seq (.w4 368250781738800006 305613644372677239 310537270329809118 92677390867699974) (.seq (.w4 311101951047173918 62278106031525430 105628718646239954 67072651037579482) (.w4 166040281173659354 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1190,1025091429740437886309904883851),(180,84629271921974780071452679),(1181,1409101),(1179,33400342362260227575256603949510688813)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 166040126545668233 269022949615667157 336583936349636306 175856720930610562) (.w4 166286730692596622 88173846836217522 56930206038296554 57212024728913562)) (.seq (.w4 176279096661968546 299852456777288658 84383267624126518 77904111953414095) (.w4 105201622897859038 104644286215030734 73255716028219394 56654404960455114))) (.seq (.seq (.w4 88596432963438170 59183414594309138 311813055934301858 106470167111600478) (.w4 107880664434807710 223846198863399834 133773029576607354 175856566363426106)) (.seq (.w4 340802185968199818 210194632266944110 286903040206375018 132363799002286070) (.w4 185571344465461270 49050315432724950 88875726334001362 56656388976347394)))) (.seq (.seq (.seq (.w4 59322657476773454 104500877368435018 223846198863407330 19777252928325490) (.w4 166009383134364978 171352966740250374 30618402287364234 265783779749072526)) (.seq (.w4 108445826189950982 81003106925610570 214000969690325222 132366109875964238) (.w4 166570495043505934 229616435885969242 368241418643377146 46795818445637490))) (.seq (.seq (.w4 7252123436650038 119141115048955102 171353258789114478 61719703553812618) (.w4 30612875593057866 132367746285639618 174873985377311562 107882962232480586)) (.seq (.w4 368240241967826802 124773299046253874 133775125444888642 223843325376929574) (.seq (.w4 166285472257477946 251614588259472262 138274584469509549 308710981552642950) (.w4 176138204623610514 46806452678499582 135324161257967158 135750062878821850)))))) (.seq (.seq (.seq (.seq (.w4 280565412322807514 247177892406700170 132364542278305278 225539936339824270) (.w4 135602384729736922 92544925247800906 311391169932233294 115904999015907738)) (.seq (.w4 119141115138736454 46806452678499582 135324161257967158 135750062878821850) (.w4 280565412322807514 52256471034570890 298716652829868042 39343294330116938))) (.seq (.seq (.w4 217520773071242 248763305660186626 119137473006476166 124765211522047230) (.w4 365151975714788230 368243858242212470 54261712907576847 268035768491245786)) (.seq (.w4 138282547645193454 19781586536696826 124767925966547170 365151975714788230) (.w4 108446916223537782 83818792971214178 135601671729258218 339951405368807090)))) (.seq (.seq (.seq (.w4 247494499216727002 105628864700289630 104926628814854526 261142045395584634) (.w4 128002174078747186 124767913192661662 133775125444888642 365151975714788230)) (.seq (.w4 247177892486124150 132374248607776770 59464069383788646 92826400224513806) (.w4 14435095460776962 124771752973110290 19775045457741890 166003503495319094))) (.seq (.seq (.w4 135327657413905402 166286709179879130 336265800757613318 267895993157749770) (.w4 226520181043044934 296182115419100522 774148567532914 171636932907827202)) (.seq (.w4 105632047125304206 112948665651108222 128002534637635934 166292485944054662) (.seq (.w4 267866062622632162 331090806289140746 3448135067961162 92816392950711498) (.w4 169097503444901546 58626207180590098 229616435743885662 2889261131828218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112950881852260954 280567014341415814 368241538959616138 298722631445413951) (.w4 344742866538927694 49047025429453414 245798025600763094 3451360797203334)) (.seq (.w4 46803643752055834 296463607287058194 175855621653990538 166292486045766406) (.w4 256919568771095371 49055984731098018 108161877574750854 62279566479006538))) (.seq (.seq (.w4 276197340255944802 339673563837433138 21185134593903546 286896816999694418) (.w4 175855621519517922 166292486045766406 178532034602769227 104641623515275670)) (.seq (.w4 132363623059620282 49474559530046478 185566598459893150 107880655836222074) (.w4 106479147833689834 276197340259090530 135322541784630578 365151975714788230)))) (.seq (.seq (.seq (.w4 165864684666065526 246648059846267490 245803188124189958 119134350508364954) (.w4 2885765220207550 135750062914740458 135327657413905402 175855574274870202)) (.seq (.w4 286933629228356358 132364464841100909 107879504888012006 115897542976022754) (.w4 175856566412312902 159639441122857734 159108560425388574 156856743430394270))) (.seq (.seq (.w4 155449278350296226 153619678115729722 150945579935011066 148834457478566706) (.w4 146441842864492658 145597697105793350 144753328009449838 144049679221592474)) (.seq (.w4 143064551162188222 142501631408411098 141797969600123386 141235041121014282) (.seq (.w4 140672108346937886 140390642079179358 139405496720757302 152634829215175242) (.w4 138561153493307246 138420123750434254 156716130504998922 256358607241678830)))))) (.seq (.seq (.seq (.seq (.w4 174027236716125118 164881911304360778 315327387264160342 274790137266113370) (.w4 247918051482206230 104502969009378186 280564862597140330 84664046856114458)) (.seq (.w4 170647497042362930 58338890883860106 310540586082833298 184860961158269522) (.w4 348115919121483422 311815143392874202 119134505243447782 223848341950370414))) (.seq (.seq (.w4 135565608262898294 207660644535179202 138275104200660782 311530056189282786) (.w4 107878585662905794 124767101307660514 365148642824360566 115903774969994691)) (.seq (.w4 132372672561349406 107879504888010158 166285150091284186 13873786055234438) (.w4 277369643189075970 200767745913198421 135603690582381150 70392583487666)))) (.seq (.seq (.seq (.w4 268042112431227086 223846198863399834 166003503283774978 107880522856071730) (.w4 58901832357054530 58338890883860126 310540586082833298 133781606336498258)) (.seq (.w4 171493704224412550 89413938399488226 108159249024747986 107457112006926782) (.w4 13868443125088258 169381787251449434 342349027971240658 74382956005232090))) (.seq (.seq (.w4 184860488687747634 92967567365839114 166001609235302046 104921577895306918) (.w4 171634600631145374 175855574409350138 166040126731129606 206963975040861913)) (.seq (.w4 108721894021602062 92959252389110398 58627615756060702 368244876154048054) (.seq (.w4 175855574145239994 310718264760406790 203724135103141693 165582716824132538) (.w4 244147650145622810 0 0 0))))))))
def a12 : List (Nat × Nat) := [(2215,433331003426893781970541084717),(2038,76775644757390885495767085),(1179,631401409712505068766313840685),(2207,23294600426855475252148173052598322576670583029806),(1734,529675112866902989851005617206472736103322556339546581896419117797329670527341611522896044038)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 39336641254857497 261421213912601962 2892684096243058 21189554357739754) (.w4 166286709179485322 40715769541366534 174733217757072394 43699000910224154)) (.seq (.w4 71672312438022 296463607367801734 112942481140686630 171352966740250374) (.w4 26957238996543626 202035100663615154 246503448226105606 175291258366136154))) (.seq (.seq (.w4 178535011178716094 261423185458568430 109993354487206666 62285819862124902) (.w4 229757486656589114 2885765002365946 368248200404213994 135327850499086554)) (.seq (.w4 365148642815447942 131103844621393159 178534736258471786 247910818857944798) (.w4 73562069607102 263110231438464014 169525217602641950 133776353781813890)))) (.seq (.seq (.seq (.w4 11755216025494142 105767514805439710 112950881756447322 166006699003551526) (.w4 166286709179490266 166817087388717830 168117146821402602 256775553978008682)) (.seq (.w4 108159540838203410 46523242777484970 108724870171133190 115899222472989958) (.w4 105764581342776634 112950881756447322 223851730622419566 135327657413905402))) (.seq (.seq (.w4 365148642815447942 249883629573737402 345583082508592070 104500877512085170) (.w4 135319737412561122 175855397998632370 166040126731129606 210199481364451973)) (.seq (.w4 173599917403078834 293798614419963926 104508728496954246 27796296202660066) (.seq (.w4 240873089941020907 175431463354573690 260580908088628086 166008914964451998) (.w4 280571420915600378 104923927199550394 267615969823366578 171353258753466330)))))) (.seq (.seq (.seq (.seq (.w4 342876773148207242 298433846366640686 365146705861222554 21045329355934618) (.w4 25125448362328854 131099004252130526 85217440434692326 132373694844569334)) (.seq (.w4 105626777204237734 27797434233719798 128011983607367666 311525147094353946) (.w4 166708634031819778 119142446604554862 175855621578235318 365148488303055622))) (.seq (.seq (.w4 180495835271177395 73679268578403214 135180408585389706 89018198754403506) (.w4 138283629758456470 166004955058868930 280563475292951454 58338890947428950)) (.seq (.w4 119135132397938914 128004888422325686 166292485944054662 129977270397604463) (.w4 315191855181796790 338970378971318646 176143315685674674 107737770834992934)))) (.seq (.seq (.seq (.w4 119135132397930106 128004888422325686 81278126524273414 188239231878498258) (.w4 310540100639984274 138279914745041798 169101257057577186 166003185667345410)) (.seq (.w4 240284422651979914 34130208996529202 67204923091130018 107880664396799474) (.w4 286894012371241882 45258340342500262 166286709179483426 65663541033636614))) (.seq (.seq (.w4 108729186686273106 66646129635338378 71426876050974026 339117322744178378) (.w4 95211060678821154 56931013494638410 108158677590411862 166003185667351162)) (.seq (.w4 21043546765594166 267482834455564038 286901537003602710 171352966740250386) (.seq (.w4 53973820150098058 106473607542546986 280563475255202414 27803816635862790) (.w4 166286571863739706 166043807518102406 250028190567439713 49048275309373014))))))) (.seq (.seq (.seq (.seq (.seq (.w4 352069240292542 298441667662249986 280563475292953478 27803816661549654) (.w4 175856566363426106 138279918968711306 124729860802685154 72976388697300370)) (.seq (.w4 89027462996498722 311527603920374406 107878585749410770 128004102302146342) (.w4 166292485944054662 57070869708772202 67205344316822814 41306455105672398))) (.seq (.seq (.w4 171492849702083462 104923927199550458 27803816878474874 109995102689758522) (.w4 171353258753460618 41346703273175178 275071423153641433 365146705861224030)) (.seq (.w4 27796296202660066 71573931444444811 108162757889172646 176560545862980510) (.w4 165582729896863882 7392023122322599 247917480251565730 32021779462694054)))) (.seq (.seq (.seq (.w4 290272463692699938 41311506015657278 280571420915600378 267475726249954294) (.w4 286901537003602710 171353258753460618 41346703273175178 243264901141038277)) (.seq (.w4 168116056091853958 174725594179241102 368242930502935702 175856566311788326) (.w4 229860756253119238 135181894509075542 65664490342647654 92819210449258070))) (.seq (.seq (.w4 310540568796924446 108724870199845522 171492535913743510 368241418644033286) (.w4 267615969823366578 365148780254401286 41346703220744154 263541987175376401)) (.seq (.w4 239887274393278294 293798614419963926 104508728496954246 21043542461458658) (.seq (.w4 77619015397245718 105628851776590958 91551551141774970 89018198769338186) (.w4 311525138504157150 24707363289016458 115899355539086559 80435441286323422)))))) (.seq (.seq (.seq (.seq (.w4 81277903198423146 89019186594514522 108162208257214454 58338976982043642) (.w4 62706718053572018 171352966740250290 192707176021698698 80163423983446)) (.seq (.w4 368242827525824802 85500392876215226 339252781717725938 267474888973026454) (.w4 135319737400495418 365148642815447942 343330354030026714 66641251691073282))) (.seq (.seq (.w4 91130360589133318 14426973678412410 77625832407372486 339251755390404990) (.w4 27800719966536854 267614114482560434 280571420918747914 135327850364079034)) (.seq (.w4 365148642815447942 129979808729174639 61433792771196598 176696795195182054) (.seq (.w4 166284879658685334 41352780656612230 81566881494403565 105626085814638542) (.w4 315471091535945982 135744084295092870 135607113536308374 52847646490306730))))) (.seq (.seq (.seq (.w4 70392396842078 58620456223318174 119143352774238466 175856566363426562) (.w4 23619951582324874 49052815047599657 365151975655670238 82966696256442998)) (.seq (.w4 259029179247823774 286331680752871298 26816291885089426 115900549348138790) (.w4 339392578761851222 368247800978015978 64249955689503982 108166266794083922))) (.seq (.seq (.w4 175855634318033726 41352780656611958 216106551596623733 277470218245836466) (.w4 89018198774712138 23576830138065558 105632047128448858 115900549447747202)) (.seq (.w4 297178444502204758 339392578734067002 365148780254401286 287184588160402583) (.seq (.w4 171498441440564066 105632047370931194 175856566363426562 248753517148842122) (.w4 262511857661710974 90989408387539718 299470610 0))))))))
def a13 : List (Nat × Nat) := [(2038,8855211861932901924909),(2561,190835578212544122986840967441716606887823887286140935),(291,302199323310940982118422467603341559185412),(1558,179609784649186577137078232753295823323732495998001200),(1847,2141083896525392307209865402845084155021336601),(551,41542228952002748511090668513675132976),(1179,8855211861937398333485),(1523,42041399406567205638299229996704809102),(167,130966259631726262922728032400565860216217669705334788),(1350,5753826394266838002150395773909769671147790353),(293,234140689140196640143194718007872844865540),(292,234140689424160286578257020596835464994821),(2284,344404805960418160709146253795808714014796)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214417602964431793 277752655301644046 293648771616547042 21043478143376262) (.w4 62279566384367234 267475232585885922 41311506177396482 365148642824359050)) (.seq (.w4 363317826153452150 26812074253946634 132367750502356678 214423242303932234) (.w4 284785024380110418 108164712223150966 41311536081346786 12036691052136170))) (.seq (.seq (.w4 107880664369405362 135178999761280806 286898436031456686 175855398027333382) (.w4 368244713125647110 88597442435253399 308567027068766718 105209941939918722)) (.seq (.w4 175999794795184130 21046609013707530 174730894092207746 71567042258734938) (.w4 135187379255058686 166286571719697838 23619951793607558 205128855946858125)))) (.seq (.seq (.seq (.w4 63693108743308970 32583921946525698 173600570379538190 107880518266987766) (.w4 135744595414556454 368241427193601742 166286709164410722 355405811411129094)) (.seq (.w4 132370202846757658 64249143838973646 89019169414645322 260584966758142674) (.w4 297167926170030750 138283604050775354 21048816869379066 128004192686509826))) (.seq (.seq (.w4 166292485944054662 3025927129432735 247918051482206230 173600570383048535) (.w4 216106555988837826 107880651447935798 368241427233972006 81281128802751442)) (.seq (.w4 108166266794083922 346576206861936778 71569151325048122 108164712099291038) (.seq (.w4 165582738299101014 107876545419219550 135178999761280806 286898436031456686) (.w4 175855398027333382 368244713125647110 351633059447997591 267472445150668406)))))) (.seq (.seq (.seq (.seq (.w4 311390761910340922 58618424574149894 105634722893073974 112952191844680278) (.w4 171352021950861934 41352780660806262 316702671088328089 279014679942728478)) (.seq (.w4 82411418259623698 221039403240720902 775256678531618 176281270023553026) (.w4 132365508419720086 119143352817493246 107875927047871922 365148642815447942))) (.seq (.seq (.w4 205241015872851802 261139837846358554 227090213443014106 365151975718982406) (.w4 368241538903904886 199224508430063927 70933780696850 205551068170884378)) (.seq (.w4 70159925226705638 64249474551449698 89158936240129622 260584966682905050) (.w4 138279919128611842 105767471742132006 132365508332424414 119143352817493246)))) (.seq (.seq (.seq (.w4 112952191844687282 135327850364080750 175854784135365782 346471655410963062) (.w4 272825159638123657 272858162093294898 85500831030256425 279052638942207738)) (.seq (.w4 249457221783067325 175434637428851234 29485931889368042 315190120070850506) (.w4 346851678336780582 346430376475824770 297170524834827954 105772385195329258))) (.seq (.seq (.w4 21048816869379066 166003314542448386 166286571740536794 346461772871701382) (.w4 315325097958383353 266638349467979534 39337740773431434 247918051482206230)) (.seq (.w4 66502502723030010 135181993531870226 365148780254401286 277017500006289242) (.seq (.w4 365146705878648114 2509328329020022 135747387368214285 89018198784802886) (.w4 358391314935390870 351917725599075346 105624127430927786 107886522867582102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 166003314542448386 166286571740536794 191871319548433286 49057595517632958) (.w4 174590208145032094 46804606058299394 315190120070841158 346851678336780582)) (.seq (.w4 108730647042790018 62702186814054654 346435680728590098 339392578523433938) (.w4 107735189588216970 368242930472525786 166286709179490086 50709436884652806))) (.seq (.seq (.w4 109427531341169818 101548705876738062 57072172115493910 245943938641892046) (.w4 108448690997759758 29776396475767830 5283482062883826 171639338139845382)) (.seq (.w4 314200078452722682 278874780011923510 223846881763200774 175856721089858962) (.w4 173745735961618570 50876827655017318 774363506999298 292770714198548638)))) (.seq (.seq (.seq (.w4 135745308382266498 72842106537711550 81418370086012898 315191241096241962) (.w4 325881792674859290 171630000572534234 73967138756168698 54255897572212738)) (.seq (.w4 278453340755132426 135325926458854538 71432837624827282 50880641535125730) (.w4 171353258753461978 135565895840508042 303929901205362038 247075116958812426))) (.seq (.seq (.w4 16687861390708498 132370804275218414 33286028804949414 293656592736387082) (.w4 229616401424784262 314200078452722682 278874780011923510 223846881763200774)) (.seq (.w4 175856721089858962 368243858241955978 51868286490019239 342631855913766674) (.seq (.w4 135600576528189702 325877948545042006 8939547160412162 178535011129955026) (.w4 260576685908100162 171630919780733598 119134599670205434 112945916840452834)))))) (.seq (.seq (.seq (.seq (.w4 128009307802509046 171356647477287130 173886241706939270 368243858249945930) (.w4 135607457133663051 211336232113450 223286203590708126 168256797722609926)) (.seq (.w4 68054394660785374 310546418584586830 173743747394380434 58479718632854374) (.w4 73967138756165926 135327605636533978 223854213130297126 175856721089858962))) (.seq (.seq (.w4 204532058318121098 217661153928219654 342628132159950610 57070788910189094) (.w4 298154853795038798 315191241124160298 278451300484843802 171634738225548978)) (.seq (.w4 166703870691449214 314200078702546702 278874780011923510 286897100317464794) (.w4 107886522725506854 166286722100171358 343234693182984966 135742890413199025)))) (.seq (.seq (.seq (.w4 81286355874814194 57074628578182810 89158253287638610 311522445513787874) (.w4 5425331857069010 108164712173339766 104502823136072354 278593996555616550)) (.seq (.w4 133773239979674938 135325926458854538 128009307943669138 173745478209186018) (.w4 175856720977531794 81989221972027530 132372105457502538 343191683374326326))) (.seq (.seq (.w4 173745478368169742 73967138756165926 133774274938342966 368246469686922378) (.w4 280568938441019142 166292485944054662 1344382980494155 30047890016763910)) (.seq (.w4 289431719646661626 336901600661279594 135463640042378693 87894562494159526) (.seq (.w4 316736205144654690 83950334864064798 135741309666927346 104505309833404574) (.w4 138279889010759454 115904423510081802 9398266840686314 0))))))))
def a14 : List (Nat × Nat) := [(2005,193303481897678071863443994018820460216326),(1894,11142405439800014659591),(1938,285878308011464504781136531317037564139436839945879558),(1982,2843685332568575398281551953330644835812245562),(2038,1080958479239856173),(1234,8855211817401741328429),(2393,234131882294723853516427705294435276423172),(66,1719009870630615556002140295694217032315597806041503528012951375959511471676690266432993382039556)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173741033131278601 278874779950450286 133779544825080034 286897100399903026) (.w4 175856720977530170 307304447254833290 178534736168818538 107880655781698798)) (.seq (.w4 119138413765142754 365148780254401286 250031347316725659 302521779217828354) (.w4 240037383653756378 59323533758891658 245526214381864526 52848522558767970))) (.seq (.seq (.w4 339820271406481802 135741309666534462 253123938630697226 132366105581000602) (.w4 119136351973483878 107880664434807710 278874780011927326 135319698757851354)) (.seq (.w4 286897100353249314 166292485948248838 368243858249945938 115903341183411559) (.w4 124770653403415782 107880651545581070 166292580467681418 79450277688869258)))) (.seq (.seq (.seq (.w4 204286238934765018 107177616842624222 316731450644834034 135600714006989082) (.w4 274649210966051154 208228838751276818 278449436553188174 289436925130641074)) (.seq (.w4 19776866385466214 112945916872037194 122234638456135414 171353258895548378) (.w4 253162795115948170 169518307157681725 260576685908106430 347558952092897950))) (.seq (.seq (.w4 280563372363284774 106474741186763134 173749262100922930 175856721089858962) (.w4 174871661638264970 135716404567543642 305622341681485946 79871569235726)) (.seq (.w4 19777837076781946 81277860278244170 56930128873462002 336858496529926734) (.seq (.w4 223851485812035290 280568938441019142 365148488201343878 220894971165124834) (.w4 305615091977102382 52148790722497582 168116055915824382 18656171889983494)))))) (.seq (.seq (.seq (.seq (.w4 247487429571837954 14426973431734930 174735871898620614 107879504899281746) (.w4 122239070996859802 19776866465161178 166286709179487050 59575975960449798)) (.seq (.w4 232711333432854102 57915544592914030 171353258739436858 232755859304425610) (.w4 59321119874811529 301389350693175578 108157986019541534 175293899979031050))) (.seq (.seq (.w4 232709765795224866 216950117532372590 255086699807183846 175997621547762070) (.w4 122239070754378642 165864183209855954 112945470148904838 166292485944054662)) (.seq (.w4 109996982800066786 135327657413905402 175856721089858962 106479053388323034) (.w4 196121496762553162 224836467805982474 316731450618218946 348540532701071698)))) (.seq (.seq (.seq (.w4 208228679606665610 115900768631198314 132366105538399854 173741033087114322) (.w4 368246469686922554 280568938441019142 175856720977530586 195277071762040970)) (.seq (.w4 224828139864392074 210896936755603018 301398563508389454 175995530113389522) (.w4 67770188293147642 171351527838647918 365151911294472822 92256487184247010))) (.seq (.seq (.w4 365287271412729642 344318403563686402 10774756831340286 348544720001109778) (.w4 195280830976825170 57921261209717014 171494000528525190 112945916868889594)) (.seq (.w4 122241746627010294 173741033078857690 171352966740250374 255130714771499146) (.seq (.w4 44124739579612937 175573824446470398 175856721006368270 13867717449820298) (.w4 234120777391377382 178677487965113818 188664489431991326 115903405716477398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 350791460526950286 316731450644826846 49048047709653850 135741451406999946) (.w4 248764147154616326 208226502222486406 105487835066208866 135603072142344486)) (.seq (.w4 176278752999579374 255097136685326058 133776285088416306 135325926458854538) (.w4 175860053984480658 368244713125647110 239053149070990239 37648865201167874))) (.seq (.seq (.w4 34551055591740490 492806761810402 38356414032974710 258043411117709630) (.w4 248758632517278958 342066603771895530 176281488802914030 112945916868889594)) (.seq (.w4 122241746627010294 173741033078857690 171352966740250374 289431732345579658) (.w4 135748035708230739 225395225849693626 311386767653802758 59468471590913826)))) (.seq (.seq (.seq (.w4 108729186686273106 344139906038179978 119142786099127986 188383985181066670) (.w4 16819867172800154 310537764225485390 14426973431734930 165582716906572818)) (.seq (.w4 173741033087111774 223847057855286410 368242827395404690 286897100317466406) (.w4 166292485948248838 319686431334506231 368242930690236726 21049009913798438))) (.seq (.seq (.w4 166286709179490038 57465209987863302 324472463602681422 58479924950009494) (.w4 192887640648779374 105764546868874378 271138775204437814 176696910948664690)) (.seq (.w4 280565558347764490 286897100218106618 278871975584009782 135181650000678662) (.seq (.w4 365148780254401286 26107489258216987 99861496550067234 108863756682464014) (.w4 230036118390773066 165723454479733834 315325458659082254 32866423608642054)))))) (.seq (.seq (.seq (.seq (.w4 100283511495656354 56928647227054538 311525928808287370 5704010829597238) (.w4 305472451650849794 9500929659181958 135186631819854794 107885453278650678)) (.seq (.w4 21048816869378970 28640897182535430 175856721089858962 271174466321197194) (.w4 280563475414458677 135319737418452370 365148642815447942 271131216105374458))) (.seq (.seq (.w4 44830441523421711 74511271920850 232291362761810718 368242827395409670) (.w4 122231382687424294 135320476145360858 14571559322325894 92958852957932546)) (.seq (.w4 351538204933431930 112950087510462225 92122047135688454 310540568824841810) (.w4 368247912637473426 119142794496515878 365148780254401286 341926996050746907)))) (.seq (.seq (.seq (.w4 85364435954633350 368244876048795630 351185653855494910 272542366266229182) (.w4 341925634259361162 338262555535934366 62420265329698250 57922231862886718)) (.seq (.w4 135603085049793674 21048816869385826 119137576244940550 166286709305970354) (.w4 205522306163086086 175578938635552634 115908555482800054 75931876018689746))) (.seq (.seq (.w4 76211813183196146 56930060003772678 311524618843261418 340378737436595154) (.w4 345725778639391014 107743109450632186 271134810791412310 57922231862886718)) (.seq (.w4 135327605847428234 175856566363426106 80688317203556490 32018760100940786) (.seq (.w4 124767320355971366 57352774982898466 58486014992651550 280566537537784826) (.w4 57917515933092854 365148642824359050 172371539888509558 0))))))))
def a15 : List (Nat × Nat) := [(1653,477901681356174690383871279120),(1981,1080958473803923501),(1926,8855211817401405775900),(2429,42374274280795895831931205583377629242),(1460,1020119116331648834927814910092),(2456,72541895334273998618206236),(1224,330780208469010847118428656470635201591856784224813072)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81281159048269365 92818110939989606 108724870447702650 107885642148423266) (.w4 21049009913800930 171351527888461558 271141914772968054 135609514544375215)) (.seq (.w4 241437676093113018 314206005566573550 286897100452727802 62421205956362838) (.w4 339392578737475250 171351527816367014 368250781738144374 319442271008891595))) (.seq (.seq (.w4 64674684924922433 368250781903948294 346855723122263946 135744062866523410) (.w4 281129019453416310 280563475162400114 132367243614028374 104930155008433690)) (.seq (.w4 122240071500497730 365148780259123162 312762464028267126 135744634300467822) (.w4 238622372246786770 56930055884969006 89019182344114942 188664051596461706)))) (.seq (.seq (.seq (.w4 56792698400605846 18508008654838662 128001641421668354 104921565011190474) (.w4 176138204553483166 286897100534385658 119138413763560022 339392578737475250)) (.seq (.w4 365148780254401286 166710970542367435 194718361889608318 10910512175317834) (.w4 10070296002364318 310783867098169366 94794710721825250 82412333133400326))) (.seq (.seq (.w4 62428219537957638 262583574139570158 262549923050891433 221034635710107410) (.w4 775256678531250 107882850682863618 135327657413905306 119142794637675922)) (.seq (.w4 339392578737475250 171353258926083210 138240599608993930 115905763595460534) (.seq (.w4 84796400592031374 315190854568184694 269870604415865982 104500877298697034) (.w4 135319737251602214 119142558270555886 10917512787077346 175860247104659190)))))) (.seq (.seq (.seq (.seq (.w4 81281128802751442 89018198784281146 355405579482899094 234261687668516482) (.w4 269868276710448422 311525147094354182 128001946203263646 278875463048432634)) (.seq (.w4 119142558270555886 112952191844690146 365148642824364746 346992496308359798) (.w4 112943035108098090 122239070996865738 365148780259123162 313395476709446262))) (.seq (.seq (.w4 276626579522260825 103234948596826798 82410932772735338 29634031075664638) (.w4 280563372150033462 90005753433885686 220749810725233298 271134810799802998)) (.seq (.w4 114634130986838242 310540100639983258 135181993546943506 286897100451161518) (.w4 166292485948248838 32018532475510779 107460440438677642 262552933691232014)))) (.seq (.seq (.seq (.w4 10915945124537074 280563475235540106 21043542573780370 132365512742215414) (.w4 135189595458182682 175856566363432366 92115166527562386 108729186686273106)) (.seq (.w4 135714914211013322 112941836804498866 29345186119884274 56931125364067894) (.w4 311391169932233294 135187920411231494 176277340107384238 122239070996859898))) (.seq (.seq (.w4 135327605550948314 365148642815447942 319831060074896923 135327657413905402) (.w4 175856721089858962 271139281949108362 135610197293443023 94795084426447558)) (.seq (.w4 135187778732625674 293235509871181826 360502884141573726 107175740150719218) (.seq (.w4 262689805545311886 174874453435554082 322221926429558398 176138204553880806) (.w4 280563372150035354 21043542573780370 271131619821686534 132367514137468662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171352966740256718 340067100220532874 280563475292956670 278871975540886930) (.w4 171352966740250374 360263727499257994 496801027790173 12737492198563062)) (.seq (.w4 310261761052579470 80433787537264238 135750913292575154 107878731590084606) (.w4 135319737251602214 271131619821685686 62983932378291958 358532791344898706))) (.seq (.seq (.w4 59466818107675526 56930858883549210 93100548005104206 365153556204429946) (.w4 295629662302676943 368242930683684814 286897100317466406 166289616995421110)) (.seq (.w4 278882476632511238 349108353155900647 271138933927781606 135327850458324726) (.w4 368242930537927430 135359354269671206 192185765669439297 29910025664007822)))) (.seq (.seq (.seq (.w4 331095573852127818 52856919121007986 293789509089951830 51448595148249990) (.w4 229616543260150838 66359626491038714 313636939565697374 291541845354555618)) (.seq (.w4 122234638372245046 365148780259119734 342487626497565395 84383267721384982) (.w4 238168910928610946 188380068156476442 343894885327242834 108720154325885562))) (.seq (.seq (.w4 296324351834786818 58621302280883986 128003007038038110 229617342124067738) (.w4 368241539013217274 175855574180235102 313673752015868678 135604712627054337)) (.seq (.w4 286615058374926986 107880518296348030 368241539013218054 175855574180235102) (.seq (.w4 313638567643779846 177965880709523203 56796499435526754 178534701957057130) (.w4 108161877291894210 368245009444573858 14288984780775206 30196525762544174)))))) (.seq (.seq (.seq (.seq (.w4 365148780259119734 108866844725380547 186972946809298346 64249603427998130) (.w4 56928406397191170 310544812252528642 51865082478666386 273105234431642498)) (.seq (.w4 176138346225664858 109150484579814394 122232533922156294 19633315663908570) (.w4 171353258961472650 273145852015093898 198659801791138253 201889668744779279))) (.seq (.seq (.w4 329962342297707182 171491157334232538 66361056849628154 135744449401129318) (.w4 365148642815447942 187681830051745542 327566506423288286 109146997066374022)) (.seq (.w4 192321584427142918 175572677455710278 166711069055066358 267755784022069866) (.seq (.w4 167832755702276758 198655103040034006 368245992783154170 66361855472246566) (.w4 351354586408616342 273105238728319698 175855574180236602 198691224029565702))))) (.seq (.seq (.seq (.w4 129981131639822461 107455591399884218 124769841793142542 74523697846620902) (.w4 61293837229957898 56789318244173642 92958848425724370 92819197598042698)) (.seq (.w4 108729212658846238 135743891037427214 351354586408623698 62278363966407062) (.w4 107880518405918098 119138413765142754 171353258758838490 96309198970366090))) (.seq (.seq (.w4 311528638932650722 135611056293745618 11051116470143994 133773244274642058) (.w4 171353258977201466 343656905639139546 54541353753314265 246227634139632818)) (.seq (.w4 167832755551405118 343620552928994394 107882292165151642 305329983172185142) (.seq (.w4 112942171658453854 133775112361812706 171353258977201466 365151975763682002) (.w4 327295677788033654 304843778 0 0))))))))
def a16 : List (Nat × Nat) := [(2269,500916914331699803024180572995779580788783),(641,77078356066346638960205969),(1865,631425892895511668012281471034),(961,131952938696749),(1372,77077913200367084785369247),(1333,28580957755456243415309534452500504618),(2228,51986688223767367967293468),(2441,3549847570399862328829396262428700),(2325,92159253544391249119977306051852613399622278092626741292546883589)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169105595178881669 42720869634739218 30338246672188338 107882292324795522) (.w4 314199889474816954 119138366385227834 313638722086316258 305376308806490330)) (.seq (.w4 131102027730720429 336576085089914078 4718015199650878 107174915311471618) (.w4 311522432837162590 316169849396994682 70441941240586946 56789305357961254))) (.seq (.seq (.w4 289992530455759314 84516003694447234 112942171844448018 176136873018467042) (.w4 119138413846796062 171353258758838490 313636716327676042 88879024868860391)) (.seq (.w4 59324989595657290 366701831893224322 109153160341032074 223846267535429382) (.w4 365148642824359642 64222606261949046 310543549532146402 105345327959057042)))) (.seq (.seq (.seq (.w4 223280302574734558 265223935242731542 329117809864540706 174871897893442662) (.w4 138274726352458598 19640454026428418 337703050030153770 14295981307267950)) (.seq (.w4 105632803041379158 135330332936053458 175855574274870586 313673752015868678) (.w4 214978998191327261 172199108612167406 57071059501127330 193171246013686442))) (.seq (.seq (.w4 171631628404197358 368241543439782790 206362238295410526 71715364759871894) (.w4 62422447108464870 171351527824238818 83820317772026486 203297030746707695)) (.seq (.w4 106333879337945342 337703050038158466 135322425927076738 83820412155660566) (.seq (.w4 171352966740250290 316701240937490570 290132142665172558 83812621368369106) (.w4 171353258758835890 197355348355131530 104638797386419206 176277924219263642)))))) (.seq (.seq (.seq (.seq (.w4 223846306237589730 19636081585490198 313637532396490294 119137576199065306) (.w4 365148642824359686 267228658270278262 284510833642643425 267199091779371510)) (.seq (.w4 206393998479525658 104922355430399782 774165938503682 328836386594693278) (.w4 62419101352002094 109992650114926870 122236403598436578 229617294910230194))) (.seq (.seq (.w4 171353258745203706 135322425955657866 65659233281415271 92818325685999330) (.w4 172197563594507850 368250781867778862 170510529437599582 135602307638691618)) (.seq (.w4 108729186905819726 203295901372323942 280563539745639426 66368963599599894) (.w4 122236403598428494 229617294910230194 175855621421992954 206572523377464070)))) (.seq (.seq (.seq (.w4 210897842958567685 365148642826855062 92505919530412258 315613427940920122) (.w4 318984298566324966 60870963115267730 314762534770247246 66360283604913938)) (.seq (.w4 171634600630881682 62421158528225030 171351528054525618 368250781738144374) (.w4 366693594107909871 175855574409350282 319021776573371142 93808977121188441))) (.seq (.seq (.w4 328137487963066202 318981854513660462 222578801116908530 56930128739109554) (.w4 311524619053763042 135327657171424210 132365512740768022 40614003332027270)) (.seq (.w4 263295799788247258 72413245312142989 326583564393317226 316733937401930846) (.seq (.w4 94514185098961982 104500877297519350 62419573710724902 263252772688825274) (.w4 313637532294514670 74107876238754106 119138190290128646 206537493447911650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 235289039605536986 138279665558168653 280571420918752318 327041962093521034) (.w4 76493039048925809 87615565518541542 83670616581277974 264102798464550671)) (.seq (.w4 30752668070249142 105628559854603258 14109679492727098 12737161505080706) (.w4 106046326711720054 75652685791825518 335730023770562494 63545035510189278))) (.seq (.seq (.w4 309977666189730894 72979180414242570 81419323606240138 61152403708774594) (.w4 135609415568524874 315747387742291542 11055072162947754 71426828991007882)) (.seq (.w4 171634738025138234 109150484430787470 81842141784903430 368243677756591834) (.w4 223844214429649850 313639795909528578 175856566363426106 42721774698211466)))) (.seq (.seq (.seq (.w4 291115496911346134 57073185664999994 71708763319109198 59322670357220370) (.w4 318991823194497078 229621774374217910 133773480413694970 166286571725457134)) (.seq (.w4 105634723132674950 328140098400259074 235245961225767846 109987586492926978) (.w4 119138413846793210 175861063157881050 206543407613678198 326450669624794427))) (.seq (.seq (.w4 321380215890972430 203298602710010898 1484574783507262 56790512421768758) (.w4 368241543177904938 313637532509735190 112948137433830298 263253614560486782)) (.seq (.w4 175855574177353478 326480863456203526 74529427419899233 310228677972928650) (.seq (.w4 171772439054059682 81841514697787158 234406512873277778 135603321049784178) (.w4 119138323367662346 365148780254401286 75940608846050 138284639076553574)))))) (.seq (.seq (.seq (.seq (.w4 234401639384946666 169239494837341406 264379179671294662 220467743066362606) (.w4 100278335989811322 56649538509801734 92819197598041682 1478343079699066)) (.seq (.w4 101260960286838326 112943966938270382 316740023418422862 314761954750568082) (.w4 62423379195268882 133780554139633942 107880673025005786 119138413605497058))) (.seq (.seq (.w4 365148780254401286 109142302634713811 108729878208776830 175854784135365202) (.w4 135324169897579270 60033534713570567 107177857354632846 297589786377129182)) (.seq (.w4 176702172376278262 107738677208355734 56788454897157866 89018198760163806) (.seq (.w4 311525138504156890 108729878208775810 135189595447689810 267615780985185542) (.w4 171357463518186898 66509606704321142 112947282881744642 313637128603508150))))) (.seq (.seq (.seq (.w4 166292485944054662 14567908653042143 5841415598971074 294778669054004122) (.w4 61574483015306862 280565566942414546 175856566311783414 105773219721843462)) (.seq (.w4 12037180670288130 32586026566091670 88879024584196098 280571420843246386) (.w4 267615780838378486 171353258745204114 88920479757969546 175853280633233637))) (.seq (.seq (.w4 308531938504812682 273953529178952318 175999794773304450 109150484579816202) (.w4 178528821860437766 12466411171680886 61402028503008070 359094972264154794)) (.seq (.w4 280565566942413714 175856566363426106 32203271896246410 188524537979670281) (.seq (.w4 33717664555273242 32159510374187666 167691975230169714 82404258379928226) (.w4 315190854471193414 128001645785714446 982485368998 0))))))))
def a17 : List (Nat × Nat) := [(1372,4888615369955223089448370880880698),(2251,621518745582435881235883745437),(1878,735084357876799311375714086808697800204352),(2228,774662021156544540),(2369,4766792146618630512873454323474449),(2094,4549787612505638795800285976498584855435935768),(631,51988496067736986286538780),(41,5152286702358481177551117556637850),(1233,296754804933140773944606898576411488124945),(228,6224169410237926161079616092093993495835656354393217844095326290590767395134954624984682727315035662807033259679357761906248852571389969)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107880664372020113 62279626520731430 119142450878284370 178527692367012562) (.w4 166286709176740066 89018198774715142 76212057974048474 365152920531175002)) (.seq (.w4 284644918459794323 294221952497420462 65234027092184538 58620048049903682) (.w4 104500877360303670 20901417645448998 108723066520669322 132374845746382838))) (.seq (.seq (.w4 70159641623070746 135601422664402518 88876705422316578 92116321944407442) (.w4 166290849484834386 313644636256277254 131106756606990403 61574525964977834)) (.seq (.w4 32299620897066206 218495850794919810 135183891756942106 107880668730426258) (.w4 107738677208361186 122238675622101586 166286571778280762 92115398502851282)))) (.seq (.seq (.seq (.w4 56648722489083474 32204844044061146 135601422889592693 280563475247994878) (.w4 267615780944940062 81278611920331474 135187864558306898 66220525441320802)) (.seq (.w4 108725076429966650 365148642815448018 216138579240233186 188664777330852493) (.w4 71075297691130 131107929034392478 40042274384972762 315184120157377186))) (.seq (.seq (.w4 29495346581672774 66221113695213566 56930794413295458 178535010955626978) (.w4 368241539066039290 119138014321118346 175854204095111890 32204843913515638)) (.seq (.w4 94508086079464117 284510468545254170 171638985705333050 267867308141777806) (.seq (.w4 88605096172784650 104508728496950290 336330726519285986 65655788677174945) (.w4 310540100639983206 42863599765366102 260716203622596698 330948423835652970)))))) (.seq (.seq (.seq (.seq (.w4 85225231601828634 107879191151708142 135322426062080922 132364245943781098) (.w4 112942214539708894 175855127503642038 313638567643779846 166710970542363495)) (.seq (.w4 273953529178952318 368247204172857346 20903646733475622 355292689160277046) (.w4 365146705785201362 138277775872269931 262407007872817074 247208230827132498))) (.seq (.seq (.w4 108724870171140730 355295927637974634 368242930536874822 88879763332603686) (.w4 112942214539709442 175855127503642038 313638567643779846 93803277889213287)) (.seq (.w4 315747039846271614 171638985705333050 368241818317689742 285911293603259063) (.w4 25125608189927686 29204006060884670 27946491362222350 71426876234206990)))) (.seq (.seq (.seq (.w4 109150484337331766 368241538905083654 88879763415564882 267615780830512018) (.w4 174727612683199186 175856566317681978 329511745641321222 247205400688006570)) (.seq (.w4 355300149664350618 66220525484966726 368242930385752934 267615780838383398) (.w4 171353258745204114 88885295385880714 91942097573710850 88603416840309534))) (.seq (.seq (.w4 297169953378470646 32163848416986978 119145521757490866 365148780259118482) (.w4 66225983089250934 238764419635809502 135604377530476658 270011032605232898)) (.seq (.w4 71567634973394950 92115626091153026 56930042883278874 94367202591712510) (.seq (.w4 107880733280504850 20903646893123810 119138014321118346 166286709136232210) (.w4 313634311331189510 124764554595960767 194296827930939146 316169870998831106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56648585049612994 65374575594767950 280565549757564742 94648742065154186) (.w4 315329318821661066 25971964878365422 33286029064611346 76504107122790)) (.seq (.w4 247917755468677142 228632188361187486 85922231809281246 12465620857326210) (.w4 109150484579814394 267615780838379270 108166331160661306 88879866457295390))) (.seq (.seq (.w4 365148780259118482 100144976441479798 270007880116800054 339251841273367038) (.w4 135330332900526622 88879866506186042 365148642815447942 24845756720777151)) (.seq (.w4 176419808374623206 183210100310479770 178807977584689797 12460857649209850) (.w4 129980543145938690 27938704353336826 81278710671543002 313494492678524686)))) (.seq (.seq (.seq (.w4 311524618843261402 107880522696692690 62279626520731430 267615780838385890) (.w4 85507630162316602 135745037762760370 171352966740249054 171216789299505290)) (.seq (.w4 298159346516167290 368250781651110402 201044462069653787 293800624465320226) (.w4 166292580613819386 364334553110479442 80437700223116069 81278994139645954))) (.seq (.seq (.w4 92677373449144346 364302306759215694 128002534579571330 112945964277508322) (.w4 108160799297446642 171351622378129950 364339247823786886 323068795322957901)) (.seq (.w4 33145291455136246 774058336780786 208230079996826838 135322426062088418) (.seq (.w4 112942214535774802 166292485944054662 335450198014460259 342490796152391514) (.w4 176001323940779918 314770630546625290 63158728970414218 310258166121698721)))))) (.seq (.seq (.seq (.seq (.w4 63123076442169430 184442717143111706 69174638113785550 65656342655470402) (.w4 57071531955260082 92958848425724370 310540100673145430 364302237762128914)) (.seq (.w4 107739935532323742 108166365787528630 32020559869841166 135743435798284670) (.w4 368243368518814174 171352966702501178 91945864570147718 270007575404546846))) (.seq (.seq (.w4 298156494673611262 132373213522364958 122233221034870718 171351527888464098) (.w4 88922051724907126 333481385245084809 109153160101963894 313638859472441094)) (.seq (.w4 88458740708873170 364486054050990574 317718378444297217 276760273103421918) (.seq (.w4 135602140118065330 364443851584113534 59464399971488966 311525748419659346) (.w4 104500877360174034 119138413765142754 365148780254401286 88876597947206586))))) (.seq (.seq (.seq (.w4 349492079293571794 365146705731462218 135322425955657954 187113791533556434) (.w4 112944100210680907 33151257235230262 108728675499442674 26813204064839906)) (.seq (.w4 103518132945101522 166286571918921474 17561131623453574 232295370220703577) (.w4 67627809973928530 92119526052924350 17531294232020562 176419821263850366))) (.seq (.seq (.w4 135327657413905402 88876597947206586 90004924588040914 171351528066846466) (.w4 187121634224837238 112944100292994123 297599574835269174 187113791755194126)) (.seq (.w4 135327657413905402 175856566363426106 88876597947213962 337562311632069330) (.seq (.w4 345872541792535122 280571420918743358 88456223995268410 96340972036098542) (.w4 135750814511728210 314414278 0 0))))))))
def a18 : List (Nat × Nat) := [(2021,189339092403913354473999874117338758322829860696178718),(2221,42041723969687612616453832931240263738),(1624,77078356138432273900445886),(1301,1247920637623449519699689676853),(631,774662019881353244),(1329,6346251961393675083804),(2398,22016489046618008267721197991598732336007748100124)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 166285472417256401 337605193648771846 10914244476870013 74241277922971098) (.w4 106611957011779126 135181495128102014 96340972036105594 94367202562083386)) (.seq (.w4 176279152621194258 368242827395404698 119138413605494566 88876597947206586) (.w4 175857201985430226 337605193644577398 368250781643514593 26248239632524003))) (.seq (.seq (.w4 224413563861797926 177965863399004514 138283483809513730 315328177619932402) (.w4 368243776775719762 135321983517527070 171352966740250386 366421194326217950)) (.seq (.w4 56790894427179694 247914637223200074 33707738754654914 775097724371602) (.w4 33143680655360014 232288218845873062 94655549538632274 107875626596372022)))) (.seq (.seq (.seq (.w4 109150484579814298 28640897182535430 187114633556462046 365148642815447942) (.w4 310502903263333378 92685285039868374 102814368178832974 337559684137421330)) (.seq (.w4 135330333009841938 175856566363426106 226660350469318794 135606903080690430) (.w4 272548275980534542 62420299558882870 29625583034240314 109989059682837202))) (.seq (.seq (.w4 132374845746382838 171352966740251846 89018198779431174 344000242288763542) (.w4 249879412838564234 138283363647165266 325318842862740190 314199889483998394)) (.seq (.w4 96337647685536722 89019182299547222 176138415132838930 280571421012200442) (.seq (.w4 171351527888456734 187121634224837238 11191943919111222 86380345787753170) (.w4 19502271831025241 340242466714750518 176138204553481354 109150484579814394)))))) (.seq (.seq (.seq (.seq (.w4 166286571725459206 187113714481435526 108159472365011262 170655433065990550) (.w4 368100861757295838 92961111873750614 312657807305673294 135603888011807234)) (.seq (.w4 20909612658533654 306599253445256646 280563475229901118 105626772934167582) (.w4 119139994175080174 365148780254401286 88876628089448674 100137528937784018))) (.seq (.seq (.w4 365154213402052382 124739399887169762 338128505306284730 171353284694189062) (.w4 365148780259251090 107182835218453110 124766062219142151 60028505457099450)) (.seq (.w4 69315349827495278 175997621576599266 314201830954046222 171353258789113054) (.w4 191336580804487306 64253353037204954 115899183581955738 355865474821849390)))) (.seq (.seq (.seq (.w4 19502941958767386 57915549072559670 135327657171424146 187114530243283898) (.w4 29628598158691642 306600743990266334 365148780254401286 108163170286348107)) (.seq (.w4 203019460092169226 135603376881077118 32871757996557902 128000760691622062) (.w4 10918286063769362 135189157365744210 107880664298496522 109150484579814298))) (.seq (.seq (.w4 166286571725459206 88885295571080070 71715316568528070 269558275684509834) (.w4 283240781740312706 81278959745442366 56930042863093538 90145193908708954)) (.seq (.w4 353893917373828098 82404554779459902 171634600593263442 105632047128449934) (.seq (.w4 57917516168103662 112951423038859490 365148642824359226 108589096661914230) (.w4 90286429627552658 112951423038849578 175860848412659002 187121634220642934))))))) (.seq (.seq (.seq (.seq (.seq (.w4 11227944599488990 324478296137998605 108868420859530462 94366283599121314) (.w4 176279096662762314 132372169915962122 27937287282165358 314200349044181510)) (.seq (.w4 67915409548842182 135322232818961546 135187714277969210 365148780254401286) (.w4 88603724754551102 91973681745831274 135180429971496454 119145521779900734))) (.seq (.seq (.w4 132372964510868210 171352966740251846 81286431869216906 92826567728238134) (.w4 353893917373828098 175855531227687138 334086756435694198 183173648856982005)) (.seq (.w4 316596348360792526 97745160145799274 72974868150291138 89299673728484954) (.w4 316029348047030746 171634600633246358 105626815855135738 71433881145640686)))) (.seq (.seq (.seq (.w4 295341525665909378 20909711251931930 313633826002767622 135744020051853630) (.w4 175857201982284298 316635307879633526 256360874854647245 33286028885038454)) (.seq (.w4 247916281955689566 109145111333249178 334044566838386890 187119847481082450) (.w4 368245005002936070 280560524778340662 293686666252200074 124773118692629805))) (.seq (.seq (.w4 238205567126536898 81278839518075394 92819498212069130 108721095170662446) (.w4 119136188812430330 128003634147959538 334044566838386890 10918393303728722)) (.seq (.w4 88884285924123346 175860848412659462 234303877191766646 175572269763988953) (.seq (.w4 102818293950646946 167698379235331086 94653110165507074 27945404546615278) (.w4 20899850191834894 132372964510859582 119143855310181574 176560545867567878)))))) (.seq (.seq (.seq (.seq (.w4 365151975898156026 119173597977580150 171351055378489413 98026599762995338) (.w4 178535011110423010 88915983112409862 93241521738811997 93804420150925930)) (.seq (.w4 365146731482646514 295904569046968546 230890808372169702 255931141932259738) (.w4 27236060540507174 119142446800244278 175860053817757402 28821075584684806))) (.seq (.seq (.w4 274368612025306897 199783893531823130 135180172278695902 56930042816957662) (.w4 92537726891657078 98314612740786766 345866283975117278 280563475292947206)) (.seq (.w4 313637575415368734 166285472201116810 119145427349213958 177965880699557423) (.seq (.w4 260860093615509338 188098593217905574 56928908920169730 353887131155500818) (.w4 311525142847621738 368242930538320850 27803816637177638 105486194525671130))))) (.seq (.seq (.seq (.w4 199780904248086278 171352966740250382 298297011795634314 280563475230034666) (.w4 133771831186886406 166292485944054662 138248502294678842 20483405745954798)) (.seq (.w4 129980539017825754 72555906951613382 128002925434439742 89166873412839110) (.w4 72974868141639802 56930042846447190 92819197598042706 176419821377757818))) (.seq (.seq (.w4 58339019931716602 313637575192157618 119138413602081930 199780904195531518) (.w4 29487804835761934 365148780259118482 169101818801918582 330668490627681230)) (.seq (.w4 135180391544719542 61300829436712514 57069646456751946 92961017384470994) (.seq (.w4 310546860951931478 101975110093576202 298297249144709870 132373226404908034) (.w4 27493142 0 0 0))))))))
def a19 : List (Nat × Nat) := [(2232,1085463729007730833),(2514,9408979020804519321772),(846,94563234848796),(2228,76473450290558120058126481),(631,76473450403149760882155598),(698,76473450479735144004812945),(1419,76470904486701877051105296),(209,31459352780712713270091298202811658638950195578090311520013914375341251078282038462357520)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133779145453142853 175995959421772498 135322426143740682 112945972717095862) (.w4 166292485944054662 364871505727234771 107880651545580498 135324169900468362)) (.seq (.w4 343338222471974202 128004067917889942 96343338695857754 313502232243275346) (.w4 364865239567372050 107880673025000198 115897637442365666 135322258567792526))) (.seq (.seq (.w4 175856566314798006 280817609757496070 260161362565596162 83672343417527922) (.w4 81986882044104466 225542959915410174 88455339015870706 366691841686446102)) (.seq (.w4 176280711612665562 280571420915600378 112945470220995614 166292485944054662) (.w4 105907273095620739 107180404278757374 261989872092384730 176699230235199382)))) (.seq (.seq (.seq (.w4 107880673020679058 105626704190316326 119135132397931510 132365787599276094) (.w4 29627403879262434 128004875358375698 365148642815447942 124771804399443223)) (.seq (.w4 131099558387062398 68190635373305642 104646317799707950 96336909124311442) (.w4 71426197393574150 132365345165222654 299850979340651078 88878724031783546))) (.seq (.seq (.w4 349103246192609342 313636716512615858 107880664435461258 119138413765142754) (.w4 175856720977530638 327992858326444170 96341019342474806 178535010971747922)) (.seq (.w4 119138413846793210 133777814119321358 166292485944054662 1900061595183235) (.seq (.w4 192599783242792978 292526677054264838 104923089760356346 128002534624002074) (.w4 365148780259118482 273631055732347510 20624143173887522 219912562876026330)))))) (.seq (.seq (.seq (.seq (.w4 72555425952631750 109003377365427586 180925070096142098 56652201419410078) (.w4 70441129466070610 88315013822219894 310539967529421382 84373913333211186)) (.seq (.w4 176279075140864058 104500877360698254 917995670670366 103662731716788558) (.w4 27236833734102746 364863856364817722 175856720936511714 279683398903736458))) (.seq (.seq (.w4 115900055469495038 179379719370378246 92820593436722770 313080019947030094) (.w4 84663222204826558 187677583217855506 14285454521472354 107879015061981766)) (.seq (.w4 133771010725325026 223843334018503558 27242275671446134 62885607726189882) (.w4 96203550189095497 128009273385752850 62849899585408786 176560558928104450)))) (.seq (.seq (.seq (.w4 11754799698611194 103662731619277018 171352966702763738 364901252884403078) (.w4 68893463772076745 71426974809524494 368241899659927602 315184768515643774)) (.seq (.w4 81249566083328138 311528810731342562 132365521284174802 365148642815447942) (.w4 104788952546257122 3590577913140098 81416660688635478 209068242907367678))) (.seq (.seq (.w4 176138204548893714 104923016989845642 250409881012600858 330668606682365954) (.w4 328838301946285050 83811878291573710 19644117483849462 11755619964489270)) (.seq (.w4 119137503068494042 108160889513779922 133782117498292686 175856720977530638) (.seq (.w4 166567036508153994 30617106268756914 28081095532154510 47219701644600502) (.w4 280563539859546138 315184768416025630 315747800073699886 92818110960306458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62701246236795514 128004475916331234 105485949431390258 133782117507731206) (.w4 166285480984910042 365147049391493894 60589883493616591 135748065816419734)) (.seq (.w4 56930794458647502 310546903901606650 60870963103205846 83811088018507342) (.w4 315192843117596050 132372457697511706 133777813838178434 105486886015404966))) (.seq (.seq (.w4 171353258760277306 200306489103689866 230746781120921790 781630401085682) (.w4 169101256957165574 3166703274499286 1486503519256662 128001344863800250)) (.seq (.w4 11762715103666226 107882292271976154 105486877394675938 175856720977530638) (.w4 313633520814860426 345872480809880890 267480158737080430 176283902728672006)))) (.seq (.seq (.seq (.w4 211202871208074 27806892007429434 364862576518696250 19672193710367442) (.w4 331090063413290205 171356054758434058 365148793295672198 191191884376113210)) (.seq (.w4 119135132491784402 313644627522032246 191227661576768542 108160902626612177) (.w4 132369442837831354 295629292933153326 364870101172421202 171352030565698470))) (.seq (.seq (.w4 368242930537927570 109146997063491366 135710262532312838 128009617254058862) (.w4 135322387436472178 223847113541094326 365148642824359642 165445418715681398)) (.seq (.w4 112952973516678654 107880651550167814 135601435727571170 365148488250232122) (.seq (.w4 108863383181240455 135749379962636922 306179854254023362 108161877259780098) (.w4 341087333936206498 176560558928232474 109150484579814394 28361956223815430)))))) (.seq (.seq (.seq (.seq (.w4 39059882305064666 119145427340302554 328978020792766222 311103359879285762) (.w4 286615801579118922 122232289190938482 119137503072424714 223846267535429390)) (.seq (.w4 112950332123982006 175862630820941530 368250781733950070 51300199962944159) (.w4 350938867953636002 166292485884941202 109848828865350686 350967747285552910))) (.seq (.seq (.w4 233557171440520969 57072133258552238 323769523366463050 104500877297523178) (.w4 68050112786671842 166284561665695814 323812919785755526 96337686431604449)) (.seq (.w4 323776068893214290 225534138004218482 88455339015866490 102959078504472598) (.w4 278458636537892626 368244876099528886 39058735487323910 132367746110134490)))) (.seq (.seq (.seq (.w4 171352966740256902 285918431031306378 262975463908771910 211121277961142) (.w4 3736611005595870 291265700654288094 62700863977098862 171634759494601038)) (.seq (.w4 105489102023758746 11751608231330598 178535118329811614 365006715592314586) (.w4 33712386024346502 71004195384136354 328692406492923470 69175192146479366))) (.seq (.seq (.w4 57212114823874122 341080604001634794 223851537589414070 107879423136305782) (.w4 279438424617887882 71012875574650714 313073860761553582 328695704736306130)) (.seq (.w4 365013866684556766 171354899520229082 107880673024611218 166292486045772002) (.seq (.w4 135604205818416902 104638324954274011 56797216859038402 167269393355835454) (.w4 332502871248014902 280563475292951454 267474948967304222 309696730))))))))
def a20 : List (Nat × Nat) := [(2060,344405802232330841591922444695365627625504),(963,94566322126893),(2493,51988496153315824567050256),(1590,94563235004461),(2362,10345914326700365880815620357499842654267688867608263940874256)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 175854938465576169 368244713125647110 332531638923494486 51309644366812113) (.w4 306185510711790594 104502964652810754 105486877235027750 223851138040922918)) (.seq (.w4 62701843281022266 171351622561369778 368244713125647238 81137702841129727) (.w4 138275121583130883 281976231892292822 128001340770289822 81136895123990378))) (.seq (.seq (.w4 107878602753378938 105486877235027750 267474884443180082 39058099784194266) (.w4 368241551815937338 132367750373778162 171352966740255978 298018105512536202)) (.seq (.w4 83389725772027942 92818110960306678 355019817280670238 132371027480611198) (.w4 368244871800497386 135601435568573366 122237339882425658 166292485948248838)))) (.seq (.seq (.seq (.w4 131097707116012779 107596423431920034 88461373663158294 299843046550866558) (.w4 280563475197925710 107738685563408134 171352966784949682 58339324953170822)) (.seq (.w4 81106934500632802 135750913289685790 257627778756447218 109848828840577014) (.w4 135181645489046310 345866417108353578 107878920722652594 171352966740254502))) (.seq (.seq (.w4 342457356894939274 333901432858675582 311391169932233298 128011300664581274) (.w4 332496441618143566 107880518355846778 267475735081593058 175854938522196186)) (.seq (.w4 332532575455482630 341369822528349421 368242930684330798 267475734846709542) (.seq (.w4 175856720977533146 81110142889568394 184720176270607950 314761997898549254) (.w4 94656125082339310 128004888209590334 176277018041329398 135322426143738874)))))) (.seq (.seq (.seq (.seq (.w4 135601435568573366 112948665650974010 166292485944054662 285912014108992746) (.w4 88738987189143114 167698224547177350 319829848716545026 280571420918752870)) (.seq (.w4 166288173886410502 119145427349213958 280704456654425018 315894211325660814) (.w4 175856871306105758 58481501255570330 362443858084047074 135461913550332570))) (.seq (.seq (.w4 131105536737742046 135183737306024298 365148780254401286 315923747946170350) (.w4 103797434750144265 94514374128371602 355861776726565650 107878641368899574)) (.seq (.w4 109150484579814298 171352017637805106 74250168563864182 96056422001967947) (.seq (.w4 135749500256979322 368241903943484234 175856566363426562 6554061163833482) (.w4 29352723734533542 132367733233484330 332495539712762754 280571420918746250))))) (.seq (.seq (.seq (.w4 135601435564510982 171352966784949682 112980654807126918 196542791180689237) (.w4 128010527573608066 292111212273667474 135322426062081018 171356054784246566)) (.seq (.w4 20899545278124934 223846422215725662 165477176548600034 355719669358207893) (.w4 135322425901257618 267475734846704566 104930941025325830 223846422215721554))) (.seq (.seq (.w4 165441992176511202 71435096819802323 132372629652049462 223851137919685214) (.w4 109145558035661606 176278933549027078 368250781674836870 57917102745686646)) (.seq (.w4 365148642860012830 215228609944299746 216389366853339322 65515433348500286) (.seq (.w4 56797199513881434 311390890934601714 82835155353539466 368241427193596254) (.w4 111114671669675847 106609280961945798 347418253317311506 65516601727327198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110552752481438046 190210153736768666 138279656972817158 56648791180776286) (.w4 229624450294947918 117700734744857594 171351295946988026 69916422187329674)) (.seq (.w4 175858632341921809 116994642124286090 176702520253027258 166292485948642054) (.w4 66364445510768647 112663741820898374 87754898652993542 280569062933989010))) (.seq (.seq (.w4 122624257619732706 30194206468413746 198093922834779522 46943500869111142) (.w4 122513781126398958 176703057067188242 166286709217628934 97747509403521882)) (.seq (.w4 59185729622442390 365151975826196042 226948242137393378 118295874142801222) (.w4 117307997487177078 35396910923327122 117026865916479098 211320592387738930)))) (.seq (.seq (.seq (.w4 176278933452297326 138279901780972422 107882292154536798 56648645161845142) (.w4 365154651581128782 233978142686483967 247392558278579078 247349762946829565)) (.seq (.w4 247386395000509190 74810790699142449 171355440649016830 56648645251634054) (.w4 365154651581128782 279892601552541183 113648105364985889 19784219277860626))) (.seq (.seq (.w4 174166097184627582 138279669853000538 56649134804767582 112671597471670350) (.w4 247673938585522806 219620869926361917 248613900633705434 108165231881559030)) (.seq (.w4 282815373827973778 30195726871627846 171351360529171782 174308694504969094) (.seq (.w4 174448336777056894 280569062933990058 109142358498814178 233697513642034011) (.w4 201894251675060738 103654081737204482 110551824753171326 198091453084667034)))))) (.seq (.seq (.seq (.seq (.w4 96056013869486854 59186833394830106 368248200570013258 220225704650156170) (.w4 176700003456978329 166292485948642054 103097367908096895 67063446993308886)) (.seq (.w4 174167716683649798 105775460443426650 288866858207054707 186125472235195250) (.w4 36524700385476614 324619488951337994 247629876527827902 166286709213046414))) (.seq (.seq (.w4 96055141998727002 368248200570013258 122343619846940810 176703473911927738) (.w4 59185188521448198 368248200570013258 247673938526411134 186128629133679673)) (.seq (.w4 113229517853631122 112663810540381838 138279656972557182 290976485988438878) (.seq (.w4 107882292406460198 247669514634995850 106618652656213681 128286307411367046) (.w4 174448336722268934 365152293435541138 280569024549946118 276446758794111202))))) (.seq (.seq (.seq (.w4 365146705935666178 347270583755411290 327888238342643494 95071495754683585) (.w4 324614334806694970 230320127601091418 127729275908068462 176138333397913318)) (.seq (.w4 59185437594161782 280569062933990058 187005769068390626 324616795871452217) (.w4 184018013482060674 103095916154003410 174448336776663814 290976485988435602))) (.seq (.seq (.w4 27243847632363302 108164517681799210 204708455981321238 113233314604714966) (.w4 103093648445475994 27240261261534862 138279656972556402 290976485988438878)) (.seq (.w4 220230128539606822 275636159980047505 112663810537883998 166286571816028146) (.seq (.w4 290976485954098006 326309369467443582 174311292805775582 72977711452979978) (.w4 108166266794083922 280571421023346542 102955718918776970 323456158))))))))
def a21 : List (Nat × Nat) := [(1993,11543363629),(1351,990404928279312976961046020112),(465,42041379166249376711115201085204307998),(496,120899002203044995083239440),(1537,120899039096587570609635356),(1757,120898928366583532451250204),(1407,28914197841805678528305635520413925392),(1988,4259615215139321614861094711688999068047466543),(1564,51988385324222149246042128),(1759,52896850576364197244026896),(2467,675160263731386329251821104672357598461968)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113226747602478733 275640416304177986 17107162099943362 326307715845259274) (.w4 311381931407510546 27381355063083022 166286571819573102 174448336784134998)) (.seq (.w4 290976485988435602 220230128539606822 134343555597674489 130816962202772886) (.w4 101407972761871318 17099761614389626 70375239648454 134055174225592338))) (.seq (.seq (.w4 43700332352046294 257207181200138902 347417836662623234 106610895952217070) (.w4 214700834607140574 171634596296985906 174308454025859982 174448336777056874)) (.seq (.w4 280569062933989010 365146705844185314 119523561573387218 42292747077229054) (.w4 42996511915574454 26951239866715418 347418253192659534 166568205669310162)))) (.seq (.seq (.seq (.w4 56649822080274266 166284995704463438 280561263560692486 324339757606142543) (.w4 311525748419790422 119416392477909650 166284634744099590 59188594304027602)) (.seq (.w4 368248200570013258 224550262946637962 15975386433129798 14569652519771222) (.w4 186126254145342466 103656817628357190 20762110448048746 277888247485762742))) (.seq (.seq (.w4 171634596209690670 174308694504969102 166708638205153890 96055141998727002) (.w4 280569062933990106 365146705844185314 277889809737288638 171353696789537330)) (.seq (.w4 290976485954097782 107882292406460198 113612587169032330 347413743783191846) (.seq (.w4 280569062933989822 113086010219899106 166284797893482878 113621490771235590) (.w4 113091134011286826 365148642815446162 102248364511765803 334747472863758982)))))) (.seq (.seq (.seq (.seq (.w4 301392649228061502 365428189486981910 368245005003068298 220187024005339518) (.w4 171352966681397554 273526767481366666 42433643411344442 111817246647719582)) (.seq (.w4 90143183778158722 308574706406591506 171494000676117470 174448336776926038) (.w4 290976485992106610 35398852123896034 166284793759337618 100670253113348870))) (.seq (.seq (.w4 94789818779765570 334745853469860610 311532074924837346 110275585380524690) (.w4 171499781542053758 113508222578267014 73679526197922886 171351184378892918)) (.seq (.w4 365466792624334986 26954688825330793 108870860627838494 186126254145342466) (.w4 203439202766889618 40473179886392342 73679513380654234 174308694504968966)))) (.seq (.seq (.seq (.w4 174448336777056894 290976485990009514 107882292406460198 133878785492199562) (.w4 308007620622227414 174308694504968966 56648645259235162 365154651581128782)) (.seq (.w4 119284975079434387 171359044214006786 56648645251633934 106471202247090254) (.w4 259308837377737782 27378765225857882 89158940772338706 368248277709169302))) (.seq (.seq (.w4 113621490771238694 275644324636070934 108730861742001294 502083859711498) (.w4 283094293439384578 174167716503160878 96058659543257946 368248200570013258)) (.seq (.w4 220194943925033342 106054624681166895 331507705904565206 47358179864543770) (.seq (.w4 277612355889333274 368248200570013258 365148642815446574 105767476108100099) (.w4 311385011146792806 30057673655389186 127720505487196566 138279656972558898))))))) (.seq (.seq (.seq (.seq (.seq (.w4 290976485954098014 320435220248600358 171351811440184593 106085956694648970) (.w4 331510798200019189 106045751190822566 277614112531087378 166286576073380614)) (.seq (.w4 138279665565242198 56648791180776286 365154651581128782 48487369922092911) (.w4 82831221300332298 107880514066648514 165864449498617630 63970512198242942))) (.seq (.seq (.w4 365154651590821450 37507874234369222 70791839416338 43558259100812498) (.w4 30057672605402094 43564863986303382 67771961952634946 171358112056936046)) (.seq (.w4 59185437594161782 365154651590821450 352365820707966 106615043721626842) (.w4 128285865223198966 352365602341242 311385011087934682 166286571878157314)))) (.seq (.seq (.seq (.w4 56648645259235162 365154651581128782 295762256397639535 19354683881491718) (.w4 16824527390705618 290411809470089682 30055857043742742 119700826684853122)) (.seq (.w4 283095740811252846 165582729717682950 174448336776925802 96055498373663166) (.w4 368248200570013258 224801593974401162 283100117284620366 166286571912894706))) (.seq (.seq (.w4 280569062933989010 365146705844185314 193559009496078450 36806244082057754) (.w4 108158909690748250 290415133963389394 175858520604614678 290976485988436414)) (.seq (.w4 112663522775738594 289050760161989238 311382820515815121 282822099746750482) (.seq (.w4 334888309111851990 110549350803506006 320392296107805850 174448336776663814) (.w4 107882292406460198 320426325233445002 275641232223833661 128145380934225170)))))) (.seq (.seq (.seq (.seq (.w4 171350140786386066 138279901788312182 290976485954098014 107882292406460198) (.w4 277571761102989450 311381695234376714 257345612172296402 280565506777098378)) (.seq (.w4 290658930001127650 218216926827711362 27235931674321458 220186049045535822) (.w4 280565257883161350 220230128297122174 171356707710897457 166292580613821318))) (.seq (.seq (.w4 97188691297601583 83530338676968862 207523441878042190 46945455262343574) (.w4 205831074490287086 121952716708449698 175997458528929390 166286730692596622)) (.seq (.w4 97744137887879002 74385155091404662 56648645268146254 368250781835665486) (.seq (.w4 89019762357212891 81279217440463838 81982144695182094 117026874547577598) (.w4 211322413428971226 59186996703073170 365151975826196042 233979717793589474))))) (.seq (.seq (.seq (.w4 251006528367299994 74808424217772442 289710252329994286 171354495815193710) (.w4 59185437594161782 368248200570013258 250976730900670602 315746554533710850)) (.seq (.w4 81840874613713034 247392558005029198 57075569459923853 276200157825272790) (.w4 70388360747406 36381768270021926 174308613004270558 104218788201697114))) (.seq (.seq (.w4 229621774540015178 83811199732747258 81525371969799810 5843335413303762) (.w4 104219411099493014 247349599718147638 193164382569038830 107882292168826662)) (.seq (.w4 83811199735629546 112663741920251002 247392463608812150 108726772987011853) (.seq (.w4 171494000651346498 174448336776926038 365152293435541274 83811672182032106) (.w4 89019452905133883 108166262706345922 209252698934286138 109602710007385193))))))))
def a22 : List (Nat × Nat) := [(128,3894653499021922979360323406217230),(753,68459684108523816954052525954246754332),(309,1196427037688480487397399730389913651236895722263118526648862850269212),(1564,774654324239605776),(1537,51989160087465547459166224),(740,1544935112145460048782120208113616676620343037552600023085),(1757,433331003353052717947738636304),(1486,626455997449055815081627607098),(778,505137873525175425420329549840)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19352265891842489 45393846674328534 290976485980701082 365148642815446146) (.w4 174310859013685726 368248200461487962 315043348219200291 281688799615452754)) (.seq (.w4 108157977491088022 113505645733290566 83816722785703738 112380785036560662) (.w4 112663810537884742 176138204548896774 138279669860209270 290976485954098014))) (.seq (.seq (.w4 107882292406460198 311353113405106314 322932082064034834 134337460983760418) (.w4 105766277765598166 190213267661727222 308012873163277970 368241543153655590)) (.seq (.w4 220187831469410598 247392463608812150 56932306287536313 92819657101221358) (.w4 367967640167194482 308570261094730242 174167875421281246 60170600012649086)))) (.seq (.seq (.seq (.w4 62425955983230746 132084647818373346 171352966695419954 8631401688803466) (.w4 205550630068617330 106751702340406918 303080640051088370 43701470548918282)) (.seq (.w4 89305785467209306 311525748403538402 1770447897174674 315184120105471534) (.w4 105632364908316442 216392450650473598 220187831416850030 166292485944053042))) (.seq (.seq (.w4 500463778375906 257205420084364350 45671022266221862 133914973849453550) (.w4 190213267661720510 59185437594161790 229624450304640586 280569582773799930)) (.seq (.w4 166288891021823282 229161621476676358 108725716438027222 96056207147995910) (.seq (.w4 16829273422104138 138279901854367746 196867799880242014 107462618025499701) (.w4 176697714132980478 56648791180776338 308709585579352142 174448336777057114)))))) (.seq (.seq (.seq (.seq (.w4 89158940646380302 280567843211256470 134022495232927970 171351252979883242) (.w4 324156745871730826 95774787900740394 171068472345430878 311532272475113046)) (.seq (.w4 308710981425367674 133913023875980254 354174485823295210 134198999914060598) (.w4 40463795339336566 171357291719233194 176138204549026706 166708874428748698))) (.seq (.seq (.w4 96056095481466714 368248200570013258 220194943925033342 324896148189583366) (.w4 72835294706467822 315746288245741206 315184107068138282 119278674361257142)) (.seq (.w4 214140569044060046 224690331629327110 290976485954099466 136271297162324106) (.w4 106052575866461862 171356364182979610 174167716503294858 174448336776926042)))) (.seq (.seq (.seq (.w4 59186975133337370 365151975826196042 43565473658546402 17100062411657050) (.w4 280568032129777674 232854655249131746 269586608290994642 103378537868759134)) (.seq (.w4 148693208955424874 171351682519078370 166567892072862474 60167954346479450) (.w4 368248518179359450 280561615440914570 176982423314403439 315192031358554694))) (.seq (.seq (.w4 164034557190284010 163190106640814638 161923430453940758 159953049780818410) (.w4 156997476623782314 154182649544511834 151649288852279566 149678912494571718)) (.seq (.w4 147145551781761162 145315904301633606 143767744683511830 142219585200918506) (.seq (.w4 168678194220437442 149253435880575670 151368458118828202 153901118730473694) (.w4 35400200782549286 166286022022468498 288727318998618886 141231304522139566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 140393846005501862 165581905050144650 335170561337921394 302520623745142634) (.w4 353349146969062 43980484473324762 257199084966838666 155729331837537298)) (.seq (.w4 158827081151222114 161078958277071282 171634454588232178 176138286144365138) (.w4 155872139372335462 171493953301713534 63967716104801286 368248200570013258))) (.seq (.seq (.w4 83531703381239946 132650986402152822 322361152234524126 104500877355845938) (.w4 166708616730711838 225533777314516826 224830420492028886 302524111117420178)) (.seq (.w4 353911911548526 257199084966839514 106048998448106514 302561653635098762) (.w4 302519288116746129 106048998452433338 74805172867105918 57915544694359690)))) (.seq (.seq (.seq (.w4 171494009167090590 90425788485800838 59186970970229690 72842888276805194) (.w4 107882292268571510 119804585741330570 56930794581206510 277607996753381858)) (.seq (.w4 119424183448437786 280565506777092954 171351510680938722 315712569584855178) (.w4 103659407474100562 117729410925267022 58902278972968234 166286709213038614))) (.seq (.seq (.w4 220187092838189738 247353018678843398 280569062933989010 230143201895327882) (.w4 351845908420750 251006429354591526 174448336784137938 257169326245086334)) (.seq (.w4 258326977738900702 221172263668359826 119416839096305206 280565506777092734) (.seq (.w4 171352966687566050 288725307817437322 220333263536852250 86767833485353918) (.w4 50456019566267682 47076709210857518 251013632298650642 109848566818342830)))))) (.seq (.seq (.seq (.seq (.w4 236090467500886974 138279665558164314 119839644386530142 290976485988439062) (.w4 365148643003539238 98025886596567670 311391200078531042 83669603001109506)) (.seq (.w4 119278639997722066 58484906923067278 166286576069056454 60170600012649062) (.w4 290976485954099466 277932593251688230 169941597425436009 49474898863263294))) (.seq (.seq (.w4 36804238332330474 365148642919128030 138279644082279030 185890275788526430) (.w4 212306390539243193 40467699507209166 224831391155034166 171493858737588102)) (.seq (.w4 90425788386054774 368248200570013258 109856753054456190 233419131236550255) (.w4 354174485934837058 57917116552643710 247348358532374234 166286717803238150)))) (.seq (.seq (.seq (.w4 174448336777057114 280569062933990058 365146705844185314 311494795782723698) (.w4 56935974196808706 222585973668776978 62419573675592010 72877978182166754)) (.seq (.w4 81285496947805341 311524618843260498 277605733116224070 634394621318742) (.w4 171634596277460646 166292485948511110 174448336777057114 1760453505919202))) (.seq (.seq (.w4 264378761711296294 70442366377599038 93101170786632142 502058147316202) (.w4 36806171080591874 176000701245104706 165582970235851530 174448336776925802)) (.seq (.w4 56649890726742462 315184103038197838 72835054018300802 110556016684113702) (.seq (.w4 216387180652596366 171355440583347330 209030851877087370 81278874078218566) (.w4 352760251930184742 353887131119455390 352803201839991826 0))))))))
def a23 : List (Nat × Nat) := [(1537,6345968216473262587920),(1398,631425591254284993227129217069),(1215,23295336433119447486823030124536074486690892447760),(1571,326708293447554784283059513743070065844249),(1320,594263813476378732962540552237),(1757,6346333018489446694928),(517,626455997449069333027335299130),(250,326703143662735730732301486614956891955216),(115,51988385441318488336728080),(2506,17294962108647467589458834771897684764578387873393581623854170964242316380821936017625976999426359312)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109142418389018409 113507007108023274 280565558351696778 229616663362869254) (.w4 220187230121430010 365148642890943558 70545743344112246 291259485692561630)) (.seq (.w4 202030174472312102 492583357323662 36381768211958846 277612356061037590) (.w4 174308767524393886 69174359032270682 368248518179358686 113091134016259054))) (.seq (.seq (.w4 46419330237403766 499017529232541 257199497324464390 311391199997528546) (.w4 45671022263995394 138279665503374482 113093809936733022 109856753113567862)) (.seq (.w4 226800771133637927 57078876341606518 112099030875702674 30751151943262890) (.w4 36663230361830714 171637839106090466 236089690140641006 365148642815446174)))) (.seq (.seq (.seq (.w4 138279665558164314 280565498401330014 222579037296826935 311391200189680110) (.w4 113647194956565506 56649770447213590 166284772366164046 280561418179515142)) (.seq (.w4 101270267314477623 308709413827447418 196824519528487902 354169357710467826) (.w4 109847025072933986 112381382033343466 247349574011128902 171493858885176250))) (.seq (.seq (.w4 166286717807170318 174448336777057114 107882292406460198 197637222814001290) (.w4 361479487163374 251016415153818642 174165831193009874 138279665557246562)) (.seq (.w4 331338781782250334 17102884262320466 81275910451429802 89024310490498266) (.seq (.w4 108166262706342930 106470089716079478 165582729651234954 280565506777092714) (.w4 80824691005130486 124447582645061734 241019651326806090 96056207151927018)))))) (.seq (.seq (.seq (.seq (.w4 368248200570013258 171352966695420314 310540100639984274 335419322833112082) (.w4 178395218480007014 61291633714600034 107457030247352138 133913457566746198)) (.seq (.w4 93100685557048790 18929426516609614 492591947260538 36803972078308370) (.w4 277612356142442598 174165831012651914 166567874946732890 308010596940320602))) (.seq (.seq (.w4 288865608311578406 368246357881066374 365148642815446574 189086023427859011) (.w4 205695731335105470 176277803799741986 75225993723712390 107882292334495306)) (.seq (.w4 353349147885586 368242956383487194 133913152828539886 365148642815446574) (.w4 219342603452712315 187823066745086578 49333933610174710 138279820146442802)))) (.seq (.seq (.seq (.w4 290976485963404126 315188208784447870 71709648058254970 171352966781537962) (.w4 56931219672205574 89299682336639458 43699000878899862 108166262517472398)) (.seq (.w4 93566483427436682 53554606537903841 107596401950526522 207520461067062886) (.w4 134337211868841286 109151489346577610 81275910313151074 89024310490498266))) (.seq (.seq (.w4 311533341940189174 308570243938591378 288865608446053934 56649890721502086) (.w4 107882292406460494 280569582773799862 220187831483704062 100040313300783734)) (.seq (.w4 324051320476076037 175855591421581014 174448336777056894 95211137913395582) (.seq (.w4 44552891996243538 42996425826960766 36662126504510566 108729212470370002) (.w4 133912800453535970 308015136717869686 360929846725478407 75792869233992306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133913101069388154 315186928912503394 81278126524403430 88455841537525330) (.w4 493107631950422 311384993927070742 216386940160379922 132084312778678834)) (.seq (.w4 365148642815449202 321626078314563198 309840665287656990 129692183359071570) (.w4 107453929499330802 217659079269750778 109004073255636714 184021294910605206))) (.seq (.seq (.w4 71426060074158142 138279957624460170 96055425359221598 107882292334495306) (.w4 105627580555529142 132084054828975230 81281128802752626 92818110969874934)) (.seq (.w4 97182076912600782 79845675828814 353499437925386 311384993927070738) (.w4 216386940160379922 280571421158351410 106611969799784143 165864183299511622)))) (.seq (.seq (.seq (.w4 56649770540666714 36802868253368398 108729212470370002 229234746519005322) (.w4 28079596456054373 130819595186015214 133915003700970350 1759659095687682)) (.seq (.w4 81275918909640238 92824845446349850 311391169932232446 315184656985820178) (.w4 174448336784133862 280569582773807330 171352966781537962 96619121601259658))) (.seq (.seq (.w4 108723315668748554 133913114123634694 290976485976380250 85218728921467954) (.w4 171352966781537962 174448336878641170 216387107711166690 83151814702341926)) (.seq (.w4 56795485889433321 257345668202169610 83107752640449470 165582729713486802) (.seq (.w4 290976485954097766 58336554395569202 138277634140217362 216387107711161182) (.w4 368250781738147622 193444079445641531 74669456108357302 11475721078377430)))))) (.seq (.seq (.seq (.seq (.w4 133911945874705342 127726750603476994 100002401733904698 107880651545584178) (.w4 165582974521906974 138279669852344934 61715194733597534 368248200570013258)) (.seq (.w4 60207064254457994 108158497198252693 83670900221348102 122797180255544062) (.w4 80753208787800838 130534877317636285 133074148071640670 110133868590337726))) (.seq (.seq (.w4 132648602542741646 138279656972556558 290976485990011742 310540100639983878) (.w4 108165231657943042 365151271281828498 217193853941393634 314766318412046962)) (.seq (.w4 213857397632077610 116322087525881998 76350811258556194 88455738447563410) (.w4 108159592418707026 257482553098314362 175856721025763574 107882292154536566)))) (.seq (.seq (.seq (.w4 225538682206230642 68051955230905274 290976485954099142 60176419907510054) (.w4 99011853444481699 132788236303895295 4298727574405234 115345609683045350)) (.seq (.w4 107211856598602502 130542947838791113 107182302666885118 103656680072743678) (.w4 166286709213042958 87755147730293350 59185536350099838 109144179389043614))) (.seq (.seq (.w4 290976485988439062 36380642891737226 99055245312728786 196689365226425825) (.w4 136594668162846358 308288829151054894 217513338250403886 72024458463998)) (.seq (.w4 36663226041303050 109009656607213142 238201499810204242 40465346054398586) (.seq (.w4 171493858758827158 174448336776663942 107882292151126538 59185536459672502) (.w4 109144179389043614 290976485988439062 164604130 0))))))))
def a24 : List (Nat × Nat) := [(1537,774654323299942416),(1757,2821302913287177137506897722789249225268117533),(1440,344396829578238777505397283309160132493341),(106,8965444071660094445951521496711226),(1628,77077913105754101698125869),(427,7084324423159263895568),(168,594264115707923723454043758608),(761,381148322349835666257578144733325131243540),(1255,12103490552646227966920485417564098459573893602766976977207325)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 315714764322842761 132511249524394266 170644928497389334 73963728539682702) (.w4 166286571813930622 220187092838189738 60172159166257158 280569062933989010)) (.seq (.w4 221557777018988682 124202004099306978 74389617438426154 184859921514299410) (.w4 35403902918133046 127441843826003654 174308453932405510 59185437594161790))) (.seq (.seq (.w4 368248200570013258 50040278793169034 46937638191041922 121108360483899718) (.w4 56930794582644534 642825658239458 108157977460015114 251014731533190370)) (.seq (.w4 176138204548897934 174308454172003322 174448336777056894 258711859454486754) (.w4 83812870249447986 108721090880539634 365148642693547074 138279669853000310)))) (.seq (.seq (.seq (.w4 81990825010205534 247349436742796355 122513763939715406 175856721123411010) (.w4 56648645306815094 368250781835665486 129415226687652931 197106904952412466)) (.seq (.w4 184860960960617846 281545948941452270 171351781289037194 174448336784134774) (.w4 290976485990008466 102256928925753126 108159476657987395 83952392377927250))) (.seq (.seq (.w4 225532995730216854 280569062933989010 133033282663164042 171351781289043438) (.w4 174448336776669322 341678661070561062 171356316952759877 166568136940391418)) (.seq (.w4 638642438345346 494090931733530 54255510834316310 108165231658205194) (.seq (.w4 368250781675627154 224550817019567910 136455391031395870 290555828253560382) (.w4 341642755094550374 56649822072673030 56930794421035086 93100548005104206)))))) (.seq (.seq (.seq (.seq (.w4 493158894871162 353499439891478 311384993927070738 368250781814164498) (.w4 276060630413057830 635648939986470 277606433129564422 311391169932233294)) (.seq (.w4 171349062690999314 174448336784134774 290976485954099466 38397388070919974) (.w4 80435643072193137 76217448288815210 57213605388028166 89300206527645266))) (.seq (.seq (.w4 67067054718912994 108160507450164858 7952795779538582 35403902943428626) (.w4 38355022300384834 166286709213042742 174448336784134998 220187092838189786)) (.seq (.w4 60172159166257158 280569062933989010 38387934850787466 290418054329344781) (.w4 122797180275722522 166292485948248838 107456356188458563 107172037830190222)))) (.seq (.seq (.seq (.w4 211886772090768590 18929490688412310 77354732945790 81278805071036426) (.w4 56929437207823370 108159592433524434 108729212658850418 175856721062462590)) (.seq (.w4 174448336776139382 105770826098870718 286615814364661646 225533609684043854) (.w4 220185636685551858 280569062933990058 315713291324565730 81988449822640466))) (.seq (.seq (.w4 128427105038568322 171349676667242574 229616143721763718 225538682209766394) (.w4 290976485954094766 225578247583506214 197529216095165313 289849112826020070)) (.seq (.w4 116044426539635734 261566276651653178 351845902123226 36803972077781006) (.seq (.w4 108162264060203742 45387859611943406 68054429194193938 175856721022094270) (.w4 174167716537502618 166708638205022818 96055141998727002 368248200570013258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 220194943925033342 28361956181609398 362018540490004746 128571450254099758) (.w4 252836291599338866 365146705789912046 220189120003771290 275781643251418798)) (.seq (.w4 105493985466715994 225538428638011174 296326082587558895 67067054718913494) (.w4 322923247329674874 220190807925920646 56648645152807154 218081154394431566))) (.seq (.seq (.w4 138285725702230790 105489630550365022 310508941934270470 348117495362292306) (.w4 252836291660028982 166292485944185606 280565506777092954 116151329274144994)) (.seq (.w4 13159305323289986 7392530102295062 184858693201496130 252838812807142198) (.w4 171354547381278962 174308454025858042 166708616730186338 61715194840026970)))) (.seq (.seq (.seq (.w4 368248200570013258 216387107629377674 224729119534155438 56793205194561897) (.w4 105772076143283218 214138945517589614 60172159059297062 59185480574898950)) (.seq (.w4 290976485988436594 216395031981924134 112385071455308403 166292485944052890) (.w4 311383615278057107 81981393240525842 368241818238913690 171352966681135434))) (.seq (.seq (.w4 108165230626711690 108719712191972362 45671022457464886 166284531845106682) (.w4 166567870659892054 138282998323942018 280563402457289566 105772074815554646)) (.seq (.w4 108166262421654546 113646752406119474 62699944884638742 81980452659727438) (.seq (.w4 174448336720955722 280569062933990058 112666963038906594 112382176758008974) (.w4 171354611703810674 98026139985750154 311391200095570402 277613103280098382)))))) (.seq (.seq (.seq (.seq (.w4 365148642667987994 174448336784003702 50033810279082210 113646752383567390) (.w4 112100869358819478 340799240606914798 175995611813972302 166568132587885454)) (.seq (.w4 315190485069400794 113226472669382158 174308703068823206 92818110960305918) (.w4 310540096344885962 277605814620192986 257201078121597954 112379127117972706))) (.seq (.seq (.w4 368250781733950070 106618763158069030 175854960156541806 113232189279505066) (.w4 368244962022465190 111543021540545370 290458135045542518 111816864561695857)) (.seq (.w4 83953165267833778 1768081343060338 81276133699289382 92819201859323470) (.seq (.w4 103662663078053630 113226627257533762 19071272106531982 174312997914738706) (.w4 368248200461487962 113086010216352694 220187230163769726 166284213753810018))))) (.seq (.seq (.seq (.w4 325423688394806022 112100877712163686 308715791854668410 108861832472504098) (.w4 363881915228291398 16824475891471686 110834227381076178 275776300328229686)) (.seq (.w4 111537889158693670 94086449192175898 171354611750472630 176560554453177234) (.w4 174308694504967066 166567879241831010 61718712384557698 280569062933990058))) (.seq (.seq (.w4 365146705844185314 176309801533084267 134336554800980209 54260561797649298) (.w4 73114862515193674 57071235601859802 115625349589179534 229757250646647822)) (.seq (.w4 347415830960081854 133912366819647118 166284634743968518 166708638213018454) (.seq (.w4 56649134885506906 308009054982316110 175860307174956838 236898674350827658) (.w4 282855797958967718 0 0 0))))))))
def a25 : List (Nat × Nat) := [(420,29080351338811074400610854865283031056),(324,51988422438407569999765533),(1178,94562295324688),(1252,4259615215139321614861094711688999068047466551),(534,4868253726748337469463814998433822),(2009,701010257078604588316978101168134148169733)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 257201013670479057 174448336723056926 280569062933990058 226274027990493410) (.seq (.w4 29910515440356997 171355878588875338 365152293435544182 246924367948485226) (.w4 174448336777056894 280565502515554530 110130037718679967 12180950345125602))) (.seq (.w4 26955187022531798 134335163156859886 176560563047306122 63970512198243158) (.seq (.w4 229622092149361370 280569582605372410 288865595442401898 365148642771276678) (.w4 228598254914310774 176558067592137098 4714832769128094 26671066161415270)))) (.seq (.seq (.w4 351845868569066 36381755374370830 277606428834464786 308710981473733194) (.seq (.w4 75231091975856762 175856729681626858 166568136882852750 280565506777092738) (.w4 166285437853837538 311349699041104646 133919642447973378 104506211555934254))) (.seq (.w4 174448336784003974 171352966701459682 280569582605379722 108166265734795882) (.seq (.w4 108721447302531554 62426209627605254 365153032193911010 288873425222804223) (.w4 71433893998954874 118856904264715946 365148780259123762 280565506777092726))))) (.seq (.seq (.seq (.w4 119389975261554914 296328646608493142 138279635493000990 58622225616671582) (.seq (.w4 43699000874830174 91552521522584718 39908584941749842 229618578972940342) (.w4 108167903257627642 165624077465361374 208506083010612513 46657705271694226))) (.seq (.w4 179936523253651602 91551739862389346 3308986769147474 108157977424634518) (.seq (.w4 108727559040992474 174167716507358090 138279669853000538 229624450294944606) (.w4 171354547278908326 3345090521402362 280571420838012561 73545274188801683)))) (.seq (.seq (.w4 40326494080928726 347414134411958706 56931013515351270 310540568824842838) (.seq (.w4 166286709056545426 56648791288123226 165870368069984334 107880514150140882) (.w4 65516793771174026 265790591615310210 70167935405460438 56930055731349530))) (.seq (.w4 311525147124369902 71567905722928130 166284634743835666 365152293435541210) (.seq (.w4 84383362105543634 370079827868289511 102248506441927682 166286571674084098) (.w4 365146705844182822 53658120858702442 25835154169209166 122944532147144226)))))) (.seq (.seq (.seq (.seq (.w4 166567874954859350 280565506777092738 365148642774690018 100667546968986230) (.seq (.w4 315325463032564358 26956698815237174 101264327331480982 56793741977255950) (.w4 43840240892314994 79566523532506 229763452649544846 240736819147770814))) (.seq (.w4 275924244829897838 122514511221302930 171494000477146366 174448336776663942) (.seq (.w4 368248518179358426 308007242506115454 107880514150138866 218112984458930314) (.w4 265784978059895021 116321718204827222 229763452631196686 21191594380561410)))) (.seq (.seq (.w4 62278363728906590 218076391190630178 166286709213172486 56648722568646490) (.seq (.w4 229624450294947918 308009055224663034 216665992644956939 265082660663396562) (.w4 36806132437549070 108160082216819770 203439202951042218 138279656972558430))) (.seq (.w4 56649770459927390 365154651581128782 87787269763568234 12177802342239465) (.seq (.w4 110133301770002562 289850169417205254 36665433622642698 296326082673056734) (.w4 62278363711871850 135885698083521522 171349681005070782 174308694504969094))))) (.seq (.seq (.seq (.w4 174448336777056894 165862422333032154 96062735506934814 368248200570013258) (.seq (.w4 231868724048406666 20619723636154498 54261154583088542 492592059711978) (.w4 254243395881992958 109004485514960594 40328826223924394 122940404550146450))) (.seq (.w4 180919924738297238 171353125591910458 166568136947733110 70866649127654018) (.seq (.w4 290976485990009514 107882292406460198 291019341237135498 259593615234376337) (.w4 174163726329257122 240414864950367066 171354551545957250 107882292218374370)))) (.seq (.seq (.w4 118542810142288010 89163729525085178 107882292218368774 89018198774714986) (.seq (.w4 108727369929400982 107921612832055078 171351463405751689 133035683361794186) (.w4 66358372343684878 49472845790387110 65654053560321246 277606433129433350))) (.seq (.seq (.w4 311391169932233294 117025010499914746 35541535281582854 174448336776265774) (.w4 174490444742469858 311524910909426145 251010363611489002 71426176124659850)) (.seq (.w4 342488849742670050 92960291535128098 45256605410593794 83670226024074258) (.w4 132930305237518174 171388305729850698 0 0)))))))
def a26 : List (Nat × Nat) := [(1607,626470506329792139651333972013),(2239,626455090754691110157060530234),(2188,58034896476615308652945436),(1176,2832521343356808485791129533953100032409583644),(2468,6346188917595961663505),(2067,433331002135207318363939520540),(11,7416028010227884498949),(1550,7121217899763958546477),(831,5131927527475887773758323842859036),(2616,2676352152885191990530561597620973476491018268),(1217,12053335038584769156364130943189004719450180799191690126802972)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 47 then (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x280a5010a01940228004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c842848351068204240707fe8fc41f4e3bb46ea0d6c1aa62a3c5428a7514d8298852e0a43133420ac3e406bd0a7014542870369055407ec0a0001a else 0x288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406) else (if page < 3 then 0x290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446 else (if page < 4 then 0x298e5318a6294c429865308a6094c0297e52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487 else 0x2a165428a8495082a0e5418a8295032a045400a7f94fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8))) else (if page < 8 then (if page < 6 then 0x2a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465484a90151e2a3a5470a8d15192a30545ca8b15152a28544ca8895102a1e5438a86950c else (if page < 7 then 0x2b20563cac7158c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa89550 else 0x2ba45744ae815cf2b9c5734ae615cb2b945720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b30565cacb15952b28564cac91591)) else (if page < 9 then 0x2c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145820b0396062c08580cb0116012c0057f8afe95fc2bf657e8afc95f82bee57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d3 else (if page < 10 then 0x2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9a5930b25964a2c925920b2396462c88590cb2116402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c1617 else 0x2d405a7cb4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3b96762cea59d0b3996712ce059bcb37166d2cd659a8b3496682cce5998b3296642cc65988b3096602cbc5974b2e165b)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2dc45b84b7016df2dbc5b74b6e16db2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a1 else (if page < 13 then 0x2e505c9cb9317252e465c88b9097202e3e5c74b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7916ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e3 else 0x2ede5db8bb6976c2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54ba997522ea25d40ba7174d2e985d2cba517492e905d1cba317442e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17352e685cccb9917312e605cbcb97172d2e585cacb951729)) else (if page < 15 then 0x2f6c5ed4bda17b32f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a42f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2ef85decbbd17792ef05ddcbba97742ee65dc8bb89770 else (if page < 16 then 0x2ff05fdcbfb17f52fe85fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b7 else 0x307660e8c1c9838306e60d8c1a9834306660c8c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c039806300a6010c01980230026000bff97fe2ffa5ff0bfd17f9))) else (if page < 20 then (if page < 18 then 0x31026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31186030be6178c2e985b30b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc251849308e6118c22984430866108c209840307e60f8c1e983c else (if page < 19 then 0x31826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c419882 else 0x3208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931ae6358c6a98d431a66344c6818cf319c6334c6618cb31946324c6418c7318c6314c6198c2)) else (if page < 21 then 0x328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32346464c8c1917322c6450c8999113220643cc87190d3218642cc8519093210641cc831905 else (if page < 22 then 0x331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997132de65b8cb6996c32d665a8cb4996832ce6598cb2996332c46580caf995e32ba6570cad195932b0655ccaa995432a66548ca89950329e6538ca6994c32966528ca49948 else 0x33a0673cce719cd3398672cce519c93390671cce319c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e))))) else (if page < 35 then (if page < 29 then (if page < 26 then (if page < 24 then 0x3428684cd091a1134206838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b4cf619eb33d467a4cf419e733cc6790cf199e233c26780cef99dd33b8676cced19d933b0675cceb19d533a8674cce919d1 else (if page < 25 then 0x34ac6954d2a1a5334a46944d281a4f349c6934d261a4a34926920d239a46348a6910d219a42348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a15 else 0x35306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd389a7034de69b8d369a6c34d669a8d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a57)) else (if page < 27 then 0x35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a99 else (if page < 28 then 0x36366c68d8c9b18362e6c58d8a9b1436266c48d881b0f361c6c34d861b0b36146c24d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada else 0x36be6d78dae9b5c36b66d68dac9b5836ac6d54daa1b5336a46d44da79b4e369a6d30da59b4a36926d20da39b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b21363e6c78d8e9b1c))) else (if page < 32 then (if page < 30 then 0x37526ea0dd39ba637486e8cdd11ba0373e6e78dce9b9c37366e68dcc9b98372e6e54dc99b9237226e3cdc71b8d37186e2cdc51b88370e6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36da6db0db59b6a36d26da0db39b6636ca6d90db11b60 else (if page < 31 then 0x37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f2cde51bc937906f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee4ddc1bb7376c6ed4dda1bb337646ec0dd79bae375a6eb0dd59baa else 0x386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c2638467088e109c20383e7078e0e9c1c38367068e0c9c18382c7054e0a1c1338247040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfc37f66fe8dfc1bf737ea6fd0df99bf237e26fc0df79bee)) else (if page < 33 then 0x38f471e4e3c1c7738ec71d4e3a1c7338e471c4e379c6e38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5b38b47164e2c1c5738ac7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36 else (if page < 34 then 0x397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c8038fc71f4e3e1c7b else 0x3a0a7410e819d023a027400e7f9cfc39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e759cea39d273a0e739ce639ca7390e719ce239c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd1399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0)))) else (if page < 41 then (if page < 38 then (if page < 36 then 0x3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5c74b4e961d2b3a5474a4e941d273a4a7490e919d223a427480e8f9d1e3a3a746ce8d1d193a30745ce8b1d143a267448e889d103a1e7438e869d0c3a167428e839d06 else (if page < 37 then 0x3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c else 0x3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf3b7c76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e)) else (if page < 39 then 0x3c247844f081e0f3c1c7834f061e0b3c147820f039e063c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077d8efa9df43be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf else (if page < 40 then 0x3cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f199e323c6278c0f179e2e3c5a78a8f149e283c4e7898f129e243c467888f109e203c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e13 else 0x3d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf309e603cbe7978f2e9e5c3cb67968f2c9e58))) else (if page < 44 then (if page < 42 then 0x3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f631ec53d887b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d1e99 else (if page < 43 then 0x3e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bf8f7e9efc3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede else 0x3ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f22)) else (if page < 45 then 0x3f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc59f8a3f127e20fc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793eee7dd8fba9f743ee67dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f63 else (if page < 46 then 0x3fd27fa0ff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa9 else 0x406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa0124020803d007200d4018802d005200940108019002a00440068009000a0003ffe7ff8ffe1ffa3ff27fd8ffa9ff43fe67fb8ff69fec)))))) else (if page < 70 then (if page < 58 then (if page < 52 then (if page < 49 then (if page < 48 then 0x40f881ed03d207940f081d903aa07340e481bd037206d40d881ad035206940d0819d033206540c8818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080f901ea03c407680e901ca038 else 0x417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415282a1053a0a6414a8291051a0a24142827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d) else (if page < 50 then 0x420083fd07f20fd41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf else (if page < 51 then 0x4282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a109321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101 else 0x430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a6a14c429685290a4a148428e85110a1a142))) else (if page < 55 then (if page < 53 then 0x438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187 else (if page < 54 then 0x44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43d887ad0f521e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7 else 0x449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447888ed11d2239447088dd11aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a22444448885110221f443c887510e221b4434886510c2217442c8851109a21244228841107a20e441a8831105a20a)) else (if page < 56 then 0x45228a41147a28e451a8a31145a28945108a1d143228545088a0d1412281450089fd13ea27c44f689e913ca27844ee89d913a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512ba25644aa8951129a25244a28941127a24e else (if page < 57 then 0x45a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a99152a2a445468a89150a29f453c8a7114da29a45328a6114ba296452a8a51149a292 else 0x46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba5173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b08b5d16b22d5)))) else (if page < 64 then (if page < 61 then (if page < 59 then 0x46b88d6d1ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346428c8118fa31e463a8c7118da31a else (if page < 60 then 0x47428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da11b3a36546c88d8d1b1236146c08d7d1af235d else 0x47d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e223c347828efd1de23bb47748ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a2)) else (if page < 62 then 0x485490a52142427484c909521224224842908120fa41e483a907120da41a4832906120ba416482a9051209a4114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e9 else (if page < 63 then 0x48de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a45f48bc917522e245b48b4916522c245748ac915522a245348a49145227a44e4898912d22524494890911d22324454888910d2212441487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c else 0x496892cd25924b1496092bd25724ad495892ad25524a94950929925224a349449285250249f493c927524e249b4934926524c2497492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91ed23d247948ee91d923aa47448e691c9238a470))) else (if page < 67 then (if page < 65 then 0x49ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc9391271a4e249c2938126fa4de49ba937126da4da49b2936126b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5 else (if page < 66 then 0x4a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e527c24f7 else 0x4af095dd2bb25754ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac8958d2b125614ac095792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca538)) else (if page < 68 then 0x4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a64b4a96912d1a5a24b42967d2cf259d4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd2579 else (if page < 69 then 0x4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca978d2f125e14bc0977d2ef25dd4bb8976d2eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb else 0x4c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a61f4c3c987530e261b4c34986530c26174c2c985530a26134c249845308260f4c1c9835306260b4c14982530426074c0c981530226034c04980530025ff))))) else (if page < 82 then (if page < 76 then (if page < 73 then (if page < 71 then 0x4d0099fd33f267d4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a640 else (if page < 72 then 0x4d829b0135fa6be4d7a9af135da6ba4d729add35b26b54d689acd35926b14d609abd35726ad4d589aad35526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d34326854d089a0d3412681 else 0x4e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de49bc537826ef4ddc9bb537626eb4dd49ba537426e74dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826cf4d9c9b3536626ca4d929b21363a6c64d8a9b11361a6c2)) else (if page < 74 then 0x4e909d1d3a327454e889d0d3a127414e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c41387a70e4e1a9c31385a70a4e0e9c19382a704 else (if page < 75 then 0x4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27784eee9dd93baa7744ee69dc93b8a7704ede9db93b6276b4ed49da53b427674ecc9d913b1a7624ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a52749 else 0x4f9c9f353e627cb4f949f253e427c74f8c9f153e227c34f849f053e027bf4f7c9ef53de27bb4f749ee53dc27b74f6c9ed53da27b34f649ec53d827af4f5c9eb53d627ab4f549ea53d427a74f4c9e953d227a34f449e853d0279f4f3c9e753ce279b4f349e653cc27974f2a9e513c9a7924f229e3d3c7278d))) else (if page < 79 then (if page < 77 then 0x501ca035406280b5014a0254042807500ca01540228035004a00540027ff4ffc9ff53fe27fb4ff49fe53fc27f74fec9fd53fa27f34fe49fc53f827ef4fdc9fb53f627eb4fd49fa53f427e74fcc9f953f227e34fc49f853f027df4fbc9f753ee27db4fb49f653ec27d74fac9f553ea27d34fa49f453e827cf else (if page < 78 then 0x509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541e283b5074a0e541c2837506ca0d541a28335064a0c5418282f505ca0b5416282b5054a0a54142827504ca09541228235044a085410281f503ca07540e281b5034a06540c2817502ca05540a28135024a045408280f else 0x512aa24d448a890511ea23144528895110a21d44328855108a20d44128815100a1f943e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f)) else (if page < 80 then 0x51d4a3a547428e651caa38547028df51bca37546da8da51aea35946aa8d451a6a34946828cf519aa331465a8ca5192a321463a8c65188a30d46128c15180a2fd45f28bc5176a2d945aa8b45166a2c5457a8ae515aa2ad45528a8514ea299452a8a35144a285450289f513ca27544e289b5134a26544ba896 else (if page < 81 then 0x5282a4fd49e293b5274a4e549ba9355268a4cd4992931525ea4b9496a92c5256a4a949429245246a489490291f523ca47548c2917522ca45548a2912521ea43548629095210a41d48329055208a40d480a90051fea3f947ea8fc51f6a3e947ca8f851eca3d547a28f351e4a3c547828ef51dca3b547628eb else 0x5302a6014bfa97e52faa5f14bda97a52f2a5e14bba97652eaa5d14b9a97252e2a5c14b7a96e52daa5b14b5a96a52d2a5a14b3a96652caa5914b1a96252c2a5814afa95e52baa5714ada95a52b2a5614aba95652aaa5514a9a95252a2a5414a7a94e529aa5314a5a94a5292a5214a3a946528aa5114a1a942)))) else (if page < 88 then (if page < 85 then (if page < 83 then 0x5386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94da29b35364a6c54d829af535ca6b54d629ab5354a6a54d429a7534ca6954d229a35344a6854d0299f533ca6754ce299b5334a6654cc2997532ca6554ca29935324a6454c8298f531ca6354c5a98a5312a6214c3a986530aa6114c1a982 else (if page < 84 then 0x5408a80d5012a015400a7fd4ff29fd53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d553a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c4 else 0x5498a92d5252a495490a91d5232a455488a90d5212a41547ca8f551e2a3b5472a8d1519aa325462a8c1517aa2e545aa8b1515aa2a5452a8a1513aa26544aa891511aa225442a88150faa1e543aa87150daa1a5432a85d50b2a155428a84d5092a115420a83d5072a0d5418a82d5052a095410a81d5032a05)) else (if page < 86 then 0x5538aa6d54aaa945526aa49547aa8e551aaa31545aa8a5512aa21543aa855508aa0d5412a815500a9fd53f2a7d54f8a9ed53d2a7954f0a9dd53b2a7554e2a9c1537aa6e54d8a9ad5352a6854cea999532aa6454c6a989530aa6054bca97552e2a5b54b2a96152baa5654aaa951529aa5154a0a93d5272a4d else (if page < 87 then 0x55deabb9576aaec55d0ab9d5732ae555c8ab8d5702adf55baab6d56d2ad955b0ab5d56b2ad555a8ab4d5692ad0559cab31565aaca5590ab19562aac45584ab055602abf557caaf555e2abb5574aae555c2ab7556aaad1559aab15560aab9556aaac5556aaa9554aaa7554caa955522aa35542aa8154faa9e else 0x5682ad0159fab3e5678aced59d2b36566aacd1599ab325662acc1597ab2e565aacb1595ab2a5652aca1593ab26564aac91591ab225640ac7d58f2b1c5636ac6958bab16562aac49588ab0f561aac31585ab0a5612ac215832b055608ac09580ab0055fcabf557e2afa55f0abdd57b2af455e6abc9578aaf0))) else (if page < 91 then (if page < 89 then 0x572cae555ca2b935724ae455c82b8e5718ae2d5c4ab86570aae0d5c12b8156feadf95beab7c56f6ade95bcab7856eeadd95baab7456e6adc95b8ab7056deadb95b6ab6a56d2ad9d5b32b6556c8ad8d5b12b6156c0ad7d5acab5856acad515a9ab5256a0ad3d5a72b4d5696ad295a4ab47568cad155a22b42 else (if page < 90 then 0x57e0afbd5f72bed57d8afad5f4abe757ccaf955f22be257c0af7d5ef2bdd57b8af6d5ecabd857aeaf595eaabd457a6af495e82bce579aaf315e5abc95790af1d5e32bc55786af095e0abc0577eaef95deabbc5776aee95dcabb85768aeb55d62baa5752ae995d12ba0573eae795ce2b9b5734ae655cc2b97 else 0x5882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0c1617ac2e585ab0b1615ac2a5852b0a16132c255848b089610ac20583eb07560dac18582eb05960aac145824b0456082c0f581cb0356062c08580eb0156022c035804b0055feabfc57f6afe95fcabf857eeafd95fa2bf1)) else (if page < 92 then 0x5918b22d6452c895910b21d6432c855908b20d6412c815900b1fd63f2c7d58f8b1ed63cac7858eeb1d963a2c7358deb1b9636ac6c58d6b1a96342c6758ccb1956322c6358c4b1856302c5d58b8b16d62d2c5958aeb15962aac5458a6b1496282c4f589cb1356262c4b5894b1256242c47588cb1156222c42 else (if page < 93 then 0x65f4bb419c1b0916b7ac1e1bb1b77e6a7cbd91bcab45c6f0eb375666accc5996b329664acc7598cb3156622cc35984b3056602cbf597cb2f565e2cba5970b2d965aacb45966b2c1657acae595ab2b1655acaa594eb295651aca1593eb27964eac9c5936b26964bac96592ab251649ac925922b241647ac8e else 0xc82dbc1308966b0b555aaeb6ee63c4d759b04b391645cc7917472eee5b68cba9a13b27266dac82598c350e5e74bc6da89b5566e38d809afbb52f5ae6d85595334936c4ecbf9b63b50869b8d2c199eb48163ceb7f98f83309)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11594 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-11594)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 47, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5999) : wantedMask i=outRhs i := by
  by_cases he0_47 : i<3008
  · by_cases he0_23 : i<1472
    · by_cases he0_11 : i<704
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
        · by_cases he5_8 : i<512
          · by_cases he5_6 : i<384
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
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases he9_10 : i<640
              · have h := outPg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases he11_17 : i<1088
        · by_cases he11_14 : i<896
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
        · by_cases he17_20 : i<1280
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
          · by_cases he20_21 : i<1344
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
    · by_cases he23_35 : i<2240
      · by_cases he23_29 : i<1856
        · by_cases he23_26 : i<1664
          · by_cases he23_24 : i<1536
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · by_cases he24_25 : i<1600
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
          · by_cases he26_27 : i<1728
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
        · by_cases he29_32 : i<2048
          · by_cases he29_30 : i<1920
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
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
      · by_cases he35_41 : i<2624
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
        · by_cases he41_44 : i<2816
          · by_cases he41_42 : i<2688
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
  · by_cases he47_70 : i<4480
    · by_cases he47_58 : i<3712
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
        · by_cases he52_55 : i<3520
          · by_cases he52_53 : i<3392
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
          · by_cases he55_56 : i<3584
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · by_cases he56_57 : i<3648
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := outPg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
      · by_cases he58_64 : i<4096
        · by_cases he58_61 : i<3904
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
          · by_cases he61_62 : i<3968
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
        · by_cases he64_67 : i<4288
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
          · by_cases he67_68 : i<4352
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases he68_69 : i<4416
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
    · by_cases he70_82 : i<5248
      · by_cases he70_76 : i<4864
        · by_cases he70_73 : i<4672
          · by_cases he70_71 : i<4544
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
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
      · by_cases he82_88 : i<5632
        · by_cases he82_85 : i<5440
          · by_cases he82_83 : i<5312
            · have h := outPg82 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
            · by_cases he83_84 : i<5376
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
          · by_cases he85_86 : i<5504
            · have h := outPg85 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
            · by_cases he86_87 : i<5568
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
        · by_cases he88_91 : i<5824
          · by_cases he88_89 : i<5696
            · have h := outPg88 ⟨i-5632,by omega⟩
              rw [show 5632+(i-5632)=i by omega] at h
              exact h
            · by_cases he89_90 : i<5760
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
          · by_cases he91_92 : i<5888
            · have h := outPg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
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
