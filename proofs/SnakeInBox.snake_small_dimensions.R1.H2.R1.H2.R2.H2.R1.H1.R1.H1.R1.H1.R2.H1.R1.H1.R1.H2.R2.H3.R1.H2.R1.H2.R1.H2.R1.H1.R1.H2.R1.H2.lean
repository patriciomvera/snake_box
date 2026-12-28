import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4fc13e04f413b04e813904e013704d413404cc13104bc12e04b412c04901220430109042010003a00dd036c0da03640d8035c0d503500d203440ce03100b1029c0a1026809502500930248091024008801e8068018c062018405f017805d01700540094024006c01a00640180058014 else 0x9a826909a02660990262098424908e823908e023308ac227087421c086c218085c216084420c082c20a08202070818204080c202080420007e41f807dc1f607d41ed07b01eb07a81e7078c19a0660197063c18e063418b05b816c05ac16a059015e053414a0514144050c1420504140) else (if page < 3 then 0xc503130c143040c0c3020c043000bf82fd0bf02fa0be42f40bb82e20b742d70b542d40b4c2d20b442cf0b382cd0b302cb0b242c80b1c2c60b142c40af82bc0aec2b80adc2b50ac82af0ab82ac0aa42a80a982a50a8c2a20a842a00a7c29d0a602970a582950a5029309c427009bc26e else (if page < 4 then 0x1124448110c44210f843c10c8420107c41c1064417105840c102c40a10244080fec3fa0fe43f70fd83f20f483cf0f383cd0f303ca0f243c60f043c00ee03b50ec83b10eb43ac0eac3aa0e7839d0e703990e5038a0e243880e1c3860de03770dd436a0da43680d8035e0cd83350cd0324 else 0x144c512144450f143850d143050b1428509141850513b44ec13ac4ea13a44e813984e4132c4c012fc4be12f44bb12e84b912e04b712d84b312c84af12b04a71284498125c49612504931238489122048311f847d11f047b11e447811d447411cc4661144450113c44e113444c112c44a))) else (if page < 8 then (if page < 6 then 0x17f45fb17e85f917e05f717c85ed17905d117085bf16ec5b616d45b316c85b116b05aa16a059d165c590163858215fc57d15f057815d456d15b056a159c565158055e1574552153454c1518541150053f14f853d14f053b14e853914e05371484520147851d147051b14605171454514 else (if page < 7 then 0x1adc6b11aac6aa1a906a31a8869a1a586951a246871a0c68019f067719c066819946631988661197c65e197465c196c65a196465819586531948651194064a1924648190864118f863818cc63218c463018bc62e18b062a18a4627189461f18686191850610183460b180460017fc5fe else 0x1d0c7381cd472c1c987251c907231c887211c687191c607171c507131c487111c3070a1c087011bfc6fe1bf46fa1be06f11bc06ef1bb86ed1bb06eb1ba86e91ba06e71b986e51b906e21b846e01b7c6de1b706d91b606d71b586d51b506d31b486d11b406cc1b186bc1aec6ba1ae46b8)) else (if page < 9 then 0x1ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47f01fbc7ee1fb47ec1fac7e71f987e51f707da1f647d71f587d31f447d01f347ca1f1c7c51f107c31ef87bd1eec7b81ec87b01eb879f1e6c7991e587951e5078f1e307871e147831e087811dfc7771dd875f1d547541d3c74a else (if page < 10 then 0x2458914243490c24148ff23e88f623c88ed23a88e923908e1236c8da23648d823588d523488cf23388cc232c8bb22d88ac22ac8a822648962254894224c892224088f223487521d087321c887121c086f2150853212484620d082b209c824208481a205c812204480f202480720087fe else 0x2840a0f2838a0d2830a0a281ca0627f89ed278c9e227809df27749db27589d527509aa269499e267099b2668998265c996264c98d2624986260897c25e497825d497125b896c25a8966257495c256c9592560956254094d24f493824bc92e24b492b24a891e247491c24689192460917)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x29eca7a29e4a7829d0a7329c8a7129c0a6f29b8a6d29b0a6b29a4a68299ca662990a632988a612980a5e2970a5b2968a592960a532944a4e2934a4c2928a492918a45290ca422904a4028fca3d28f0a3b28e8a3928e0a3728d8a3528c4a3028bca2e28b0a2a28a0a272888a212858a11 else 0x3290ca32cc4b302cbcb2c2cacb2a2ca4b282c94b242c88b212c80b1d2c70b1b2c68b152c50b132c40b0f2c38b0b2c28b092c14b042c0caff2bf8afd2bccaf22bc4ace2b34acc2b14ac42b0cabd2af0abb2a3ca8e2a34a8c2a2ca892a1ca862a14a842a0ca822a04a8029fca7e29f4a7c) else (if page < 14 then 0x35b4d6c35acd68359cd653590d633580d5f3574d593560d573550d533548d4f3538d4d3524d48351cd44350cd4234e8d3934e0d153450d133414d043400cff33f8cfd33e4cf833d8cf533d0cf133c0cef33b8ceb33a8ce93398ce53390ce13378cdb3368cd93340ccf32b4cac32acca5 else (if page < 15 then 0x3d48f513c20f073c0cf023c04f003bf0efb3be4ef83bdcef43bccef23bc4eee3bb4eec3ba4ee83b9cee33b7cedc3b6ceda3770ddb375cdd63754dd4374cdd0373cdcd3730dcb3720dc63714dc136f4dbc36ecdb836dcdb636ccdb236c4dad36b0dab368cda23684d7435ccd7235bcd6e else 0x3f60fd73f58fd33f48fd03f3cfce3f2cfc93f20fc53f10fc33f00fbf3ef8fb33ec8fae3eb4fac3eacfa73e98fa43e8cf9f3e78f9d3e70f983e5cf963e48f913e40f8c3dfcf7e3df4f7a3de4f783ddcf763dccf703dbcf6e3dacf6a3da4f683d8cf623d84f5d3d70f5b3d60f573d58f53))) else (if page < 19 then (if page < 17 then 0x41a906941a106541910634181058415d056413d04e413504a41250484115044410d04240fd03e40f503c40ed03840dd028409d026408d0224085020407d01c4065018405d014404500540110034000fff3ff8ffd3ff0ff93fe0ff63fd4ff43fc4ff03fbcfee3facfea3fa4fde3f68fd9 else (if page < 18 then 0x507141b50694195061417505940f503940c502d409502140750194054ff53f94fe13f74fd93f54fd13f34fc93f14fc13ef4fb93eb4fa93e94fa13e74f953e44f8d3e24f853e04cc12b949a924642ed0b142b90ab42a50a84285087421908541f907d41f107941e107741d107341c9071 else 0x51e547851d947551c146d51b146b51a946951a1467519946551914635189461518145f517945d517145b5169459516145751594555151452514544a5125448511d4465115442510143f50f543c50ed43a50e543550c943050b942c50a942950a1427509942550914235089421508141f)) else (if page < 20 then 0x53c14ee53b54eb53a94e9539d4e6538d4df53794dd53714db53694d953514d0533d4ce53314ca53194c553114c252f54bb52e54b652d54ae52b54ac52a94a952a14a752914a352894a1528149f527949d527149b52694995251493524948f523948d523148b521d486521548451f147a else (if page < 21 then 0x550953e54f553c54ed53a54e553854dd53654d553454cd53254c552f54b952d54ad52a54a5528549d525548d522548151f547951d547151b546951954615175459514544d5125445510543d50e543550c542d50a5425508541d5065415504540d50254014fe53f54f753d54f353c94f1 else 0x56cd5b256b15ab56a95a956a15a756915a3568559c566d5975655590563158b561d5865615583560957e55f157b55e557755d957555d157155c156f55b956c55ad56a55a1565558d562558155e557555c5561557555955555515525545550553d54e553554c552954855195455511543))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x58d963158bd62e58b562c589d624588d6225885620587d61958616175855610583d60d582d60a582560858055ff57f95fd57f15fa57e55f557d15f257b55ea57a55e8579d5e657955e357895dc576d5d957595d557495d157415cf57395cc571d5c357095be56f55bb56e55b856d95b4 else 0x5b156c35b016bf5ae96b85ad96b55ad16b25aa96a95aa16a75a956a35a7569b5a5d6955a516935a3968c5a256865a0968059fd67e59f567c59e567759d967559cd67059bd6695999665598d662598165b596965959596535945650593d64e593164959216475915644590963d58ed638) else (if page < 25 then 0x5d8d7615d8175e5d697575d4d7515d4174f5d3974d5d257465d0d7405cfd73e5cf573c5ce97395ce17375cc972e5cb57295ca17275c917225c857205c7571c5c657185c597155c4970f5c3970d5c3170b5c257075bfd6fe5bf56fa5bdd6ef5bb96e25b716d95b596d55b3d6cb5b296c8 else (if page < 26 then 0x5fbd7ed5fad7ea5fa17e75f957e25f857e05f7d7de5f757db5f657d65f4d7d15f3d7ce5f2d7ca5f217bd5ee97b45ecd7b25eb17ab5ea97a95e857a05e7d79d5e717995e617975e597945e497915e3578a5e257845dfd77c5de97795de17775dd97755dd17705da97685d9d7665d95764 else 0x61a9869619d864618d8626185860617d85d617185a6165858615d8566155853614584e61298486111841610183f60f583c60e983660d183360c982860998236089821608181e607181a60658176059814604d811604180f6025808601580260058005ffd7fd5ff17fa5fe57f85fdd7f4))) else (if page < 30 then (if page < 28 then 0x638d8e263858e0637d8de63758dc636d8da63658d8635d8d663558d4634d8d263458d0633d8ce632d8ca63258c663118c263018b962d98ab62918a362858a0627d89e627589a62618956251891624188f623188a62258886219884620d881620187a61e187661d587461c987061b586c else (if page < 29 then 0x6585960657d95d656d95665559546545950653d94c652d94a652594765119436509941650193f64f993b64e593764d993064b99296491922647d91b64659166455913643590c6425908641d90663f98fd63f18f963e18f663d58f263c18ef63b98ed63b18eb63a98e9639d8e663958e4 else 0x67299c967219c567119c367059c066f99bb66dd9b466cd9af66b99ad66b19a966a19a666959a4668d9a1668199f667999d667199b6665998665999566519926645990663d98e66319896615984660d982660197b65e997765d597465cd97265c597065b596c65ad96965a19666595962)) else (if page < 31 then 0x68d1a3268c5a3068bda2e68b1a2b68a5a28689da25688da226885a1f6879a1c686da176859a156851a136845a106831a0b6821a056811a026805a0067fd9fd67f19fb67d19f367c99f167bd9eb67a99e967a19e667919e367899de67759da67659d767559d467499d0673d9cd67319cb else (if page < 32 then 0x6ab5aa96a9daa46a7da9e6a69a976a55a916a41a8f6a39a8d6a2da876a11a8069fda7c69eda7a69e5a7869dda7569cda7169c1a6f69b9a6d69ada6a6995a64698da626985a5f6979a5d6971a5b6965a58695da566951a536949a4e6931a4b6925a486915a3f68f5a3c68e9a3868dda35 else 0x6d15b446d09b416cf9b396ce1b376cd9b356cd1b336cc9b316cc1b2c6cadb296c9db266c8db226c81b186c59b146c4db106c31b0b6c29b096c0db026bf5afc6be5af76bc9aef6badae96b9dae66b79adb6b65ad86b5dad56b51ad36b49acf6b39acd6b31aca6b25ac86b19abb6addab5)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x6ef1bba6ee5bb86eddbb46ecdbb16ec1baf6eadba96ea1ba66e95ba26e85b9f6e79b9d6e71b9b6e69b996e59b956e4db916e41b886e19b856e11b826e01b7f6df5b7b6dddb766dd5b746dbdb696d9db656d81b5e6d75b5c6d6db5a6d65b576d51b526d39b4d6d31b4a6d25b486d1db46 else 0x70e5c3770d5c3470c9c3170c1c2f70b9c2d70b1c2b70a5c277099c24708dc207079c1d7071c1b7069c197061c177055c147049c117035c0c7029c09701dbfa6fc5bee6fb5beb6fa9be86f9dbe46f85be06f7dbde6f75bda6f51bd36f3dbca6f21bc76f19bc56f11bc26f05bc06efdbbe) else (if page < 36 then 0x72d5cb472c9cb172c1cac72adcaa72a1ca77299ca47289c9f7275c9b7269c967255c94724dc927245c907239c8d7231c8a7219c817201c7e71f5c7c71e5c7671d5c7471c9c7171c1c6f71a5c68719dc66718dc627185c597161c577159c54714dc527145c4e7121c427105c3e70f5c3b else (if page < 37 then 0x74bdd2e74b1d2a74a5d28749dd24748dd227485d1f7471d1b7469d18745dd167455d14744dd127445d10743dd0e7435d0c7421d067411d037405cfe73f1cf973e1cf773d9cf573c1cef73adce77399ce37389ce07375cdc7365cd57335cca7319cc57311cc27301cbf72f9cbd72e1cb7 else 0x7745dcf7731dc67715dc4770ddc27705dbc76e9db976e1db476c1dae76b1da4768dda1767dd9e7669d997659d94764dd917635d88760dd7f75ddd7575d1d7375c5d7075b1d5f7579d5d7571d5a755dd4d7531d4b751dd467515d44750dd4274f9d3b74e5d3874ddd3674d5d3474cdd32))) else (if page < 41 then (if page < 39 then 0x7949e517941e4c7919e457911e437909e3f78f9e3d78f1e3b78e1e3678a9e2978a1e257891e237889e20787de1e7875e1c786de1a7865e187855e147849e0e7835e0c7821e077815dfe77eddf877dddf577d1df377c9df177c1deb7799de57791de37789dde7771ddb7759dd4774ddd2 else (if page < 40 then 0x7aedeb77ad5eb37abdeae7ab5eac7aa9ea97aa1ea77a99ea47a8dea17a81e9f7a71e997a61e977a51e937a49e917a41e8f7a39e8d7a2de8a7a25e887a19e857a09e8179fde7e79f1e7b79e5e7879d5e7479cde7279c5e7079b9e6d79b1e6b79a9e6979a1e66797de5e796de577955e54 else 0x7d8df617d71f5a7d55f4e7d21f477d05f3f7ce1f337ca1f247c65f187c5df107c35f0c7c29f097c1df067c05efe7bf5efa7be5ef87bddef67bd5ef37bc9eef7bb5eec7ba9ee87b99ee57b89ee17b79edd7b6deda7b61ed67b55ed47b4ded17b3dece7b2dec87b19ec57b11ec17af9ebd)) else (if page < 42 then 0x8096024808201f807a01b8066017804a011804200f803a00b802a009800e0007ff9ffb7fe9ff57fb1fea7fa1fe47f8dfe27f85fe07f75fd17f3dfc57efdfbc7eedfb67ed5fb37ec1fae7eadf9d7e65f917e31f817e01f7d7de9f787dd5f747dcdf727dc5f6f7db9f6d7db1f697da1f66 else (if page < 43 then 0x82d20b382ca0b182c20af82b60ac82ae0aa82a60a8829e0a682960a4828e0a282860a0827e09e827609c826e09a8266091823a086820a07d81d207081be06d81ae06a81a6064818e05d816e056814e052814204e812a0498122046810603c80ea03580d203080be02d80b202980a2027 else 0x84da10d84020d183420cf833a0cd83320c983220c7831a0c583120c183020bf82fa0bd82f20b5))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2774 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 22, refAt (2752+i.val)<8503 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2774) : refAt i<8503 := by
  by_cases he0_22 : i<1408
  · by_cases he0_11 : i<704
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
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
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
        · by_cases he8_9 : i<576
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases he9_10 : i<640
            · have h := inPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := inPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases he11_16 : i<1024
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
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
      · by_cases he16_19 : i<1216
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · by_cases he20_21 : i<1344
            · have h := inPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := inPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases he22_33 : i<2112
    · by_cases he22_27 : i<1728
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
      · by_cases he27_30 : i<1920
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
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
    · by_cases he33_38 : i<2432
      · by_cases he33_35 : i<2240
        · by_cases he33_34 : i<2176
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
      · by_cases he38_41 : i<2624
        · by_cases he38_39 : i<2496
          · have h := inPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases he41_42 : i<2688
          · have h := inPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases he42_43 : i<2752
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3449, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2774) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3449, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47078130864696149 373317576329996114 10354789630847462 109575260871921618) (.w4 106329335178268346 262409601942104918 170648003892809862 63553801789448770)) (.seq (.w4 90569618297522762 46796647327140654 37793154708738458 282683119094923266) (.w4 383584562506568190 389916426318718918 47219010401406130 144892609698530618))) (.seq (.seq (.w4 389784326089419598 390241388139587954 110559040327322397 148837902145622162) (.w4 108302722351568046 390204378354361306 162345643130949654 47783171266644646)) (.seq (.w4 47359614463182154 46796647327147954 389079646744285694 114361108852838530) (.w4 47078130864696126 388376994155538258 45115579159783790 139689948295008394)))) (.seq (.seq (.seq (.w4 144889598828943602 158264139962059514 71552163320466 359096243500426062) (.w4 124482452613038778 299992816340902614 282683149002418310 387807095175188610)) (.seq (.w4 114361108593716018 47078130864696126 388376994155538258 301923955234777454) (.w4 224271988913671218 345725013936900834 302099875741770682 124483418722205830))) (.seq (.seq (.w4 365012251817746766 149114210367769018 355857756648057678 389078491036976178) (.w4 148700991380725602 114361108593715862 51873659733617438 373176258703197502)) (.seq (.w4 308578411982596582 165299008368224146 47219813281892234 282672755372524858) (.seq (.w4 383584562506568190 389775963788085202 377398963493350174 101550509680536399) (.w4 99862128065711174 252560352883311266 83116398332019282 168397539494135094)))))) (.seq (.seq (.seq (.seq (.w4 167271334748563006 389913376882365070 171208591294793154 47783171324060474) (.w4 144889607225279818 200625844760684418 317996357121547250 162067844581363846)) (.seq (.w4 389494488811374546 388376805412900994 47359614463185410 28921560336115538) (.w4 249176618634379714 110279725924027398 377398963492956942 60450125254531383))) (.seq (.seq (.w4 319269922379736362 148837575671615634 390063640868883462 47359614463185410) (.w4 317996357121550162 387807095081216818 136447144948863106 389502851348630706)) (.seq (.w4 390100650651225150 32300183635825585 299981967278021362 5560077861853682) (.w4 300548177246621138 356427106210093974 109285488135710562 90566646229570138)))) (.seq (.seq (.seq (.w4 46515163740179246 158260733775907130 355859844030730646 389078491036975278) (.w4 387807095081207166 51873664023072898 70449921250886974 389502851348630706)) (.seq (.w4 373169614708213502 263082968249215346 107320016699327482 323769897145667718) (.w4 308576635108270994 67910792739489534 47641098034939842 162067844329057074))) (.seq (.seq (.w4 389924917560290062 354167326156719554 389775963788085202 377398963493350174) (.w4 333621435478223695 205980423372344294 49474172913526778 373176967410550738)) (.seq (.w4 224832683132168562 261849675870571590 106468393422621414 18647736634245706) (.seq (.w4 249176086085184158 317577447604558834 5419130120906746 313778652236418514) (.w4 87614826916685958 136456898601224790 148692646371601226 162070924137278278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67917690244895234 47219993678251458 46796647327139130 158410555407804242) (.w4 38778278471340434 389078491036976254 389537700697811726 186270753838017217)) (.seq (.w4 499674507185382 157841897406931930 249183473503372094 383580709813427186) (.w4 47220354725122566 47641098034939194 158410555407804242 2749481452376466))) (.seq (.seq (.w4 387814022896353282 389819046840697414 106894221964809197 266911896023148278) (.w4 107313015640756226 251720759730307234 73399644718175698 83116398282605902)) (.seq (.w4 162070026169943350 167271334748563006 138134469748789902 116185881322531654) (.w4 2755241204984606 389502834101911554 57218156824996658 22311292382287598)))) (.seq (.seq (.seq (.w4 298157173119194130 359798578210081686 237778458627478098 58619296404017666) (.w4 52566888611253038 73396797096396078 357545034467445134 162060645961500986)) (.seq (.w4 158264139962061462 389776689666134674 388368644828237898 70452827466390) (.w4 171212384069690190 47783171324060474 108305179168277834 389080621479174978))) (.seq (.seq (.w4 157841897327855195 22736853711169410 57219480753605638 146719456859590786) (.w4 383591876582904198 317996357088914238 385378966558026510 148693144685052546)) (.seq (.w4 344465862682679750 167130872137978262 389078491036975182 388369576982686478) (.seq (.w4 195699876816857750 41728839375070966 251716327565234458 92677566891890130) (.w4 47785331695356962 47219559857718602 46938488877679930 355859685291132210)))))) (.seq (.seq (.seq (.seq (.w4 167271334748563006 389491624303465102 50315802079331710 388369576982941526) (.w4 57256361632803478 153622650369937689 299563049017084870 317583825812662738)) (.seq (.w4 162345638519572058 47219379495176130 47641098034939194 387803659206469458) (.w4 389776689648961490 373177156669214794 73959429246715483 305893392792489986))) (.seq (.seq (.w4 106475239582535598 317574724601055818 108298770845999954 22588532471704266) (.w4 70440858947758842 389776689648960894 162211661399523910 47078130879631878)) (.seq (.w4 357545043057641510 354167317566523706 168397539601492766 158264139962066818) (.w4 71603702928018 389502834168111950 49619960470940014 294640067350170550)))) (.seq (.seq (.seq (.w4 54818980567394154 47078130870977954 354167334746917262 2755241004307126) (.w4 387814022896353282 383591876582910782 126145971896134002 276061271635468786)) (.seq (.w4 47219500026636950 42574175036572986 389502834101911554 389076468470320190) (.w4 148735858121976174 126174377438418445 170789479979360474 2749425563805538))) (.seq (.seq (.w4 80153545410019330 154044588038751486 389775740627788954 46938488877688706) (.w4 387807095147791666 158271011950628482 389073891274461838 237080010891366531)) (.seq (.w4 148698848336612358 80160060722709758 47219559945675870 47641098034939194) (.seq (.w4 46796647327147954 355866574239770450 389775740685462322 373177302693645954) (.w4 148727684726695067 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2558,1550383719622765148398920861390016863689223571748521328488970025426955),(2767,9261662272),(1121,1225019235181486097),(2769,1008908580374421582),(2327,67706266081508399558279226),(2342,8264789939242912038942),(1056,594283456786899471366585966603)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97465398781356153 100709379191277806 355865547635492158 356429584534547250) (.w4 387807095179645530 289579011032524927 44973034457731342 170655335182046530)) (.seq (.w4 165299515445812210 51863836823979310 47078130905713542 46796647327147954) (.w4 158404872985585490 37789100258431630 389078491036976314 110279708548475662))) (.seq (.seq (.w4 329689418791849602 153590916000721266 207100898647545154 317583825778316034) (.w4 100700600089651326 47783171216704830 46938488877679946 37792961608090930)) (.seq (.w4 387814022896353282 383584012752595774 364767773857753886 126174854345985965) (.w4 236371830826010758 299149027171049726 62982472088487318 329679076493037398)))) (.seq (.seq (.seq (.w4 388370045128609410 47078130870978442 4297602406098770 387814022896353282) (.w4 373317576331307838 95210815880995995 184157183480498782 388376805192960362)) (.seq (.w4 51863836823979310 92677072792521382 134307651004082958 144187590845859806) (.w4 364584314097174666 295478762778466846 67908812667948078 71161175935790))) (.seq (.seq (.w4 47218976012575566 23154531947316538 298723288454202750 389079646511763866) (.w4 383591910934520986 356429584230976074 387807095179645530 316562698424363374)) (.seq (.w4 191483560040270774 51865099772694810 387811853641778226 47078130863646662) (.seq (.w4 261141955236931410 355858954964508970 389494278537947954 291725017451539230) (.w4 186270753828708557 322925472168090610 116187698252817210 383584240301055230)))))) (.seq (.seq (.seq (.seq (.w4 95924450637582854 47783171216704830 355859577916949834 329689452894432050) (.w4 305756880606701934 383591743547575810 47078130879638302 355859869801850706)) (.seq (.w4 389078491036975182 329689461747034894 154003099713216610 295064212550524962) (.w4 109285488274250738 100699745390891610 46938488588535102 389079646712956210))) (.seq (.seq (.w4 291688505940323134 388366200883840382 329724139311409814 186270766866829581) (.w4 108302722324044786 329687258361570266 389781375353425126 69888015081876118)) (.seq (.w4 91551172885678758 37798823952975182 387814022896353282 110127661600450926) (.w4 22451939690349118 121115357190494258 49612651219848834 126174377396207882)))) (.seq (.seq (.seq (.w4 232151304122340946 56651793458859238 168543950634550590 158410555407798954) (.w4 2749481452376466 389502872756617218 387814044218362454 373177156669214550)) (.seq (.w4 110552640828378483 153615374726136878 100702374065284118 47783171216704830) (.w4 168397535488574794 383584721421927474 71453325203654 170796837393474382))) (.seq (.seq (.w4 387807094971901794 46796647327148830 331341981537609554 153618819056994286) (.w4 251719746257492538 354167308976327714 167271334748563006 317996357121544846)) (.seq (.w4 389777170909571854 388369314637745522 373177324142668438 153615374600931691) (.seq (.w4 251712848535165074 322925472237818626 162343280831439674 47078130905712202) (.w4 354167343337114154 158264139962066818 71522098549394 389502834168111950))))))) (.seq (.seq (.seq (.seq (.seq (.w4 388369314989936918 331412988923292310 179235034790039821 47219499724121882) (.w4 71522272740666 153908330200900430 383591876603358022 373177285269325182)) (.seq (.w4 207100898680284955 87332836455162758 317583825778320402 146721183427012378) (.w4 98873039965463754 47220500481641350 47641098034939194 46796647327147954))) (.seq (.seq (.w4 389494278381840210 383591919567702614 373169146554690334 492987325392075) (.w4 249181407549526286 317302522400412418 95924433247740738 47783171216704830)) (.seq (.w4 121115468884411722 23163190419202346 388369314935541378 138180417661381270) (.w4 138136432866562121 153584001113598614 107173111547371570 22736313684528642)))) (.seq (.seq (.seq (.w4 47078130879634354 158264139962066770 93099001901421202 5704084151800086) (.w4 116185881287662578 2755241204984606 389502834101911554 84840909559638834)) (.seq (.w4 322504642739900033 84799037881125482 47220500543376614 47641098034939194) (.w4 357545034467445134 2755241004307126 389502872756617218 138145551117127958))) (.seq (.seq (.w4 162064262610621174 46938488906394382 195662882307376434 350933628190006194) (.w4 141237171414705142 240177700193504230 49471377011185770 251716580693576042)) (.seq (.w4 165299515174360530 47220500455559686 47641098034939194 357545034467445134) (.seq (.w4 354167317566523706 158410555407798782 6127181172904338 389502872756617218) (.w4 387814044218362454 383591876611346262 229195691043694958 70590495581739922)))))) (.seq (.seq (.seq (.seq (.w4 252558110909596082 249457891925492242 167271334748563006 153897678354846350) (.w4 251709360976898886 355866445601509450 249176618634379714 157839681204063238)) (.seq (.w4 317996357088914238 153802278868429582 375561975770190093 162204647724753870) (.w4 47078130910169766 357545034467445134 162060645961500986 2755241004307126))) (.seq (.seq (.w4 389502872756617218 388376805412901142 317297892625551190 91561571108718954) (.w4 153801698729854286 246084199449955841 47220500445078518 47641098034939194)) (.seq (.w4 357545034467445134 354167317566523706 158410555407798782 389496099452817810) (.w4 146723047483838742 84804028428655602 153759251886058254 322546527401356062)))) (.seq (.seq (.seq (.w4 134337306344756169 387243050010088206 98872786653226006 71521948608386) (.w4 146721673094046542 158264406165363698 249176610044182730 153626842272697350)) (.seq (.w4 317297359857063654 47783171324053866 387814044218361162 354167326156720806) (.w4 383589866551709526 154083882679347998 126171577432084201 154044355790184494))) (.seq (.seq (.w4 153624810579100290 251713690283480806 84804028623293446 47220354514620490) (.w4 47641098034939194 158410555407804242 389073886987751826 389777170909571854)) (.seq (.w4 373310403734612630 379220407438577739 80156298258484738 355859869801842810) (.seq (.w4 389078491036975182 345723991739149118 146724571942422270 47078130879631190) (.w4 387814044218369874 206438099508210462 0 0))))))))
def a1 : List (Nat × Nat) := [(2769,123154564358222),(981,123156980383822),(1042,123157785690190),(1466,123155973750862)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 232854025206829325 116185095328574114 153900659163600098 67917690450946886) (.w4 168543950634550590 70452827460266 389502834168111950 221313099194673518)) (.seq (.w4 231166760007306370 93382001534897078 365294048873227946 47078130910169614) (.w4 344465862731043510 167130872137978262 389078491036975182 354731667998583614))) (.seq (.seq (.w4 354167317566523706 162071069957367698 154857570571856654 355866591397879358) (.w4 167271334748563006 389502834168107662 154326969019568407 355866591412037774)) (.seq (.w4 167271334748563006 251720884606669454 280670434135444514 138283694094484094) (.w4 153899808957868866 158552632955703806 352228483476286 167274306949809090)))) (.seq (.seq (.seq (.w4 153943501473254434 13164390540584617 147285258466562126 168543950952403222) (.w4 70452827460266 389502834168111950 14008466549746502 272398815418457262)) (.seq (.w4 158410555407805214 37793116052853138 389502834101911554 116711651043515378) (.w4 109569570074338346 14718039062154166 383586834494983238 86062410839821102))) (.seq (.seq (.w4 83116398282343750 388375907445310774 168397535312548350 37789100105213826) (.w4 387814022896353282 109287704510016318 139235189673495598 107322675141613398)) (.seq (.w4 359524868428598086 178107077625577738 136026714829168822 166713774968736934) (.seq (.w4 383584721383523614 158405186420019714 35536299893002922 389078491036976178) (.w4 50746698970114878 109293468036957502 162071069957367698 312695032055802638)))))) (.seq (.seq (.seq (.seq (.w4 384714237544696961 158410555407805214 2749481452376466 389502834101911554) (.w4 203130352998882290 388369095701497490 354167326156719746 59186312880565062)) (.seq (.w4 338836461946342918 15277596055767302 236228443305216978 58619648901454278) (.w4 317996357088912958 50746698970106862 165307005582247230 83117339197247998))) (.seq (.seq (.w4 15703038280402230 110416142411169806 249468058169049250 167130872137978262) (.w4 359525800346856242 112635516365644470 338828851320791090 71522304600042)) (.seq (.w4 389502834168111950 338872080279473186 124062679489779789 191482344519700558) (.w4 338828980118165074 383585069281911478 47220191516365310 46796647327139130)))) (.seq (.seq (.seq (.w4 355859869801850706 317996357121540174 389784360683252530 138705309691060919) (.w4 162070176784911182 158264139962067742 389784360477725330 317577447685554514)) (.seq (.w4 373177324142668558 138275009825383839 158410555438079738 37793116052853138) (.w4 389495816160608594 387811853641777230 325741625416198962 47078130910175510))) (.seq (.seq (.w4 357545034467445134 354167317566523706 389080621491628830 24988610623941446) (.w4 222582456180736714 338834018183872910 167271339052962182 37788099706688170)) (.seq (.w4 171219041202405378 47783171324060474 249183405011961162 389080621636455430) (.seq (.w4 13305165827254642 111395528400375018 325740475217549458 112663771888690022) (.w4 100700436880762270 47501528736269630 46938488877679938 355859685322982706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 167271334748563006 317996357121544846 317297892687817534 47641098034942470) (.w4 317577447685564242 154573462795004686 162070176784911210 387811841119824670)) (.seq (.w4 59186759503030638 280704912814444834 20199078953032050 191619607516480018) (.w4 47219156429246854 37788099705111866 389782178478752894 249176618634379714))) (.seq (.seq (.w4 108305179057389906 355866574409638722 167271334748560306 389491693022941838) (.w4 282964610112924014 111821777835598694 279012764532935810 47501529054122498)) (.seq (.w4 71522272740674 251720893198181198 387811690728721414 84658080230255410) (.w4 147150611282201086 217794894670923254 318843998955703750 128851306224484726)))) (.seq (.seq (.seq (.w4 251717512802275098 312658022075926958 56658691176344214 47078130870979086) (.w4 354167334746917262 2755241004307126 389078491036976178 373177345648831246)) (.seq (.w4 153901531229627063 300409740684135458 112666203094291527 153897429546374214) (.w4 37792854265758338 389502834101911554 312656011935558470 33847376693503874))) (.seq (.seq (.w4 158405147814337430 8239277499198258 168544994373865242 70452827460266) (.w4 389502834168111950 268468648915870390 389079646744808578 122763363043453758)) (.seq (.w4 104361067549891354 178110118639242190 338825754828675546 29203043877982850) (.seq (.w4 108305179070507770 359518610846195954 63967261140918966 168543950634550590) (.w4 158410555407798954 2749481452376466 387814022896353282 385383970180115262)))))) (.seq (.seq (.seq (.seq (.w4 31038442405433742 41732558799576810 344465862629072446 356429575737512338) (.w4 289713331956684242 83117338987013986 47220191198250294 389784309112309050)) (.seq (.w4 248473068631294818 190957460910707346 199920976217444641 348397480233477810) (.w4 383588333304486086 86062410839820814 167130601451750726 317996357121541106))) (.seq (.seq (.w4 170656099806030642 387807095148319478 46796647327148830 158165269841782610) (.w4 126742421513113101 355859564918934946 6127181164521022 282683131979825154)) (.seq (.w4 158405147943967730 162070043576052530 46796647327148830 354167326156720654) (.seq (.w4 158165269857118990 214701556113932457 182752436959646142 272398033807279358) (.w4 6132592823577270 389500703502042298 162070043576048534 46796647327148830))))) (.seq (.seq (.seq (.w4 354167326156720654 251709172232694542 158404868772013954 389073886987751826) (.w4 126604329502277795 389784326323507710 138567016023632567 388370045129660562)) (.seq (.w4 158264139962066818 387814022755848850 238731792182618942 191477246424320442) (.w4 71521948210482 354737680952533838 46938488906387966 47078130900731186))) (.seq (.seq (.w4 249469093382924114 167271334748557710 190875393964184206 232713184608195906) (.w4 355859564934529186 6127181164521022 389500703502042162 158405147943967730)) (.seq (.w4 162070043576052530 46796647327148830 354167326156720654 231693917037472526) (.seq (.w4 146864055324443118 357968900550625530 128846998399164138 47501528747027094) (.w4 317996357110531394 170650202652748594 278485978227872502 0))))))))
def a2 : List (Nat × Nat) := [(2769,15033516110),(2474,71029705186218718496956494),(1493,72544330448622862361034830),(1764,579412158528043413290839425041),(1297,708130114626354430831218532356),(2221,837765197867335758),(2733,5756005715923194986524),(1123,569505012026678435344623976507),(1978,4572901382239440615286111344461957855648184217720316926526417581527002078509409008680310218809374)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147141695094988521 289711906056382598 46938488695629666 47078130900731186) (.w4 388376994389632850 324302856560782142 278456454504450030 25977205736276574)) (.seq (.w4 107464946092539906 289711906056383294 46938488695629666 47078130900731186) (.w4 388376994389632850 185113480577362286 44966278245980914 191477835040231510))) (.seq (.seq (.w4 136026568768426074 251717839368688014 165299515445815186 54820015887553022) (.w4 46938488588535102 158404873164490034 71522098680462 389502834168111950)) (.seq (.w4 373317705108499270 154178221609099307 110552396019728930 59894034075687058) (.w4 298015623893297378 90576425869978262 86062393659427226 25966373735826758)))) (.seq (.seq (.seq (.w4 282674438966018050 186277960831406590 322927121571582722 95914052205087274) (.w4 312659138710406462 249176618634379714 387099730903236946 317577447685564290)) (.seq (.w4 158264139962064938 387814022755848850 11939019440466750 131523076471858489) (.w4 179373173769437562 388370049426850130 47078130900731330 86062393659427226))) (.seq (.seq (.w4 355865547635754310 167271334748563006 317996357121544846 312656956869258046) (.w4 251720892916634110 387810990649052166 11938890595380018 233695018185723545)) (.seq (.w4 318842607689867110 388370053512374934 47078130900731330 86062393659427226) (.seq (.w4 37798823952713030 389502872756617218 162068759374267774 387810990649051566) (.w4 335353767681010502 268460992067997537 11898732611970734 282683132015094558)))))) (.seq (.seq (.seq (.seq (.w4 186273747750294014 322927121571582722 95914052205087274 312659138710406462) (.w4 249176614339281258 387810990649052166 11939019440466738 130819350456376909)) (.seq (.w4 110279635475830342 90576425869978262 86062410839821190 37798823952713030) (.w4 389775753503768578 344466889290615874 167130872137978262 15880025580579598))) (.seq (.seq (.w4 384709916820574497 47078130869152542 127550859993622354 388372609045177658) (.w4 235111678776247346 158264139962067774 15843827420435090 317297892498276690)) (.seq (.w4 47783171473609222 47078130905711946 389072091770070866 282680086847621550) (.w4 389784308933403318 122758758823045606 107181568266802498 11899492523649694)))) (.seq (.seq (.seq (.w4 344465862622784286 167130872137978262 389500703502042162 108305101763455814) (.w4 171212839335830338 289717974733103930 95914052205087274 312659138710406462)) (.seq (.w4 128810350563240718 136027264606084558 29203043877978450 171214836365333678) (.w4 317583825778314246 387807103699066922 47078130905721630 354167343337114154))) (.seq (.seq (.w4 373177337058502530 201046721490231991 388370049175064206 47078130870978070) (.w4 354167334746917262 2755241004307126 387814022896353282 105492468376906558)) (.seq (.w4 327429316570977874 58618837151457322 91551172885678894 47501528736793934) (.seq (.w4 168116073393620290 317996357088913282 162209664466103102 138239762297858830) (.w4 318137455481136218 91552809585414658 389784347481539918 47218976009560758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 11939354430211386 134765480437161837 102811980157489454 84664566743108430) (.w4 168256501462148946 40462365066597042 389502872756617218 388375976275159878)) (.seq (.w4 373176843136078334 298017951758582051 357545025877248814 354167317566523706) (.w4 388375976280664882 299672688006730238 359102668747115342 11903194924653282))) (.seq (.seq (.w4 389080638881731070 11938890535086918 245942173352273657 163049343194302702) (.w4 97466940628996626 13308710203231274 90566646121694510 83116398332021310)) (.seq (.w4 355859685004870966 50746698707174114 388375907445572926 46101747412962350) (.w4 71521953983294 312658344393384782 251712303197131510 373177324172415490)))) (.seq (.seq (.seq (.w4 258324087435206699 37799867855473794 387814022896353282 289743667178449726) (.w4 179376068577660033 168122781845626922 317996357121544882 11904204449196850)) (.seq (.w4 299706801618985003 357545025877248814 354167317566523706 389080621491628830) (.w4 138700168829638231 498721168368570 108300158253728574 289718747971790134))) (.seq (.seq (.w4 100700690143841326 47501528736269630 46938488877679938 162071070133257522) (.w4 389784360684432142 201008682089521846 351220123952942006 58618837151453694)) (.seq (.w4 47501528736269630 168116073393620290 317996357088913282 162209664466103102) (.seq (.w4 111789592752499470 201230816738484106 251717422530757809 317582983765754462) (.w4 317996357125997554 110279708809571122 282928251187439986 351072969914123286)))))) (.seq (.seq (.seq (.seq (.w4 162200666333979494 47359614463191822 389492371628435282 158405143564983026) (.w4 229443431483118226 105486495115706974 317583864459365410 54822201815147346)) (.seq (.w4 47359614463182466 312660225298999170 47078130863646570 388368537384855378) (.w4 317996357088914238 242251406211885838 496595069633030 29206273747652446))) (.seq (.seq (.w4 356143818706848618 229477480648615826 92959694668893738 95914026434499070) (.w4 168397513836532406 389078491036976254 312660225656040206 47078130863646570)) (.seq (.w4 373165813660591954 54405388308485719 351072883897995830 138280717944300390) (.seq (.w4 242707938432847494 58618892775392510 86062402249623002 158264448923010374) (.w4 168116034564723094 317996357088913282 389784360683252530 47218976009560758))))) (.seq (.seq (.seq (.w4 11904170058122554 339115346049608046 105486611115215766 23298189957995782) (.w4 52567180747018082 168116073107096878 317996357088913282 312660217064532786)) (.seq (.w4 47078130863646570 389632099798165330 261466457460905558 138285777415769605) (.w4 389639714747911814 388376934049846870 389784360684431234 108305177952101046))) (.seq (.seq (.w4 127584381062158714 201187587709275266 71522304590162 389502834168111950) (.w4 300412137143642482 158552632703258470 389494278593259394 300412137319924050)) (.seq (.w4 319273117827796826 47501528843490902 46938488877679938 162071070133257522) (.seq (.w4 389079646530775822 312660225656032238 342770380398362962 201047249603727194) (.w4 201196130228578978 201220865029647134 0 0))))))))
def a3 : List (Nat × Nat) := [(2221,102266259456078),(84,783705509261328414),(1429,225036408566450530756429113648084670601488388550902014387289153544)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168543950778074425 70452827460266 389502834168111950 201219787191954246) (.w4 110974728663269493 213431607575512626 229200335179418766 76923944551386350)) (.seq (.w4 387383336210860478 56658691176210302 158551588961322302 168397539597947574) (.w4 25966519724605546 389078491036976254 312660225656040206 373171590040980402))) (.seq (.seq (.w4 106336949204658546 296463770577867718 388367682872216706 355859869801850706) (.w4 389078491036975182 201184955079011086 201230812444557650 116323753938720337)) (.seq (.w4 355859869801851678 389078491036975182 201079049775164174 201188468263423217) (.w4 387807095005194206 105353905308642078 245909713311039826 235246111298750602)))) (.seq (.seq (.seq (.w4 317584156276369066 493472647023622 191474059707751634 109711978301292922) (.w4 46666329363125842 47078130879628586 168116073211438930 37788808047437698)) (.seq (.w4 387814022896353282 373174992006745070 141661617285136723 83671746271970454) (.w4 180076521998979690 170788212954564334 219909655196930802 63553801691927666))) (.seq (.seq (.w4 324339319591996450 109707709065401498 46515164044792326 84092197676320650) (.w4 83106923584359078 158410851472704822 71603704107694 312660217065710414)) (.seq (.w4 162059581029156222 377390940494703374 315152085135337842 226943604560953642) (.seq (.w4 141375615497738570 101546803269932982 298019433412231474 110128345211273222) (.w4 289567539088917438 251716580945363550 92679490912455690 318562678811462690)))))) (.seq (.seq (.seq (.seq (.w4 318146784330720366 318842607718048834 67910788203089754 58618836874102906) (.w4 47501528736269630 46938488877679938 158552632924374322 167412347114819986)) (.seq (.w4 25976926583198382 71668009468914 389494278593258318 162059581029163702) (.w4 185565743866391310 365612327677536622 345165822260873065 8665790270082006))) (.seq (.seq (.w4 126742399800771166 110136909573589886 326584651152430762 67910792431999618) (.w4 92256591239644610 46656347891893566 107453259520214314 110272768044500350)) (.seq (.w4 11904170091291946 109429060385836074 317996357121545818 158408351914726066) (.w4 385128151945253518 170513008717931330 251712303197131510 355866625671372034)))) (.seq (.seq (.seq (.w4 389080621491759254 30657105391855982 107318689373298917 321943234555744786) (.w4 170785876396674442 251712303197135682 162208972856691754 47220500478233102)) (.seq (.w4 46938488877679930 355859685291132210 334749779070231222 389080621703431454) (.w4 11904170091292822 240172648149264750 138422194177510350 101545441635011146))) (.seq (.seq (.w4 59894876063475018 127588276627245294 67910788109766502 86062410839821102) (.w4 83116398282343750 388375907445310774 40463181257708206 107464946092539906)) (.seq (.w4 282672755333868350 389784308933394770 373176606724525118 233703774566459878) (.seq (.w4 3589577009859534 388370053574492622 354167326156719554 389078491036975842) (.w4 49472420827827182 387807094829031266 377398967773113158 345165822264645995))))))) (.seq (.seq (.seq (.seq (.seq (.w4 341928713731640610 497784658529334 318147106447629062 59884452084646854) (.w4 248475340697576294 252698053844213798 110414403143800390 365567032916509542)) (.seq (.w4 51873616572387842 47078130913053198 354167334746917262 167271605331497362) (.w4 317996357125997618 312660216803437362 162059581029156222 185565743866391310))) (.seq (.seq (.w4 121221319448799598 3873525902809534 216108003452328694 211323140112690) (.w4 33848394740858890 248479837506574842 332636388887567346 47078130864694082)) (.seq (.w4 167412347114825554 317996357092059010 162059581029156222 389491705908505358) (.w4 185574230487540010 377399448609564822 352059781130606 259734889519978818)))) (.seq (.seq (.seq (.w4 255652952860990378 47078130869152406 389501858995578706 298715682250107718) (.w4 365571289279041370 138321155149336986 47219156353754349 307346878631576890)) (.seq (.w4 388369319282675205 317996357110530470 307303499494796082 387814044366209362) (.w4 237182073470391450 162766764504976310 317577198533151558 108307240722572114))) (.seq (.seq (.w4 251712865545289934 261286326271541262 23160433177733826 92256187579433338) (.w4 86062410839821102 83116398282343750 388375907445310774 167412342819983870)) (.seq (.w4 317996357110540162 11901695927200562 185574213541896886 389495218871675030) (.seq (.w4 272541755321592174 51306143923638018 258324607126277070 328132789228870642) (.w4 37789598382105410 49472420761239554 358252939673804642 47078130863639474)))))) (.seq (.seq (.seq (.seq (.w4 21321963690338130 295482104165378878 312648693592304414 355865895845178182) (.w4 185609080070941490 225535963306594141 100137997951896390 185573255560629010)) (.seq (.w4 319272817078895198 162208972742528418 86062410839821102 83116398282343750) (.w4 388375907445310774 317996357110534654 307312192245934898 387814044366209362))) (.seq (.seq (.w4 122767292704303254 46100544898539730 355866591609163610 389078491036976178) (.w4 312648693592304446 231981722794142534 141518620612952310 320390831642321250)) (.seq (.w4 162351651513501678 47219010101914398 70500070524218 312660217065710414) (.w4 162059581029156222 373176606914718478 70868400400607718 18226065360489846)))) (.seq (.seq (.seq (.w4 102249137655717882 345731460678880326 154321497184077966 51873616779480922) (.w4 354167326156720890 71603704107694 49481113841247054 11901695978053474)) (.seq (.w4 365577461148361398 138525094144321902 222576743837542658 318842607681735750) (.w4 47220500476662274 47359614463182138 46796647327147954 317996357448050514))) (.seq (.seq (.w4 282680786994277170 389784308933394770 373310407770056854 109571188438706662) (.w4 223148433955300286 317580333770934714 29210633174197074 222584260004085774)) (.seq (.w4 162200361225494826 47078130910169614 168397535303247698 71521976002434) (.seq (.w4 298761895909204814 298719552064393057 389080638864565934 11900944499026750) (.w4 369412617833746942 0 0 0))))))))
def a4 : List (Nat × Nat) := [(84,95667176423502),(2183,8301958173907783655562),(2597,95666773663822),(982,95666773557326),(2624,52593365022122443289509964)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 377391795170650369 13727697000507651 77064325759699918 138562849863305658) (.w4 109716144492971278 11893827787493210 388370053512372918 354167326156720010)) (.seq (.w4 389078491036976178 373177345648831246 221172829785926002 305897254036637382) (.w4 102810666026078510 70590581688050578 46515164044790118 354167326156720010))) (.seq (.seq (.w4 71603704107694 389502834168111950 154787441215744838 775282436153421) (.w4 249886439303744478 22310141331968006 101542675538972958 363324840735476806)) (.seq (.w4 344460141834733606 167130872137978262 328274673406248062 47783171324060522) (.w4 47078130910168394 46796647327147954 389781568890671614 47359614463185410)))) (.seq (.seq (.seq (.w4 355861824146188114 154752720517271942 317996357088914238 385377678067837710) (.w4 157840342433207314 344465862682810822 167130872137978262 389500703502041166)) (.seq (.w4 162350427666976846 100699126809168426 83116398282081598 319267938032485686) (.w4 162211850603798806 47359614463191822 388369821724256082 332635882210495443))) (.seq (.seq (.w4 385412916937171778 22588532597791794 49475538676944518 328274673406249938) (.w4 154749963337016178 46515163834290690 47078130910168514 86062428020214314)) (.seq (.w4 83116398282343750 388375907445310774 158410555407798782 389073886987751826) (.seq (.w4 389784360422157070 154787441027261110 61996669934831537 163051061143480762) (.w4 383589832156058130 69878235651844878 97744571603028494 107463880688338238)))))) (.seq (.seq (.seq (.seq (.w4 109285900623751998 373317576259471110 126459627756622355 69878235574900890) (.w4 71603591120190 106198321648444238 63273353305459562 84663376933489250)) (.seq (.w4 46515164044274502 373174991709742930 49478648517666571 276065420631675410) (.w4 209076364748856306 109284590382815834 84655753470219762 46666329502976594))) (.seq (.seq (.w4 78182601864840490 46938488588535102 42574175036572978 107464907437834242) (.w4 110411925012818758 154748275480528126 167271339051651474 373317576319773490)) (.seq (.w4 20477998405420287 237920059402262327 8937481297140986 162344547828701674) (.w4 91551172885678018 168543950635074894 146869110525203094 116326618821236534)))) (.seq (.seq (.seq (.w4 317996357088913282 344466889215777522 167130872137978262 388366471719758642) (.w4 59186523288086894 56655676004436414 389783282329126206 232151304042647630)) (.seq (.w4 70452827458794 389495721565954894 167271334748563006 44977462674264718) (.w4 361880105250138910 178107146348596174 23433043424387306 209070021019897478))) (.seq (.seq (.w4 388368649123205510 47218975744001930 168116073393620282 70452816848770) (.w4 106198321647264590 158264028198150838 389073891274461838 116366106951222526)) (.seq (.w4 296472897531744333 130827317345586694 44969177417455350 47219010400358702) (.seq (.w4 344465862904317242 167130872137978262 317996357110530470 389784360683252530) (.w4 154787441215736778 213569149345011605 272259976229618626 158264144170654614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 355859844030730646 112240009167412795 317295912357663494 113090880609522666) (.w4 101547339964424694 81005512342703162 111816087266730866 243969086857612534)) (.seq (.w4 47220500543508994 91973866388129082 47783171216180526 47359614463182154) (.w4 46796647327147954 168256613345339218 37788099706688178 389078491036976254))) (.seq (.seq (.w4 312660225656040206 363360398811270190 109710346349385985 313075527339250667) (.w4 116469606830773662 87751630359432006 111819334040356226 56648911535679574)) (.seq (.w4 86484623304886798 168397539493872942 13725330450089086 179370356366844786) (.w4 71522234076106 154752755131032398 387807099475929886 354167334746917262)))) (.seq (.seq (.seq (.w4 194686219647002990 15132679570130306 157559082122680826 385420098062584870) (.w4 387107655335355694 363317040993337498 67910792482325062 357545025877247938)) (.seq (.w4 354167317566523706 158410555407798782 6127181172904338 13725330450089246) (.w4 106191908912958710 317996357121548982 154752755131034382 328281580042267422))) (.seq (.seq (.w4 14006943063810930 100702627314078698 47783171216704830 47359614463182154) (.w4 46796647327147954 37792961639950162 387814022896353282 312651571297200958)) (.seq (.w4 105491600829419822 22736313752686974 5145274289949802 388370044869352214) (.seq (.w4 58618836833338678 355865547635492158 167271334748563006 317996357088907918) (.w4 108307206222058222 154742275354205198 389080621491759934 232151304042615167)))))) (.seq (.seq (.seq (.seq (.w4 355866591372447174 317996357088912958 328277598622657294 167271339051651474) (.w4 162624978047183666 105489621834992682 92265129825862030 355865547635492158)) (.seq (.w4 109708237642861550 71522129742914 162209664262153038 108307188942047818) (.w4 389495721382845454 373174992005180210 350937914538760451 106334502094179470))) (.seq (.seq (.w4 111816559437222990 49612642767146150 162352398897979446 357545661532800334) (.w4 388366527236868410 25966374023139838 389775753503768578 92680586328085242)) (.seq (.w4 312660165459511046 252697465422029742 389080673024410910 47220410503728194) (.w4 10109303225124154 157984941013008569 113928326286219062 23439897864634526)))) (.seq (.seq (.seq (.w4 168544994277133234 2754893286806186 167130597338713154 7119129526869006) (.w4 248473068631295206 71522248627782 167271227588027214 66744972184457622)) (.seq (.w4 162070108029650890 373317576119489026 162209247600355231 53130006386125582) (.w4 66500059104453539 76921380469671882 320954520433530278 199648009355470750))) (.seq (.seq (.w4 295908014691123466 56648911535942294 47219100329642510 96336681282503994) (.w4 357545008696855222 388366527236868410 70452827460094 110279717138408270)) (.seq (.w4 86070725955357742 170936487936853318 63264329402753874 328277903303451458) (.seq (.w4 389080673024410910 373306405049543438 272541531983685998 389080638618797726) (.w4 110944643837012798 388376934049980878 283608534 0))))))))
def a5 : List (Nat × Nat) := [(2221,11678072910),(1099,75874691842126),(1274,911161954689552708466576326702),(2332,648594221100408910),(50,837748704790159438),(2535,3089885193904328737304055881868421122607991394053590712457),(2102,5313283858701639467025),(1936,219168265624509277858242329812744498528272),(2163,735077707558408774145381016259036677603344)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 231979858466644429 272547438459551990 113091907113396126 47078130879634090) (.w4 46657421679592798 46938488877679914 4297632479905074 110277526605071486)) (.seq (.w4 47359614463189882 63264329410881362 31033267161080642 111826652692938898) (.w4 389777424050758482 388376934049841354 46101545682936026 389079646745858350))) (.seq (.seq (.w4 105490711573932398 47220191251868474 389783334154732858 317996357121545798) (.w4 46099239151018834 389080621491753262 179483448478466654 112246198044007842)) (.seq (.w4 261001226339420106 111394372749695750 162068248114046718 167130601555045150) (.w4 38773970473652882 312651571297191098 317996357121545798 328277903303451474)))) (.seq (.seq (.seq (.w4 162211841795622174 373165667632360206 112241370561422163 76916282299320162) (.w4 232853573996713382 10766635051327698 317574149002561286 252701743207613374)) (.seq (.w4 67917690399430214 168543950634550590 168116038859821462 11047976919175858) (.w4 389078491036976178 46101068805122830 373176843137650990 73676756025910387))) (.seq (.seq (.w4 317295972686044210 62851140664107842 47783171216180526 389502872791876938) (.w4 51873599604332278 70449921250886974 373167312533660786 92677566893431099)) (.seq (.w4 8662435906656570 127156473416322318 355856811989864014 389078491036975226) (.seq (.w4 206818685056255358 47219010399841094 328272341549778234 373177336716010166) (.w4 233135984368003558 231868287053139254 164737724926339230 251716924363582202)))))) (.seq (.seq (.seq (.seq (.w4 317579148359043502 162352399101265670 78182241072646026 83106923584359214) (.w4 344465811078448438 167130872137978262 282672755145378798 328280407234122238)) (.seq (.w4 7671600078859078 179370347879792774 71522234076106 389495721701090126) (.w4 373176967691315074 222726432040852695 132229946379282294 317585955934113882))) (.seq (.seq (.w4 259734374183150894 73396797264691418 357545197676332366 388366527236868410) (.w4 158264139962066818 46091658588525202 206818685056255358 47078130864696134)) (.seq (.w4 13731923191474002 37797556992152554 389080621636845570 377398963493343534) (.w4 109426633804126523 22600180500470950 227224461076922950 344465862647285642)))) (.seq (.seq (.seq (.w4 167130872137978262 107462776837964850 51868075959454782 70449921250886974) (.w4 387812167486087862 46103379761638194 227267247790297390 317576970768689593)) (.seq (.w4 67912772591488006 354167326156720302 70440622705544174 387812167486087862) (.w4 46103379761638194 227267247790297390 100702623165392197 47783171216704830))) (.seq (.seq (.w4 47359614463182154 232009457544832850 134756379387697598 179370347790274066) (.w4 317996357121540218 206822365626043338 70440549632378306 46103401179194666)) (.seq (.w4 227232488619970862 83116398601249462 388375907445310774 377398963491770878) (.seq (.w4 117586435877409771 70499854257718 388375314888860494 300692719893027146) (.w4 252697465615092298 389495721382843370 162347627101236018 387803658995048290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51871306034513874 389783282329126206 340630127491885422 43567587764803770) (.w4 23433777620913410 300692720141672658 92676982591002954 33997795031842830)) (.seq (.w4 252701743207613378 387103935883187782 70449328713172734 46101545493667682) (.w4 51863836931854638 83116398282081598 388375907445310774 167130601555038718))) (.seq (.seq (.w4 355859878391517842 71603582468218 389502834168111950 377398963421784902) (.w4 238490632770982579 387807095168772538 78181807295900446 107463880688338238)) (.seq (.w4 312651571297200958 389215937650469230 162350376122389250 47078130905721614) (.w4 354167343337114154 210231762450328390 375844176713944709 78181747464802814)))) (.seq (.seq (.seq (.w4 107463880688338238 387804977762085694 373174991839758086 134763225565530287) (.w4 348397471564369278 354731225406188346 13584356835267162 233413397384203214)) (.seq (.w4 388370045134250266 47078130900731842 354167317566523706 355859869800796854) (.w4 317996357090345038 389784360683252530 105206411765156810 323910891124271470))) (.seq (.seq (.w4 47220500500909162 47641098034939194 357545034467445134 354167317566523706) (.w4 312660165314685726 323916423331943090 100699479276589346 47783171216704830)) (.seq (.w4 47359614463182154 46796647327147954 387807095179650898 168401946450012978) (.seq (.w4 348398235968251571 162061604053788338 389784347798874894 217795752617284274) (.w4 200481129955265990 105483509902416882 317579577962204166 109715500296765838)))))) (.seq (.seq (.seq (.seq (.w4 47219156429244590 168116073393620282 167271334748563006 232151626005680782) (.w4 389502881197401986 387811853641777230 389396838655404850 373596757756814145)) (.seq (.w4 387103188454942686 47078130887502650 46796647327147954 387807095179650898) (.w4 168401946450012978 171219032453065531 162350376122391442 47220354725128974))) (.seq (.seq (.w4 47641098034939194 248376024207927122 162063708563902541 168404300090780430) (.w4 141373927573721167 229197186830635298 15277643300799874 236228443305224886)) (.seq (.w4 146860048219964038 251716580719919118 157844671762074186 67917690456578502) (.w4 354167326156720890 158264139962066818 40462111809671826 387814022896353282)))) (.seq (.seq (.seq (.w4 168401946450012990 113476685956328250 196543353821271482 198794938891048222) (.w4 47641097968615566 47218975744001930 46938488877679930 355859685291132210)) (.seq (.w4 312651571295364670 158407656130284786 389073886987751826 389502851091726982) (.w4 77904484600752494 198795101814729518 111819179358882934 45537427470355698))) (.seq (.seq (.w4 67917690309905454 37798823952450878 387814022896353282 389355400754572094) (.w4 323316281094252910 165723102095280570 388370053512366690 168401946450011986)) (.seq (.w4 111862507337353802 162063214642663045 168404300090780430 182328828811323359) (.seq (.w4 106327587014125438 162349791923476942 47218975744011038 47641098034939194) (.w4 168116038861006674 317996357088913282 106198321647266610 167454317678888702))))))))
def a6 : List (Nat × Nat) := [(2750,77078097811939503637913738),(1196,9262047310),(1493,1053918187563647054),(2766,648594221100023838),(1043,837745404510060602),(1649,837748704789774366),(2551,711644614943686686),(1189,37388330620421955495143966485332475933)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 373170589458443077 87751630218891927 359096810760504706 47078130869152526) (.w4 232151626333497170 323347803814996334 13724746317112930 45537427470355698)) (.seq (.w4 389357346239482926 354177741559632386 389078491036976178 312660225656040206) (.w4 389396838655398578 77907346239590689 388376934094673630 354167326156720010))) (.seq (.seq (.w4 168401946450012978 134445772857485678 171219032460045102 261563957445993434) (.w4 106327587013990110 22593802370493110 157837344725871266 388370053724180558)) (.seq (.w4 91551172885678758 158551588961846606 2755241004307126 387814022896353282) (.w4 168401946450012990 318991457133112122 47220500543507702 47641098034939194)))) (.seq (.seq (.seq (.w4 357545034467445134 354167317566523706 312660225654460926 116788783081917682) (.w4 235102208627252117 220054931330925122 235105373810395302 222579582694526070)) (.seq (.w4 113929838053229838 158544128776146162 47078130879638302 355859869801850706) (.w4 167271334748563006 317996357088907918 312660217064532786 373317576330908338))) (.seq (.seq (.w4 305757663236493723 223713978132925334 389631988124947398 47078130879638302) (.w4 355859869801850706 389078491036975182 168404300091829006 312653168720685882)) (.seq (.w4 13725329640237422 345723029867927734 116604571864467898 158552671351413210) (.seq (.w4 388370053512375098 355859869801850706 389078491036975182 312660225656040206) (.w4 168157502665986738 384713606185032597 158406457869405218 70555906675346)))))) (.seq (.seq (.seq (.seq (.w4 168404291501499214 206824697812813182 51873599604331178 312659138710406462) (.w4 252561026215291246 332643024595258342 210199051907181238 355866591273747074)) (.seq (.w4 167271334748563006 168404291501494926 389777604531136478 47078130864696078) (.w4 210238011627743058 202735725772478629 320394550867460762 154322519448947282))) (.seq (.seq (.w4 146865309608782586 95914670970312534 46796647327147954 71161179482910) (.w4 106198321648444238 282672755140137650 387814044267647486 354167326156719554)) (.seq (.w4 373315729288923090 231981525215947118 189788091611545846 13725626822236606) (.w4 45531418811114198 67917690418171530 389078491036975226 282672755199519550)))) (.seq (.seq (.seq (.w4 387814044267647486 354167326156719554 109714413599393746 377398967773112286) (.w4 121394877786531503 326592356228598006 47078130900740894 168401946449750834)) (.seq (.w4 348400598235029346 387807099475927922 354167334746917262 231868715705149926) (.w4 236091854863008266 225541791663983430 147150190229389890 47078130864696094))) (.seq (.seq (.w4 317996357110540114 49474366185351986 389784308933402466 359101242965034962) (.w4 373176082928435418 200487356768299494 202882763978906610 109715732212026438)) (.seq (.w4 227370270921235443 13722354064234942 147282470925048818 7680159668578438) (.seq (.w4 90566156813799938 47501528736269630 158410555406222658 25971167031005586) (.w4 389078491036976178 282672755405425646 70451008194941438 348406611323851434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134590191136614766 319271623271711110 299710632689600182 162345643124919822) (.w4 86062402249632542 37798823952713030 389502872756617218 282672755140137650)) (.seq (.w4 70451008194941438 373176409274389162 313778097111673318 326590487948109958) (.w4 162064348442864414 373176967691971342 119000626787689539 132225711646643474))) (.seq (.seq (.w4 388365333411205206 47078130864686986 158410555407804242 4297593824285074) (.w4 389777419918181758 348405193850030034 326582731357749638 387814022896353282)) (.seq (.w4 389501957734601394 235148675972147566 231872139716928249 134625558848800438) (.w4 388370049423576590 47219010081981742 49472506694272314 70451007984705378)))) (.seq (.seq (.seq (.w4 13725274807669418 80335258196150 168404239961891662 235113860954000430) (.w4 332679755402258802 108298113974737833 360082656016272814 93107424292179350)) (.seq (.w4 222576756812227822 67917690397852942 83106923584358742 158270113984349494) (.w4 355859844030730646 389502872756617218 162067844329050802 168113079834585870))) (.seq (.seq (.w4 348406611134849718 355901440981018990 238061166178406325 222576756718639550) (.w4 126598097394271502 188097575470967546 359095049790105474 168112439784703954)) (.seq (.w4 389502894226477746 389078491036975226 67907420904302514 47078117975459126) (.seq (.w4 388376934049851218 389115488232876398 63685781580229049 304066266615186742) (.w4 84656436276300782 388376972708745386 373177285307476630 211432597781817830)))))) (.seq (.seq (.seq (.seq (.w4 106046099237176542 108016707432950202 359384070991185222 197671972472169610) (.w4 304068293837658058 8940041133820910 101826156334487654 389073869791891630)) (.seq (.w4 387807095175195422 382922914191059430 188528832951560149 150239852328717346) (.w4 387807095175188650 389073870013801146 288834265011136878 307447247392801578))) (.seq (.seq (.w4 12315357187877362 312793124466393726 106329326444681082 8941260872034946) (.w4 101826156354672742 389073869791891630 387807095175195422 359912627976481254)) (.seq (.w4 389073869791898150 387807095175195422 83393552806357543 101835257423800870) (.seq (.w4 304067928555850086 388376972708745386 373177285307476630 109294381948578162) (.w4 388506521800744122 46091954793941934 162071069943208038 389073870009346830))))) (.seq (.seq (.seq (.w4 100418321090980326 304066172049759594 145171339959274478 63132469600524390) (.w4 162064301062292890 373177324172946190 352059415441811826 47509607594134342)) (.seq (.w4 362199563796284934 20345846495386234 383584605299740702 150663653920540418) (.w4 166574669791957502 322124319221558066 314489061116152325 119701823074274118))) (.seq (.seq (.w4 70161694558585350 81006156479931330 46103383820928410 145171339869621310) (.w4 14007977974237658 162071069943208038 389073870009346830 109571600773392750)) (.seq (.w4 202460908072149286 222026198352642 2889986957574146 162346897169645646) (.seq (.w4 20336839895747474 87611927728816526 150103237943298874 83531034534947478) (.w4 388369692674295570 278106622 0 0))))))))
def a7 : List (Nat × Nat) := [(2764,1130574),(2259,150218331331600601161367630),(2720,77075883837815103175639069),(2697,1148557009375412302),(1534,77077212192550039973380125),(1694,5172638441742230673640933030215709),(2760,460551780389674291149725212689),(2121,1563321319840831569613086446776045650324106853347859226653)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 389073869930179341 90430026668026222 352761076843087158 83536811212343626) (.w4 93107127974957658 150101124892658106 383591876837053054 373176967690129918)) (.seq (.w4 240172794427713906 46658130322457082 106050286944723690 259455059531860998) (.w4 155032632227599246 352219719074542 3025858147319822 304063427346235482))) (.seq (.seq (.w4 20336839895747566 22450303096521102 362197532181471930 166567398191337990) (.w4 162070924136229682 373317705164860174 77758886272084655 108300733677642582)) (.seq (.w4 176140884616748490 155022719248571346 240872213467824138 304064136037466858) (.w4 219761860895247342 150521417499872442 387807095175188650 389073870013801146)))) (.seq (.seq (.seq (.w4 26294243252709746 338977216584682225 18089356556570306 225543561187099130) (.w4 322785082571948778 89867077565753230 314771124599196662 312789753195079734)) (.seq (.w4 20336839897846278 14006728138754522 101122559107209318 389073869791891638) (.w4 387807095175195422 26505565311281518 3308012021415954 309835459851784154))) (.seq (.seq (.w4 202874513310551030 314770506230990786 328421982226023742 379782584386921454) (.w4 384427690054190490 8946109884469766 114637390869892698 150521829811620438)) (.seq (.w4 388376972708745386 373177285307476630 187959186327841138 46658130351161850) (.seq (.w4 108302086758408938 225537200482616614 202451682449892718 211121265246558) (.w4 2885215150866434 8940041098690638 87611927635100226 219771133652568890)))))) (.seq (.seq (.seq (.seq (.w4 150523698378121970 388376972708745386 373177285307476630 98730355796191718) (.w4 139970551393356586 314341769430765530 171207955953817866 202874908714667338)) (.seq (.w4 176139170857290234 22456741503116018 8940109869294266 109708817183081026) (.w4 87612584956723598 166567398191336250 162070924136229682 298621283220269838))) (.seq (.seq (.w4 11193503149003609 358017924399958 3448160917979158 381193691391264414) (.w4 175714042300934030 96477680796768866 46655918429375030 161779398870770494)) (.seq (.w4 80996565896072898 106188361303927338 93100522522222886 109705299884052662) (.w4 162344637827979258 145179998712826770 383584605299736830 387807094958263482)))) (.seq (.seq (.seq (.w4 377399448617036574 150490151472671086 150664066518559270 215964890992937990) (.w4 145182425311680614 162071091433384734 385555942827207438 155022379933177734)) (.seq (.w4 1486366040981506 8940041289932406 4856132788617794 388369679903818126) (.w4 166574523763069438 356954078413269810 162064262358049870 387804990645670402))) (.seq (.seq (.w4 211926861559170818 221283346092341 105201356300156930 150521417617834562) (.w4 388376972708745386 333524497963362966 361353352010213825 203298589915679050)) (.seq (.w4 47219985061324038 318287517507454254 282533748501321606 150522117579540922) (.seq (.w4 382876764781879658 108308417513066458 105342699704881590 304068297976780794) (.w4 219761860895248414 166566316076634282 388376934049852210 216008253001640422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69597469273170745 264948026350966258 311244900484057046 304068297939167982) (.w4 145171339959274478 150239852328720486 388376972708745386 373177285307476630)) (.seq (.w4 98729909020371314 364442275355625994 150099205026949110 383591876837053054) (.w4 359982699307799038 83397727340013541 69599281554728950 304067928555850086))) (.seq (.seq (.w4 388376972708745386 373177285307476630 372473626770647410 12322714435654310) (.w4 87609088649271998 375984793632965362 14012264273619674 215965045304264634)) (.seq (.w4 219764798563222082 145174217846624426 162071091433384734 210866533980908302) (.w4 320249587201935698 150099114840361634 383591876837053054 377398963491770878)))) (.seq (.seq (.seq (.w4 136728624051554979 101833483517239178 84656436276306370 150099209382988450) (.w4 383591876837053054 373317576329466366 66365068304615763 77618586762417814)) (.seq (.w4 180925345003015874 59190024586203314 162349349336712686 87756530681061826) (.w4 150101116287388242 83954509856189078 387807095179651650 373317576330646142))) (.seq (.seq (.w4 383160876584572567 87759103344187242 166567398129994322 162070924136229682) (.w4 210941703420848910 102811954502766769 90709582927697998 356278410136588854)) (.seq (.w4 197672238707450774 203440212037142486 110268447333884466 92960390549410310) (.seq (.w4 87754408956332390 380627099345289862 388369679903821854 166574523763069438) (.w4 373317705164860210 211179146373797527 203440632980645878 150240105724054178)))))) (.seq (.seq (.seq (.seq (.w4 150108147151741378 383591876837053054 373317576329466366 139973806795822743) (.w4 56507894953481826 90426613008369970 53416583522361794 380628482239564250)) (.seq (.w4 388376972708745386 373177285307476630 98729131651213682 77623049359656518) (.w4 180929326437699546 119700010835447986 87753103410135306 88746602196828558))) (.seq (.seq (.w4 46092212733152858 110274528736912058 388376972708745386 373177285307476630) (.w4 325320778703940070 258186249171831750 104498656943479478 42714787676495214)) (.seq (.w4 158963819909816110 211121365258594 26397318112280578 59187095346938598) (.w4 22455804983313902 304066524166169274 14006728372849086 219762994687708222)))) (.seq (.seq (.seq (.w4 387807095179645098 373177323966376598 380034579823143398 59181653954339258) (.w4 166567398334334446 162070924136229682 3140681224235790 197531269011539006)) (.seq (.w4 303785813550105218 14014995930747406 150103237965316678 215967884505983638) (.w4 389073869758861342 303828905310491134 53411416800701013 166567398132883906))) (.seq (.seq (.w4 162070924136229682 381374801819151118 42714787676495213 497359385592762) (.w4 159949227110236166 25966863342576182 8233832595008214 106195706006146650)) (.seq (.w4 14006728372854206 46095957714209854 203447745490786406 389073869758863354) (.seq (.w4 377399427348238846 244672138549960127 170227603542836458 181631158555190654) (.w4 274508473219753158 22730511073346570 150103237935442650 249074767817943702))))))))
def a8 : List (Nat × Nat) := [(2557,139104395935822),(494,837739357196107805),(1534,102264245698589),(680,273244814540878),(596,1148504224159088657),(1445,837731108576788497),(1903,1148520169225560142),(1769,345761116469356380357703742542584694038545)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 388376934049848229 249081687333999230 208084648194936793 50464313400302442) (.w4 53417476902815490 8233428804504906 22740883604048822 20478711406989498)) (.seq (.w4 145173998729235346 215967884269529666 114642390338574438 387807095180300926) (.w4 373317705164860190 199364404329881023 46938978250983946 56367088560178478))) (.seq (.seq (.w4 53411683067037266 101122262734408126 388369692941291690 389073870013272574) (.w4 2753770903939438 265228526326710306 129267634664439850 162071069943208038)) (.seq (.w4 389073870009346830 1524316453284326 96907740391082725 96944333297224298) (.w4 307866277376231309 18089038722442658 150103238205571578 383591859445771038)))) (.seq (.seq (.seq (.w4 373177323870032510 96482872547322226 356990352441148718 60317260212540970) (.w4 106894711865150794 162205983526159654 314762478845365230 383591898104664234)) (.seq (.w4 387807094969149494 199364338664319774 46655969982612798 104500791578789222) (.w4 292390406500328030 304066524266175870 150099617337510486 9362988043283094))) (.seq (.seq (.w4 166574669785272506 33577725906070322 212195009298434 3448092122873938) (.w4 35723526123629030 100566648795502381 47500334734969382 309132914773789422)) (.seq (.w4 197526153724104882 493386605865014 107739510360047706 77901041007268358) (.seq (.w4 22588618276801338 136728396365237850 267898406855573546 219767796455123522) (.w4 114637275249971370 388376934049845886 96868605768444722 383584605189245254)))))) (.seq (.seq (.seq (.seq (.w4 387807095179645110 373177323870032510 100281832333544131 166567415588262058) (.w4 162064172423260978 383266426763291406 177965107569037814 46656541199633134)) (.seq (.w4 314765584238578466 63126791604217910 101120171000008494 87759103417585850) (.w4 150103238111854990 77901041032309398 387807095067447478 166574669631924802))) (.seq (.seq (.w4 373176843126385458 325598659707699467 83671724826364826 58338311302620006) (.w4 56366822271158542 59189685390476882 73704145487342 312798652450537514)) (.seq (.w4 304069814056980994 93098275978021870 380632712867416230 45533007762885698) (.w4 114637275082195210 162071069943208038 389073870009346830 385737659667130738)))) (.seq (.seq (.seq (.w4 59181653902039073 150099209340126702 162070924136223358 373177323870038798) (.w4 39906227239028207 267479381465830206 159249310892366646 311382867692290798)) (.seq (.w4 33567087161846498 774071218668338 3448165104287746 22729531907965006) (.w4 203436325075357726 385692716898255082 215973291869802678 388369679903820986))) (.seq (.seq (.w4 166574523763069438 271275160890878770 313220259108292274 356982780413416182) (.w4 109285209099540562 87759103417455194 63123140878467470 219763218127323370)) (.seq (.w4 387807095179645098 373177323966376598 161787811633277298 83678815681061102) (.seq (.w4 98448856143827906 47219491132082510 162350406182044974 383584605176799682) (.w4 162063811381234262 166574669785279246 377398963492947714 311949372956846450))))))) (.seq (.seq (.seq (.seq (.seq (.w4 313355670921092638 70160586496347842 219063121201537746 83397727462558026) (.w4 107744105970207750 53413821765984914 9360432756754178 267898402638596262)) (.seq (.w4 380627215358558606 219770867478894586 166566316076634282 388376934049852210) (.w4 216008253001640422 162343242234276385 150101129188280914 383591876837053054))) (.seq (.seq (.w4 379404472700834302 208931443699163993 233844517728488066 142786774061224114) (.w4 73537873865156354 46939605464057566 189927059551488306 187262453239188002)) (.seq (.w4 326164337070509054 96337755138755626 309695598645684182 359384311509091630) (.w4 12315357365610550 88737441032241154 101832229528603570 162204540293679462)))) (.seq (.seq (.seq (.w4 63405505109889542 21322002318956538 219771133643919546 166566316076634282) (.w4 388376934049852210 283702984904485230 267228654190532241 256494079005365289)) (.seq (.w4 104507027733815982 356983982945937618 83530527903392410 304068293695441954) (.w4 129269837730352098 150666071931560486 283657814630796278 219761861088575862))) (.seq (.seq (.w4 166566316076634282 389080638881731070 267236694471944562 164037645293397901) (.w4 383591898104664234 387807094969149494 18370830576495390 207523987253960110)) (.seq (.w4 47219216284977966 142786336179168062 229897395280217602 307593508329168706) (.seq (.w4 13167611769980190 8943421237568186 150103237942250682 387807094958271126) (.w4 377399448617036574 352346075483905919 150240105724053462 388376972708745386)))))) (.seq (.seq (.seq (.seq (.w4 373177285307476630 87052704954690022 311664617595537874 92678498768462818) (.w4 150101485729679686 162070924136223358 80302610602863374 263813471268874606)) (.seq (.w4 42440489656321138 34974071395784978 161078958167622738 211129855316706) (.w4 3448165341142078 110274026437804114 312089325375258878 14006728115429826))) (.seq (.seq (.w4 283667160273718458 150103238123524282 383591859445771038 248237137849815678) (.w4 312226889010846917 142784016773349894 388649672933576882 175721627021940358)) (.seq (.w4 107458026681995758 8940041057668066 129269833432105566 14006560797827750) (.w4 219772340560399546 248193848869327018 318279253781317966 323213329350723522)))) (.seq (.seq (.seq (.w4 387807094958268286 215973549473475358 388693151213627878 72974473197717353) (.w4 91693001320240946 304074216596902650 142783136518571786 166574669791957502)) (.seq (.w4 73018964832627506 17673002363457417 70160268736398670 162205158866625330) (.w4 63413944577235046 47219559945676854 387807094950929214 106901995998096158))) (.seq (.seq (.w4 71850758156953966 61856370269038458 91696308453707458 356286634843247354) (.w4 150103238021941650 162351745975265942 318279253754316674 142787869279193026)) (.seq (.w4 166574669791957502 242950317635218226 156575306985178306 23012806577423054) (.seq (.w4 107464933012479826 21322002314234850 304072867802056938 46095025700277138) (.w4 383584605299746590 162063815867835362 389073870013803278 388693151217555450))))))))
def a9 : List (Nat × Nat) := [(10,5829522434454586621969),(712,19849836164874790486094),(1534,12483428430),(1886,77077655063051890507071566),(2015,6420115525274887110685),(2503,1148520721061642318),(2296,1148547110146531406),(1763,5313229815506245632029),(612,4746655841446108498905302668091446),(518,4787228088293647552034846565408822),(2761,71334666786266882635317277)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 265548329642302841 18231880678313665 101544625576675370 317297883923810862) (.w4 106892753206323086 150103238170712454 304072867802065558 362199799874653074)) (.seq (.w4 90294950893130246 80298839858939182 266673748823188450 356282550358709121) (.w4 497372345860186 292954486124911814 163609462912647918 265510959443019070))) (.seq (.seq (.w4 46101391059913718 80294682362315150 150668137889866406 63411517877981702) (.w4 21325227745023994 162071069943208038 389073870009346830 283702984900553190)) (.seq (.w4 21322440646661241 110420265687914598 387807095179649674 352383003786809982) (.w4 76776889251598217 304066266520951286 92959046146132974 389073869791889766)))) (.seq (.seq (.seq (.w4 387807095175195422 73226253913106798 61574788096263494 221422545422850694) (.w4 150380349269150570 219771056338440074 150099114840360714 383591876837053054)) (.seq (.w4 373317576329466366 142780615257924211 357835958487163506 165298729223530282) (.w4 136735994147574274 92960373183422914 389073869791889766 387807095175195422))) (.seq (.seq (.w4 150352291612404078 240175660096881150 84663067799659406 369088648213236306) (.w4 106327599814353110 312089325716308634 110418053968105262 162340965568159614)) (.seq (.w4 150103238205574034 162064301041724054 215963611125721870 373317705164860210) (.seq (.w4 215118674785247103 304065798220620806 166567398132877066 387807095175195422) (.w4 373177323861379210 33425292325267826 142784055523738354 52428367537309690)))))) (.seq (.seq (.seq (.seq (.w4 291820885273152418 47219031565994106 265511174125061422 8237315704300514) (.w4 46102280007385130 212025976235295118 114637390956929474 383584605176792842)) (.seq (.w4 53834436856713726 166574669694970434 373317576330647546 92959694810417491) (.w4 388376972708745386 373177285307476630 107734549685118775 353185312159507162))) (.seq (.seq (.w4 103937257312166758 46939141530126682 325175416440948014 56789313918142022) (.w4 1480958465873890 212024206781645174 114637390956929474 87753189297555210)) (.seq (.w4 383584605359254082 388367661204841098 389073870013272574 212067599036655986) (.w4 67631048314790905 92959694766278614 150099209302122946 383591876837053054)))) (.seq (.seq (.seq (.w4 373167797934952958 159535491838224754 311106422361234454 129267634388144314) (.w4 14006560797827750 212025198769410222 219768178958346818 166566316076634282)) (.seq (.w4 388376934049852210 72136867375982962 76492566592292974 68470246303401874) (.w4 240597421538609506 92677369201629538 63405504928483654 139965075065997758))) (.seq (.seq (.w4 311100469626077786 380624582494060942 129268098273189758 304069814087262886) (.w4 83954509663508474 388376805189687398 387807095180300926 56834278225815922)) (.seq (.w4 75099798579937 283659674126983306 23436290069701258 212025199058685530) (.seq (.w4 150662661908799938 388369679903820114 166574523763069438 293622530772118322) (.w4 132928398210443910 304069216975523146 388369679903820782 166574523763069438))))))) (.seq (.seq (.seq (.seq (.seq (.w4 192505092446300978 83247656801868177 342346257603692662 192462872644487162) (.w4 362196870816140254 387662058197681742 23432837048238478 136735994147569898)) (.seq (.w4 83954509856184202 283668023590847994 219770867440751110 166566316076634282) (.w4 107042712217653758 373177324012373770 83397726376536434 95774990044698482))) (.seq (.seq (.w4 87611927905241446 388376972708745386 373177285307476630 61152621686401394) (.w4 68048763967702882 99020039409305834 304066429616068586 87611927681108974)) (.seq (.w4 150237696369690766 219770244713613670 166566316076634282 388376934049852210) (.w4 354559492408027502 287743505184000922 50597775212880726 387944310534899050)))) (.seq (.seq (.seq (.w4 107462351927448770 77056448578389770 45532075746859002 84658184323928250) (.w4 150103238186569910 383591859445771038 373317576330646142 159535491883968998)) (.seq (.w4 104222314478902294 150660870813057422 150521327358777322 388369679903825790) (.w4 166574523763069438 72277961565252402 314620508772960266 60877942404745954))) (.seq (.seq (.w4 99151435344709098 82829219704014738 84515003131037006 83675122272373086) (.w4 83530665285323766 162345642921626658 87611927681108974 312094037074708622)) (.seq (.w4 104222701037618590 150103237930716078 389073869758868118 373318040185934334) (.seq (.w4 340622873292122478 160799729637327982 159245612844260182 43700164840456942) (.w4 774071474783322 159953041074487298 2744486252585078 45529005021536350)))))) (.seq (.seq (.seq (.seq (.w4 283661001326530734 50604651274109594 150662661908799938 150103237930719210) (.w4 389073869758868118 377399427348238846 190492246284151154 72973811680348034)) (.seq (.w4 45531418710582102 283661001326530734 50604651274109594 150662661908799938) (.w4 388369679903823850 166574523763069438 73018964832627506 75648974908491901))) (.seq (.seq (.w4 83388626240997706 93099783529498650 107737513082685882 139963859747938422) (.w4 23436290376008278 304064887923084890 150660870803363834 150521327358777322)) (.seq (.w4 383584605299744638 162071091433384734 373176843126385422 267762355371804699) (.w4 132931146989505370 79732144584065518 246220878105610266 87611927681115502)))) (.seq (.seq (.seq (.w4 45532075746855054 283661001326530734 50604651274109594 150662661908799938) (.w4 388369679903823850 166574523763069438 292385419946175282 132901663395096942)) (.seq (.w4 102247926471400898 47219491291596646 107462785723467054 77056448578389770) (.w4 107737513019247534 492926979350646 26669777703863022 108579850735394030))) (.seq (.seq (.w4 386258883806173166 150521327358772494 150660196503199614 383584605299742698) (.w4 337137445776720066 304064887923084890 166574669527848954 373177285307476786)) (.seq (.w4 100418754763532658 83397156033333666 155028921266937070 70577409823138) (.seq (.w4 292385420169642722 45531251186797754 283661001326530734 50604651274109594) (.w4 150662661908799938 388369679903823850 292429022724821502 0))))))))
def a10 : List (Nat × Nat) := [(1763,3568447300524478881192391423396926454785097760),(2204,53174008473999456950496167366190546973),(2015,9664700494),(601,16980516942),(1530,17113940046),(359,11678122062),(2071,648576625826971680),(2077,428370780050793876813850705949)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 377399448617033845 293200296832084338 160088895412966022 107037064246001742) (.w4 84658184165720462 150660196660613302 312089325363075050 114633864971879838)) (.seq (.w4 387807094957742182 292393747847391894 389075377340754718 38210572948973938) (.w4 150378781842539246 119701290759684610 195001447407231214 56367234636256194))) (.seq (.seq (.w4 63405517862799234 45529004913789526 283661001326530734 8239716656546458) (.w4 304064887923084890 150103238029151122 53843795590451710 166574669703096898)) (.seq (.w4 373317576330647546 97322062769720507 324059296412014674 107738045630318706) (.w4 292393747847386770 93100522235954590 107032795041173686 166567398334339066)))) (.seq (.seq (.seq (.w4 162070924136229682 216008253001640718 264943185978136437 91129351262119726) (.w4 356286635074458826 197670395957417930 71426858903479118 162345277760277074)) (.seq (.w4 215970302423146946 219766018344553390 387807095179645098 377399448617036438) (.w4 201718545694402926 150382363646560506 379924906634717470 380910610116576654))) (.seq (.seq (.w4 311244174582939894 304066709009794334 105207863436184478 312789473765032514) (.w4 162071069943208038 389073870009346830 377390871571403506 387947483440851314)) (.seq (.w4 308432397029018426 356983935740873146 165299515193239338 282677952236294658) (.seq (.w4 162070923914319866 166574669722102542 108062599437036338 150385310162561593) (.w4 90292365464768194 22450822984041914 219762994959942010 129268910272483498)))))) (.seq (.seq (.seq (.seq (.w4 387807094973082398 373317705179666426 54255734306284267 46664190539538678) (.w4 119698760789730026 7670457396170330 110278020816112566 215970302420525506)) (.seq (.w4 219771133652566594 387807095179645098 108027895904938646 87233451156515302) (.w4 139966067148393801 150381268651023014 46373790629432046 100284735690573102))) (.seq (.seq (.w4 171071641928138970 202884327577947738 107457670215967474 20339777756536674) (.w4 219771133644046974 87614040846575670 166567398132355254 162070924136229682)) (.seq (.w4 314806094381132558 150379438771086753 17672164867903370 303644461997564618) (.w4 129270602293773710 230042938935681054 11048685283771442 45538161736351746)))) (.seq (.seq (.seq (.w4 150527976121371714 107462351736736174 20343157957921694 219771133644046974) (.w4 387807095179645098 373177323966376598 51266927942248934 86625893417690022)) (.seq (.w4 108299153267169950 48767320059880278 50034885380080942 7670457376247114) (.w4 311251154037967798 163612301724422326 22454168580983370 282674438953050810))) (.seq (.seq (.w4 219766018344556538 387807095179645098 373177323966376598 150630837421418982) (.w4 92959694777685618 150105157912692666 383591876837053054 70442323771068926)) (.seq (.w4 377398963331733450 54684848891922363 107461157857330478 219766018344553390) (.seq (.w4 70440644136471498 304068388359313354 166567398252289890 388376972631419542) (.w4 377398963491770878 101129863912860018 356987178359790954 215970302606255914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83539405427380394 162211807442709298 373317704971266830 78050406176237934) (.w4 206815317582350214 304067937419333210 145171339959274478 162071069943208038)) (.seq (.w4 63125846978407182 215968215034571570 54934606674733422 84514689520306482) (.w4 87615634489546598 356988724629547758 162204999846405930 166567398314418626))) (.seq (.seq (.w4 387807095175195422 389075325692742574 373317705164855290 343616356875541867) (.w4 47224477597108858 142787895300654382 129278152954022918 162351746225604262)) (.seq (.w4 150105157977448898 166574669565995670 63124004441362942 214274976014468498) (.w4 373167574337656826 264905262739565030 373177285221354058 93382431238686651)))) (.seq (.seq (.seq (.w4 356985851489358342 304068388359311874 166567398252289890 388376972631419542) (.w4 373317705178485246 101129297888061371 150247733647313338 63405431903037370)) (.seq (.w4 162210849673122546 7678819840370474 215964225272745562 150103238076336058) (.w4 383591859445771038 373317705179665022 17948617954929006 95638074959794058))) (.seq (.seq (.w4 150105157977442178 383591876837053054 215963855938327038 310082791074376046) (.w4 139966234859735174 71431338430632114 311109243982780410 150103238001234102)) (.seq (.w4 383591859445771038 373177323908305534 333766028605106662 162202757907154618) (.seq (.w4 166567398314418626 162070924136229682 373172041067997966 343296722358315494) (.w4 286474810632897878 91833949289255090 200906026778696590 21331223854784726)))))) (.seq (.seq (.seq (.seq (.w4 150239448594059446 23154291239626014 104641601896784570 352763464844905506) (.w4 129267617393353154 69601278696826662 388369679903822426 166574523763069438)) (.seq (.w4 373317576319773490 200912233006402259 21331223854784726 107456252861419702) (.w4 129271980838682842 69601278696826662 388369679903822426 166574523763069438))) (.seq (.seq (.w4 67732501119052594 287884345734007542 288160550853873546 104225136047621898) (.w4 21332993224675010 106189018526844174 323208239792327662 352621722008881874)) (.seq (.w4 165298304135792966 166574523541690470 388376934049852210 294036342284953966) (.w4 132927101176448698 107453723390580302 170930887353371550 304074109078284194)))) (.seq (.seq (.seq (.w4 23434322974154594 215964225272745562 84658184165724762 97470574218775498) (.w4 388369679903819706 166574523763069438 323250219132332850 150521417484933201)) (.seq (.w4 83530673669350370 150103122221539778 162070924136223358 389070910478691086) (.w4 97507412360636782 288164364726376241 300830034286937834 170927103445633058))) (.seq (.seq (.w4 356286665014445382 359382980084700318 101833354809779534 7680657943103470) (.w4 104645029466810598 162351745981024010 215970302413841294 388376972708745386)) (.seq (.w4 373177285307476630 119673103997675890 95638255406088438 52005282982076774) (.seq (.w4 326305899077903162 104221064511817710 320250278672933314 21328320376408786) (.w4 383584605299737238 388376152355185290 389073870013272574 298297830))))))))
def a11 : List (Nat × Nat) := [(1534,1179726),(494,12482887709),(692,129758143299613),(2573,9408902395828642373661),(2275,584359989196588286933954035741)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 320294731823655277 41174101308415609 13311540350747622 23301548646272046) (.w4 104645029520937146 166567398252289890 162070924136229682 377389698985831182)) (.seq (.w4 288168792896088119 60588912630112614 332214786472354922 162350216954578898) (.w4 282677952236293010 388370182350116858 63414073437399702 373168425001355194))) (.seq (.seq (.w4 318252140990114278 98175154965121830 150099205038476090 388369692655823510) (.w4 389073870013272574 100426086121449838 304068813436553090 87611021585096546)) (.seq (.w4 388376972708745386 77065609807866518 219104602299640174 60588929782846705) (.w4 314903783154847922 70865382000370378 289291196668254290 25966932072667990)))) (.seq (.seq (.seq (.w4 314056815514026298 98168995912025358 87620552056308090 311109763911585974) (.w4 219770867494882002 150103122221534110 162070924136223358 389070910478691086)) (.seq (.w4 97507287810386286 150103237929543185 150525334520801942 97463547651885654) (.w4 389073870013272574 342953463207111454 274791202291785337 150660192135359258))) (.seq (.seq (.w4 104638728785963238 69597954515476322 92961695979211814 150530449869183078) (.w4 162071069894183510 377399448617036558 287882888920803694 46658130474639358)) (.seq (.w4 129276628276938426 312086911649391842 97463539241389870 104221064436713226) (.seq (.w4 215970302527742402 388376972708745386 373177285307476630 332459257150122470) (.w4 165298729349359402 87756414880129474 166567398115977794 162070924136229682)))))) (.seq (.seq (.seq (.seq (.w4 373317576319773454 150240376530569543 380626382027170242 389073869791889338) (.w4 387807095175195422 324022794624505850 239052904023788326 380627215370231650)) (.seq (.w4 389073869791889338 387807095175195422 377922637033318766 25975779670166534) (.w4 132936013303842094 386395017056688778 104647602151034458 87759872137826186))) (.seq (.seq (.w4 46094875384285510 380631128176529590 150103237934778298 383591859445771038) (.w4 377398963492950654 82825602422516082 161361532663957858 104647602182754810)) (.seq (.w4 69606303787065186 388376972708745386 215973510814575254 289261004367931878) (.seq (.w4 26397317825757998 336857341018314154 150521937147134330 329257722812113622) (.w4 69606303812491258 388369679903818366 166574523763069438 140010004998728498))))) (.seq (.seq (.seq (.w4 308854450627749673 150247179522878042 326864661491163586 380627215370231650) (.w4 389073869791889338 387807095175195422 373317705164851526 332215112899011659)) (.seq (.w4 282676199684252746 150098655546771126 383591876837053054 377394166013301246) (.w4 159956033637427566 302796708442745406 104220055272621454 150520150416886686))) (.seq (.seq (.w4 312789473765034582 380626382031758562 215970302474258362 219764137216512174) (.w4 387807095179645098 373177323966376598 305621168176474598 104223160359388522)) (.seq (.w4 7955321184395714 332220386967497446 69606303787059786 104641159681348102) (.seq (.w4 83530540599941114 383584605299743230 387807095180300926 373317705164860190) (.w4 55944764648621455 51582009700713902 87758450528821698 150098655546771126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 383591876837053054 377394166013301246 225965781120952690 110127086814692538) (.w4 319266297392081398 46657099548140374 109426075259438646 7955321004691990)) (.seq (.w4 332220386967497446 69606303787059786 104641159681348102 83530540599941114) (.w4 383584605299743230 387807095180300926 162950215600646942 162908562806867341))) (.seq (.seq (.w4 52855681246276402 56368119355737646 282674438953043386 69606303787059646) (.w4 388376972708745386 215973510814575254 318244221070420454 51581713309311470)) (.seq (.w4 386395017056684946 92685774643597486 162342817033684662 215964869276016482) (.w4 219768732831649974 389073870009340074 64539990734344702 373167999588960074)))) (.seq (.seq (.seq (.w4 194433428358801894 90432591909686274 56507525400044374 104221030301238850) (.w4 87753103348795210 132927242841817670 386395017056688778 92685774643597486)) (.seq (.w4 162342817033684662 215964869276016482 234119361028886710 166574523541690470) (.w4 388376934049852210 150631443015608686 312789753135049494 92967249469182126))) (.seq (.seq (.w4 162343241967274582 60455377787885670 166567398115977794 162070924136229682) (.w4 373176967530097422 162209698663270727 85922171832963566 56366788164389282)) (.seq (.w4 92677481053624290 83532129669293198 69606303812491258 383591898104664234) (.seq (.w4 373177285307476766 78569193711986 388232747700789838 46100806853526538) (.w4 150523328685998738 109426238403715770 329259299032073618 63404585985713374)))))) (.seq (.seq (.seq (.seq (.w4 380627215246888990 215964869452695482 389073869791893606 383591859445771038) (.w4 167559687241673190 167729019558204059 383549963118914197 107605514862826122)) (.seq (.w4 354909883339017203 155730774801092922 66922194155770187 93665851808227570) (.w4 49893512032494646 47078130875959974 47641098034947034 373317576070473554))) (.seq (.seq (.w4 246790055907853703 8937451477209806 376545617669459926 284081328525216534) (.w4 94790866796740658 98871330483144674 47078130910169818 46796647327147954)) (.seq (.w4 46515163760367778 219764695576022082 377399281114483730 373168734224323210) (.seq (.w4 17383543108438663 8233192727842602 45812760556806026 325458734136885830) (.w4 170372412993769634 49755750954109566 108726416684419718 107737148018199374))))) (.seq (.seq (.seq (.w4 47220500483344774 46515163760362810 357545043057642026 354167317566523706) (.w4 114494373075429322 373317893951400422 270676268561140722 166996418178648914)) (.seq (.w4 77480558304930278 46657688234171798 373168944659891498 276873957716863462) (.w4 149821281952140302 170367740000806922 124625406085501538 13448970957036950))) (.seq (.seq (.w4 136594788587601970 94366438096963466 46938488877681454 46657009479648562) (.w4 109708241681450282 359242293917713798 95914052205087274 383590832841491774)) (.seq (.w4 373309471520532966 253370797162309998 77530603395130 336439977705545978) (.seq (.w4 105202223900329242 377399280966639898 210585479715820170 229758521804917566) (.w4 88315791255480586 2687 0 0))))))))
def a12 : List (Nat × Nat) := [(2725,78),(1190,87),(1191,103),(1192,7),(1186,73),(764,207),(2521,694),(1102,926),(1106,998),(673,77076732658299708109881482),(353,10060706584166447657592243833282672),(1893,347127230623339681249081458414359984291937),(1632,539783569681397483078099902481),(671,1846861259869697483721871179799479615933471164415136050938522005381137)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 358389450807380605 46515163760367778 377398963269740370 170330430526526090) (.w4 310964744336250338 47078130869143434 354167308976326966 377398963246671818)) (.seq (.w4 251258901557219978 226807527115128834 31885585951430310 60169217171983686) (.w4 100700393878259342 83116398282081598 28080498372314422 383583308121575574))) (.seq (.seq (.w4 80753230274040482 204008736853006625 46515164019099566 47220500446906306) (.w4 47359614463182138 46796647327147954 360819019376306002 109572567954300093)) (.seq (.w4 299003019842626362 287316555548262638 80723959840711026 360650849923698846) (.w4 89159331427058970 47078130910168858 357545043057642026 354167317566523706)))) (.seq (.seq (.seq (.w4 28080498663303114 79450115476754582 383585120647326182 245492401156199074) (.w4 64820649445624638 106188859810323086 69878686324956566 358390709236075258)) (.seq (.w4 46515163760367778 94509026696171670 359242293917713798 95914052205087274) (.w4 114500755106104638 377398963267899418 266524902423073418 360648264359810725))) (.seq (.seq (.w4 47220500495009050 46938488877679930 377399281061004594 31880981008059378) (.w4 164171691411709630 149818146779375706 214985376404416550 106329317915830122)) (.seq (.w4 94509026696174998 98872584594197550 47220307208111522 46938488877679930) (.seq (.w4 82971520735184178 359242293872756014 354167343337114154 149395736656285722) (.w4 167840971974060694 95176611992112114 176945083877624438 9782112305618222)))))) (.seq (.seq (.seq (.seq (.w4 20486003103083158 203128080950307478 356139248965593002 100981525388921498) (.w4 176981195065856162 355010999676379018 94226993367420714 46937371896647834)) (.seq (.w4 58620090967459122 359242293873280318 354167343337114154 358399359341236250) (.w4 149396337933091094 166996547235941362 192285629290850674 298160158230521086))) (.seq (.seq (.w4 14006728027472670 166993411562341170 167834568379541990 263541261556686231) (.w4 301393271186500246 55241158770629698 58618592020335510 371758932380419390)) (.seq (.w4 108441728742795210 164181221754737390 107604618177481010 55567829813105290) (.w4 55526988677059365 77906959543374570 266490237709127842 12315554842480426)))) (.seq (.seq (.seq (.w4 99439417164759042 28080013343654166 47220444620984470 82971520735184186) (.w4 145040790078686510 166996547235941558 304312519440804502 337566702087897422)) (.seq (.w4 1765491506875862 165587243616895614 361771905139941618 105485992435852090) (.w4 94230193141262218 90569137254245342 97744880814328486 357545025877248814))) (.seq (.seq (.w4 319545895431113018 47359614463190986 47783171507430362 219766014360487242) (.w4 167693813711309842 107605202599881070 195843239613604831 774247337100358)) (.seq (.w4 3452932520083462 20343991202807890 28221076911628570 383585120842613134) (.seq (.w4 55389690608849570 165166384294856226 59188809098531338 46937371896646106) (.w4 90566036270155058 319545904021309058 47359614463190986 107605198054696786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 373168536561033863 229052210342305319 358537949309109798 284925791958274646) (.w4 129129353598018182 124631333217574826 219771447508804074 47923642461260818)) (.seq (.w4 58619927803528778 357545025877247770 359233867147315514 46515163760367778) (.w4 47501529026208634 114494373070701890 166988313783634566 284327796351379942))) (.seq (.seq (.w4 291368493280332626 136558698863467942 360360321309943678 38356869133043674) (.w4 298152646350405650 47078130863638466 46515163741619550 359237488056536102)) (.seq (.w4 354167343337114154 149534992380920606 373170546704321522 136556452739361430) (.w4 301248849578237350 372324210223156822 109425529724541582 114490803782488838)))) (.seq (.seq (.seq (.w4 124627609384454298 244393739096495482 83116398572014170 317299374132102454) (.w4 359242293917717086 95914052205087274 147433327381251390 377390459452725770)) (.seq (.w4 383591412718441098 229061165344794967 124634408334722894 77479077907076474) (.w4 234543523527072546 56648258593172122 47078130903222950 46796647327147954))) (.seq (.seq (.w4 317295560458315722 91560699167183454 373176258703721806 107605516132487818) (.w4 31181563727096151 167829753383035162 22448031237578207 285110672978288162)) (.seq (.w4 355715992596322957 149401053984657194 284364667317586766 50737997066078798) (.seq (.w4 322923603741837990 109426289963372570 359235323251598138 354167343337114154) (.w4 377390858874857814 1626423810822794 280986564105801302 9789637069439326)))))) (.seq (.seq (.seq (.seq (.w4 50738881831700042 82971520445252926 124626338074395950 83116398582768106) (.w4 358398822425625910 373176967484484246 267053551357758450 197105891228197170)) (.seq (.w4 357264865346134386 286896456297679798 305474521680253078 28229155839477630) (.w4 372328445139295010 109428596549685818 56649731811512926 93240538182387650))) (.seq (.seq (.w4 46657009316857150 47641098034939178 46796647327147954 86071911561111522) (.w4 145040790079472966 107598906177817782 172441501698828654 374441165354633506)) (.seq (.w4 106196848232564942 326305899263888406 149541842813528306 49893511987266870) (.seq (.w4 359242293917321894 147423972943137322 114490803702925690 383721730734364182) (.w4 47078130899423398 373176387596658514 383591541622770674 149817420825009679))))) (.seq (.seq (.seq (.w4 98871296271657226 358389450807380430 46515163760367778 166996547235948370) (.w4 276910072142597106 383585146273472574 170512663829260774 287186160414295586)) (.seq (.w4 362054488186358846 136587878059677518 124625406078159486 341500900741425554) (.w4 31742374812519470 46947662813270110 67907300644947250 103796914941659438))) (.seq (.seq (.w4 221874439293307366 145031401280309558 94796458860154038 354167326156720858) (.w4 373168734211221450 383585120842623346 202593717209701903 95218044244005474)) (.seq (.w4 184580460838462522 49893512041665446 46656395137714854 91560699379909930) (.seq (.w4 85361850134627662 47078130896276498 373168944356206418 107605515936541158) (.w4 281978147399182739 13159008882862318 262643234 0))))))))
def a13 : List (Nat × Nat) := [(1699,505139989256229421629479927836),(2569,4315541323478605916514639535212106957206183947),(669,1228113596884491285907190972528),(1257,316941968906538990329615589393),(2401,58822882390184178508489787944619868192),(394,36724061490340917295603516083960291393),(2170,4722875425365625643025),(1929,153542988070080359041867933),(1561,149916210557186678583853249),(1374,326710455167240944264989081073132805824541),(1911,5111484170553194800747066415095825),(2025,38690238350571462921150481),(673,9408758321879501111434),(671,4722875442960160645137),(1923,71334150529667384525013056),(2660,2631765637071641919803364134488577310592557085),(2003,190085827894870973294897450095461839652500299074363409)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108720403654315817 383585137810670470 57746160794020326 341221981203933098) (.w4 197667909177906642 362058611563498130 124631651004516310 31738908707072402)) (.seq (.w4 69878235391394590 58620090967460326 114491383487596934 86071911561110882) (.w4 82971520445515078 47783171507430362 46515163772945738 46796647327147954))) (.seq (.seq (.w4 145038243140937554 166989593424629926 373176842875120102 20342194897005206) (.w4 13167555833299682 339781111247471238 331228863708600738 376544956267960686)) (.seq (.w4 2754820112715222 284079752231583746 56651007605145974 47078130875960058) (.w4 358397766133681334 221874095692908942 91560699379910966 46657421634241870)))) (.seq (.seq (.seq (.w4 46938488877679914 145030675717227826 377399281046458534 107605202595943050) (.w4 194299585402414587 361066293564999366 13584429918391998 86069691012947890)) (.seq (.w4 221882926145537350 46515163772946742 46796647327147954 20340061031563910) (.w4 107605198108961254 336999855691639446 358537433963635062 204987061713308138))) (.seq (.seq (.w4 149818185326463722 82827222640172982 95914271295997266 97751946111026818) (.w4 319554743063872830 47359614463190986 82971520489689254 47783171507430362)) (.seq (.w4 46515163772945738 46796647327147954 342064619472627538 149541843095851158) (.seq (.w4 107605516132487818 13592507604642158 304918770213392062 68900683736748642) (.w4 95354873290491818 47078130905720922 46515163741619550 83116398306592766)))))) (.seq (.seq (.seq (.seq (.w4 91559591021184310 22732598369649998 377392138493300762 373177156407726730) (.w4 142637859257362755 196550904330915518 197667909140681314 371619951578522682)) (.seq (.w4 149815681310596482 204987955333769266 149403282906089430 69878235429415314) (.w4 47220354410679034 71989143041672506 319554743126657062 47359614463190986))) (.seq (.seq (.w4 359242293906708642 96477002158508586 83116398281557294 22739912698168630) (.w4 94791274830044686 383583308170471910 253655566570170738 22730073140298974)) (.seq (.w4 377392671360746502 323496135819695811 332355519481842654 149815681537616602) (.w4 47078130913053198 107454517660027278 149393271340597894 82971520715003586)))) (.seq (.seq (.seq (.w4 357545008696855222 149957221962942778 383591541622770674 87892939059011499) (.w4 204988711162940478 28227188721126870 270718834909449262 47220410277890810)) (.seq (.w4 83116398328087866 82971520444990774 358397765863408942 322923612332034446) (.w4 47641098034948066 149959287933577042 377392671351048838 230571453098691570))) (.seq (.seq (.w4 28077405981318110 345838621452600474 31737035950595150 136558329840997018) (.w4 360362391472908158 77342549209843522 149818430399778262 69878338455805842)) (.seq (.w4 62840763961247138 94791274830046170 91560699374668838 170366021790926158) (.seq (.w4 46657009525133918 234541629379118378 354167326156720518 107597304160912158) (.w4 383591412773759462 65378466996332947 102388668445954206 110270186735472426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 149542491514800766 234543523351964050 69877582498572954 149959287885333922) (.w4 47220410286285698 165446600899233082 47783171507428878 166996418369226058)) (.seq (.w4 374478978175019494 65233821115554445 67345721040244898 281973813638664346) (.w4 47078130863638466 317296006940790810 374442363730727518 47501529026208634))) (.seq (.seq (.w4 221875543192307010 91560699379910966 46657421634241870 46938488877679914) (.w4 377398963460441394 239156783228719754 285637588207732546 92826812627880906)) (.seq (.w4 47218975744001914 86071911561102650 145039836596733254 165446600653738150) (.w4 47783171507428878 149404270979515722 377390858874855246 32026172303315594)))) (.seq (.seq (.seq (.w4 37788018007154374 28218293798241322 336715134789947546 109428596354656658) (.w4 94791274947088990 83116398328089782 82971520444990774 358397765863408942)) (.seq (.w4 322923612332034446 47641098034948066 166996736002041682 172019288976730598) (.w4 129127618383380618 20900468453214422 149821655664624914 287466273889396746))) (.seq (.seq (.w4 107743603613043350 110410078076865362 100699625070201594 46796647327147954) (.w4 91560699379918794 383725188008969550 245238876718963210 47219156130795614)) (.seq (.w4 46515163760362810 383584588003485522 373317576319767178 11762263272033266) (.seq (.w4 20900468602644186 287464061783834626 136594788409738270 145040944713763578) (.w4 67910337338084822 82966186096002634 94797506735834414 361770290134585498)))))) (.seq (.seq (.seq (.seq (.w4 166996547245648538 287494788187892082 79433514951973 20909990620898650) (.w4 167834568379531486 343234942478783114 373170022438996705 129101673707940326)) (.seq (.w4 44835363586648254 361770290402895142 221883613387229946 124634756264431642) (.w4 67910337338091786 46515163760363082 47220122653624966 107604747311711546))) (.seq (.seq (.w4 361812286646719114 17532346453398629 142637841754554662 119563228917337790) (.w4 171350995194679454 59754095576819034 58204016297452398 204010025448577246)) (.seq (.w4 89161367339074574 73396221621242490 83116398282605902 104642748599567670) (.w4 245238876871142042 47219156130795614 46515163760362810 110278828082924590)))) (.seq (.seq (.seq (.w4 107605327159693962 277017598795125410 129126884165231962 145030619889608894) (.w4 147430003148794522 47078130869143434 377388994554956086 373168734233891466)) (.seq (.w4 373167815020947495 149816458997831807 383727533108828286 67910337338091786) (.w4 46515163760363082 47078130898639370 220652585630378470 378794952376920377))) (.seq (.seq (.w4 276909244087862246 366977169174636250 20900468675645014 45398051382035610) (.w4 220610589582492550 359235421973850154 383723955444062370 147430003376983510)) (.seq (.w4 46657009325770634 88319931594245418 358398822425888062 383585120842617498) (.seq (.w4 361812286395454114 100145754642520285 89160031499003914 357545025877248814) (.w4 163890233310120250 46657009427092202 93291818 0))))))))
def a14 : List (Nat × Nat) := [(1310,38690311993429270343163921),(1456,628912230269182802593141186577),(1811,316951037030876799957572329489),(673,918844287629787274),(2438,4421882244634128105435380169547792),(2377,10304083122427874116101905411743868),(2570,8707782047078538100800),(711,289611075797203173708981795376502827146343186963996798)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 373168733979478813 373167879371655967 258613130180466451 36530605987659838) (.w4 377392671010784138 264134194786667506 287323642331336489 363455974767922774)) (.seq (.w4 244401053159459646 98870608956166298 357546662302648806 221874078512515386) (.w4 245246354306830362 46657009325770634 47078130898634026 91554785204704002))) (.seq (.seq (.w4 166996546932770126 100181295799929842 74537032293877 230602315342358718) (.w4 149816424339940890 67913322228026270 82966186096002634 166990151725417774)) (.seq (.w4 230644947248294374 249466657933174257 297031320578238814 36240871788977854) (.w4 167834568178477718 333205067483032038 29062530034244694 275504832583110230)))) (.seq (.seq (.seq (.w4 291961025894223658 230601207340410330 170366021839818918 124634086306155558) (.w4 383727919701105466 47078130869143434 354167308976326966 104642748890556362)) (.seq (.w4 167553101992757894 373309471520532966 252278700976220526 336432968337523242) (.w4 167689342301709570 166996736023270042 280250278945040870 194569936305194206))) (.seq (.seq (.w4 22448254410500706 47641098034947126 47219499888611206 377392671360746810) (.w4 57352142841817454 9644166812861782 58905594674096738 47078130869142978)) (.seq (.w4 124624551613236710 82969948596406254 166996546931721518 2190177052240238) (.seq (.w4 283949532975923442 293371561627160734 299287724581786346 296751748149347706) (.w4 86485138720231210 46938488877681334 46657009479648562 47501528990025002)))))) (.seq (.seq (.seq (.seq (.w4 371760255283955010 359242294142374038 95914052205087274 94797506736358718) (.w4 361770139800250314 373176967484484246 169669136732490738 174453181587198682)) (.seq (.w4 332925092489920514 20477586186503030 166990151838149270 26501772851358182) (.w4 266351634535744438 8515307707633542 239187302164661130 260157050464315686))) (.seq (.seq (.w4 93663708435255454 104642748829207498 71427150921272302 149543835751098694) (.w4 47783171507430362 47078130905711946 358399054398564178 383591417264673418)) (.seq (.w4 25517623797688686 9222572782067590 124623731085740194 222299031399368558) (.w4 95359602034676322 371767028489456438 336013629068086262 95914670775142382)))) (.seq (.seq (.seq (.w4 96476984978114330 46796647327147954 46515163760367778 47501529026208634) (.w4 91560699379909954 145040790079735118 166996070247107206 373317576325540326)) (.seq (.w4 77623714086751218 272828286371565446 22448035542926042 63966917309047026) (.w4 221875594636100926 319545886840916278 322923612332034446 47641098034948066))) (.seq (.seq (.w4 124624551343754222 83116398582766818 27947199767315766 358392440158103594) (.w4 377392671351048838 270259489239403506 225532634936311826 346146998937914422)) (.seq (.w4 8515307601334150 129135413814035338 272821771153119886 20485243918812538) (.seq (.w4 89160366747357346 96476984978115374 46515163760367778 47359614463189882) (.w4 47783171507430362 94789891850569034 369931836171815918 46796647327147954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108730647225640786 383591541622768410 344146670368926062 27936672777837870) (.w4 340067461012062846 49330867117560378 136594788707929558 47220410257574650)) (.seq (.w4 82971520735970618 94791124414432558 46938488877689106 358399054640121138) (.w4 377392671351049278 363143955221253106 107313024333448598 77761729630771466))) (.seq (.seq (.w4 273816064571678686 69879373465059906 63966977362430714 96476984978115022) (.w4 46515163760367778 47359614463189882 47783171507430362 107455965154837834)) (.seq (.w4 46938488877689106 358399054640121138 272825670664260626 377392671103721618) (.w4 239159261681887598 363176891940407462 94795024386033618 377392671351054482)))) (.seq (.seq (.seq (.w4 211600151857110603 383580185602631474 363419541596088806 83116398377634630) (.w4 166996735910544694 229018177919068646 124625414659049142 281272853407141766)) (.seq (.w4 335597605657973158 136594788408295802 47078130875958858 20480197550745426) (.w4 166996418376306714 107598931953396198 132787682261762687 265923903367091610))) (.seq (.seq (.w4 288733147437010902 244535326670913754 58618836887740006 46656395136533822) (.w4 91560699379909930 369931767393879374 46796647327147954 70450153270346310)) (.seq (.w4 354176826674971262 377392671091789974 333938159354849646 370211429914052337) (.seq (.w4 7952086962736830 294360572259664602 22593420098740102 237498452592103302) (.w4 124624551380986150 20477989668594962 47078130864686986 82971520491259642)))))) (.seq (.seq (.seq (.seq (.w4 86070725895849262 359242293873542470 145031435641096746 369931767437790110) (.w4 46796647327147954 358392573299206186 383585120842622802 25941073213335918)) (.seq (.w4 129132291594978526 214977628019173434 47078130904272682 47501528990033890) (.w4 110411838910563650 83116398582762542 358398822425625910 361770139800111930))) (.seq (.seq (.w4 373176967484484246 1909019885014002 225536689381253074 22588987603886562) (.w4 167553101992755418 132787669583045091 106900419606940998 70446575547785698)) (.seq (.w4 271556787230156858 149395943019057314 98877038773476938 47078130870978070) (.w4 46938488877681334 46657009479648562 86071911561102634 359242293873542470)))) (.seq (.seq (.seq (.w4 354167343337114154 107604850149363738 373177156463045094 181488552775819411) (.w4 634321674896182 73656637915142 95211820753683694 136593285456403958)) (.seq (.w4 149536461242436486 31739621625889946 167834568177815718 270333047813515926) (.w4 260153249529666601 31736928563045634 373317704972839574 181488552849219147))) (.seq (.seq (.w4 29907611813217522 633342422352818 95350256117287802 107738900349655170) (.w4 221738259059903430 129130294187600338 285489214214701330 239185730264571782)) (.seq (.w4 106194760874263930 108720678454894082 95915319272605122 104639759302723202) (.seq (.w4 358397766133681134 221874095692908942 91560699379910966 46657421634241870) (.w4 46938488877679914 71424969307391282 361766338823393434 251757722))))))))
def a15 : List (Nat × Nat) := [(1476,135409137678328227326845073),(1876,316946805790490134356951293981),(2647,42205585329071272496334457780604198959),(2570,918844287629738048),(1572,539779639639249873731907198992),(1848,4421882244028632101402044595937296),(2445,38689795628713693891911709),(1408,5132033999085011652489176157134945),(37,2535548815969665941794756334166028),(721,116972981900622741141782648),(159,4564047300810808233769378924929137),(2574,42374274372408597596182973174812385309),(2168,38689795484595207079714845),(2084,9408902439267540091018),(1920,856081985321575054866254127222218175968603171967377055894887939506235)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 293371871016063137 167553076222955546 270332918964496870 337006208811732565) (.w4 319554743108309018 47359614463190986 322924699121166378 47641098034948066)) (.seq (.w4 357545008696855222 354167317566523706 107605516132487818 202593725511671371) (.w4 272823424416286390 95218868856101754 20485553179527534 95914181072851106))) (.seq (.seq (.w4 322923603741837946 47641098034948066 361768907260634962 149535761346662566) (.w4 377392671351048838 168963374800014322 149682984178097550 98307508680724358)) (.seq (.w4 9218926454318530 319828637471542190 336715877600660186 47359614463189882) (.w4 91559591054874786 46657421634241870 46938488877679914 110272248111367474)))) (.seq (.seq (.seq (.w4 383584600829660178 107605198304907914 49330867155667691 166996418127662550) (.w4 102538321097107942 270293413846651030 46515163822360558 83106923584359078)) (.seq (.w4 322933104209102134 47641098034948066 293378334778402642 107605198304907914) (.w4 42578615942815235 255931124721845222 31746575274673378 20478410530947866))) (.seq (.seq (.w4 377392671159551130 361029843469144734 22454701195725790 22737215515201322) (.w4 149818056528036422 358397766133685762 221874095692908942 91560699379910966)) (.seq (.w4 46657421634241870 46938488877679914 293371871094179122 166988313571174442) (.seq (.w4 261666861702916582 43425063807947454 37930095528060462 248612779818157018) (.w4 247912322324569242 80575504473067478 50324855841429018 337004271845967526)))))) (.seq (.seq (.seq (.seq (.w4 58618836854836142 109705565854041406 149394108776121350 336722689514343146) (.w4 47501529026208634 322924699121157442 47641098034948066 357545008696855222)) (.seq (.w4 354167317566523706 145041022236823718 94787383520201674 167693813711317478) (.w4 353086562173258738 33994161734490661 19492157170319362 223283381811085882))) (.seq (.seq (.w4 80574125624199246 107737783657760558 188810836450550290 74944630300411286) (.w4 36243251278580638 56653056127075482 49329926379079562 283948025334927038)) (.seq (.w4 124624890848284550 70442113095640882 20477998281196158 149966069686931618) (.w4 86071911561109650 82971520445515078 47783171507430362 46515163772945738)))) (.seq (.seq (.seq (.w4 46796647327147954 167699757840541522 107605198108961254 68756818445183638) (.w4 119565462438479194 129138441701103230 332351997634090654 237498778914070450)) (.seq (.w4 353043792778823350 98309694744889298 51863836920185414 104640240338928958) (.w4 358397766133680774 221874095692908942 91560699379910966 46657421634241870))) (.seq (.seq (.w4 46938488877679914 149956487809664306 270297386734919826 373170546704321522) (.w4 634672706988694 231594886884829546 198236494092632066 336717333576614790)) (.seq (.w4 47501529026208634 322924699121157442 47641098034948066 357545008696855222) (.seq (.w4 354167317566523706 36250943600001670 22456582391668226 166996418390862486) (.w4 61013752614587378 149676692058216146 81387612996322 332782391987740550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63969356999623034 319554743063872830 47359614463190986 359242293906708642) (.w4 96477002158508586 83116398281557294 22739912698168630 293371871016059910)) (.seq (.w4 145030602470916734 166996547235948586 281873710837213554 89442726437267453) (.w4 287185000615182726 142647140567689710 199075636446045038 70440648714561434))) (.seq (.seq (.w4 129128473337072586 51864975260851814 58618836881835970 94789891764586494) (.w4 47078130907423618 86071911561110882 82971520445515078 47783171507430362)) (.seq (.w4 46515163772945738 46796647327147954 361770139802347346 293371871016059910) (.w4 377393624625382014 107605516128555658 87892939059011731 198233311729487318)))) (.seq (.seq (.seq (.w4 97745202898209854 359243376205038910 46515163760367778 377392671351056210) (.w4 195562326076656626 168815495631150082 333344680416711354 94789892049283398)) (.seq (.w4 22452678285396986 354167308976326966 167559020235522630 377392671360750238) (.w4 362442157308062066 95914017844300622 46938488588535102 373167630172226866))) (.seq (.seq (.w4 149677413728291663 46796647327147954 107605326957980310 325457218127301443) (.w4 47078130910169818 46796647327147954 57638329096309746 58197848438146658)) (.seq (.w4 56648421813328206 357545025877248814 104639750712527162 91554785204704002) (.seq (.w4 110410739355026766 58937107098830202 104497651839340329 58902579517136850) (.w4 77618715675533190 260157050464311950 69879270516402502 46938488877681334)))))) (.seq (.seq (.seq (.seq (.w4 358397766026724658 322923612332034446 47641098034946874 46657009431677946) (.w4 149815681607861546 244392828561854490 47078130903224926 94787383789168466)) (.seq (.w4 373177156463045094 11762271860919282 383581156562244034 221697088390769126) (.w4 11755748774315842 60593104507835598 102813303299837254 260157806411720766))) (.seq (.seq (.w4 95915319241016770 163898488295459742 71427623426001914 47220272913128226) (.w4 308006885947016506 86071911561110882 82971520445515078 47783171507430362)) (.seq (.w4 46515163772945738 46796647327147954 22733676381153106 361770140117045414) (.w4 107598906177825134 149395436073296435 136586091179737990 285489214521418930)))) (.seq (.seq (.seq (.w4 77618715675533190 308007796505123470 360644390511772294 149822514584029166) (.w4 47078130903222210 46938488877681334 358397766026724658 322923612332034446)) (.seq (.w4 109434437497983002 46657009431677946 317297892484384042 91560699100074590) (.w4 166995838263166286 107605198310681062 139824556607701575 236090399008165566))) (.seq (.seq (.w4 357546533425316566 221874078512515386 107454491889436982 107605326957980014) (.w4 376122473200648919 70439892558348930 344173809338093354 47078130881462850)) (.seq (.w4 373176967484474138 357268128236939926 56650642302505770 94797635585377598) (.seq (.w4 46657009427092202 20479364322362666 377392671351046782 60598510759676914) (.w4 337418684641513150 361241889152764894 0 0))))))))
def a16 : List (Nat × Nat) := [(698,5152355999797636383016089140338747),(159,1062961675668766858),(723,958242668320260367732113473681),(720,116972981972680335179710584),(83,21270224108095972015445640292879261743),(145,1135019269706694794),(181,35353639287990909030378147788344634930922057596960),(144,289609522851330205899401968032203932359247481933357085),(479,918844287629738012),(2566,7649731250051469572928398058098143441940116855691821788793686568838298022240324116509)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 362330813629671449 221875594646850374 273806203125434678 47078130867440558) (.w4 369930547597742230 46796647327147954 171207779588444314 22452678422237958)) (.seq (.w4 322926593083385898 47641098034948066 47501529026208634 377390858857153858) (.w4 362375236605907594 267622777320712497 377392138461315450 132758804202459786))) (.seq (.seq (.w4 17390445297992070 80574941667993598 50315647441241522 267616502439027890) (.w4 102249726062036646 22730210674550122 149403901422150530 67486836173381222)) (.seq (.w4 110270654796605714 107880514106491462 170372412810531386 104649362826531422) (.w4 69877745798941318 47220410252592662 46515163760362810 46938488877680090)))) (.seq (.seq (.seq (.w4 86071911561102642 359242293873542470 354167343337114154 107605515936541158) (.w4 375427202749933934 107737062388599446 49752877725715282 82684702529097882)) (.seq (.w4 322923603741837990 47641098034948066 78744963562940242 373168734013949402) (.w4 323737673224360586 311808073782462206 69878235396772990 91551172885677450))) (.seq (.seq (.w4 359243247356544334 105205771881219546 107598906177825134 297591315688497823) (.w4 51863836842460590 61292651543856446 71145993715123502 242949651915417966)) (.seq (.w4 263531954294816774 31176564166960646 377392696928830234 218520477739670) (.seq (.w4 245384682233206122 27937342871765214 383591541623558794 77771330198267) (.w4 493734448143642 34269975961867070 365427149938560902 101687403092315462)))))) (.seq (.seq (.seq (.seq (.w4 129128468973164474 47078130893396730 31175692498839378 71154510617971758) (.w4 147424127590802078 167693830891176974 373168734228124298 8804135509859067)) (.seq (.w4 74102855428146126 59749405525085002 383721614623185418 377399281095477222) (.w4 244642229807157898 2182172131007682 173322157549363270 142641496761893158))) (.seq (.seq (.w4 21466734367812202 82688288883546874 221874868786627902 354167308976326966) (.w4 311815615705581698 36525877255538878 377392671360748530 59749125305772398)) (.seq (.w4 262657401163418546 276902011538964482 129127618604630078 170791167744611854) (.w4 242994215326257902 46658645855765518 94365948455748906 357545025877248814)))) (.seq (.seq (.seq (.w4 354167317566523706 109708241646200802 205275142623658778 107598308874979518) (.w4 373170546704329366 165583927002376562 242990053310014266 47078130881471134)) (.seq (.w4 354167343337114154 78745835294238690 373312452209608154 107605326957980014) (.w4 166996740353099034 172476397180982987 47783871424430878 85781021781722442))) (.seq (.seq (.w4 359243247356020030 52708528217205402 373168734013949930 243029975127894678) (.w4 252134416678979185 70555821872294 107597024728652950 377398967581092502)) (.seq (.w4 172024477353185946 50876870529977258 212867476325862294 264798329650225494) (.seq (.w4 47078130870978442 73396019707446990 83116398282605902 44825841420010806) (.w4 149535756808032418 105345297971086366 373170546704320162 264836052572383602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142641093045593609 21466734367803450 78603710659108198 47219950679819566) (.w4 76638720112002362 149535757135840134 167552556209213534 383591412773759462)) (.seq (.w4 277329511029841255 2182180703771646 31737671600242910 300301899637916702) (.w4 374578054534208869 300267372111791778 95352936254083230 95916766810417394))) (.seq (.seq (.w4 91560699379911290 198934048299877710 205277337134236550 47078130899423394) (.w4 71294475204634450 105205836174659678 373176967484476402 273529696397535894)) (.seq (.w4 149540996727384254 147424127568513146 149821320861780910 47078130907424714) (.w4 107605198288004946 129094372459483786 52716611417606330 166996740203679838)))) (.seq (.seq (.seq (.w4 279267878200093158 209348016930619394 129134993063486958 95352996578142698) (.w4 205270203351631098 97743858623646638 358398822425888062 383725334042585058)) (.seq (.w4 373170546704322654 361877532317395606 373317576068500426 368804763866572847) (.w4 50737997142623622 359242293917321894 52707643280001578 47219156130798394))) (.seq (.seq (.w4 46515163760362810 166996418139596626 31880980717611494 136596566591874134) (.w4 86062763030414870 52717126567396678 67913322218597018 82966186096002634)) (.seq (.w4 147433327380727086 107605516132487818 62991074112153966 45962045008709582) (.seq (.w4 114490803702531462 67912102457318202 85781047553361482 46657009316857150) (.w4 52717152622937386 147429676972576930 383583308362623342 372151369218593418)))))) (.seq (.seq (.seq (.seq (.w4 219766164384063154 28085347426312442 31175971542600886 167841160952621542) (.w4 287325350353144818 107596148530681614 242703088426133870 185884151060042914)) (.seq (.w4 252421891825930197 28781840759065926 42580750301724922 357545043057641510) (.w4 31174781791045946 377392151342023930 383585142122025610 24428409293212658))) (.seq (.seq (.w4 368945587156618566 149956925596043394 383585120842617498 173890230636882286) (.w4 301679205333663890 43699503618005914 15552370812191674 42291617398592186)) (.seq (.w4 38638112097502406 106900578633974370 59753228045979806 47219950679819566) (.seq (.w4 76638720072156474 44825841513727978 37096038439522466 167693830690246822) (.w4 373176967484484246 231022607984927995 75655078328207638 21465703332384646))))) (.seq (.seq (.seq (.w4 32870117190079326 251998330542948774 358247515002044478 37094492342001246) (.w4 149965549902562182 31174872039102222 89159528969866158 97745112730240534)) (.seq (.w4 83116398305938222 221883587569976630 383725334093177818 109708211581426186) (.w4 164313863298287594 46657009431677946 171354555841578282 47219559843565662))) (.seq (.seq (.w4 165446600724907322 47783171507427018 166996418369226058 167693830881618406) (.w4 329785339113187990 297031045768483266 8376485705488486 129127502413628298)) (.seq (.w4 124630530139688118 171213818353223698 244395847882445574 234543523513569886) (.seq (.w4 69877891756010138 47220272838937254 46515163760362810 47783171507430362) (.w4 383581633307542858 5835 0 0))))))))
def a17 : List (Nat × Nat) := [(374,112163609329802),(363,526796320844392829601890400189342922449036),(1726,596758433086082943393228472384),(2571,71454686630220591415006246859636342922),(1475,46590739820209703891141449858487813318567341285521),(1320,7707939609857746856430693687918652),(1458,41874860548743190943188127188529971206)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167834551193900745 248583854438681586 78789054366594 371768639226455286) (.w4 8941402523117514 383585137948694218 107598931947623050 119565981923319667)) (.seq (.w4 22880139306274774 96475950113169326 46796647327147954 46515163760367778) (.w4 377392671351046398 132760934249212566 106329313759396358 136588182786352114))) (.seq (.seq (.w4 67908936993023350 319545904021309378 322923612332034446 8938284401494570) (.w4 373177156463045094 23292456168367479 285814360762417406 184720107723760441)) (.seq (.w4 47218975744001930 47641098034939194 373168733935314770 292241409846318211) (.w4 136591369732693170 337422704933150650 184586315130015894 47078130862853302)))) (.seq (.seq (.seq (.w4 46938488877681334 46657009479648562 86071911561102634 359242293873542470) (.w4 354167343337114154 205266277551769050 166996736023007394 283272663345998310)) (.seq (.w4 94224712774393233 149534459764874138 346154412097077250 108731054919197954) (.w4 358389450807380646 47783171507430362 205266277783635274 383588668231585954))) (.seq (.seq (.w4 377392671351050906 139798074954951026 96478810559686238 46796647327147954) (.w4 46515163760367778 345619370882568842 50878906360341117 119566862449182122)) (.seq (.w4 142647991091265782 209491039490222302 59886509346987994 45810458647137878) (.seq (.w4 336013852406519774 46515164005470358 94366274885454350 46938488877681454) (.w4 47501528990025010 91560699379909954 21323337995453774 105207889082259146)))))) (.seq (.seq (.seq (.seq (.w4 354167326156720590 373169618903705546 107605515936541158 31736306011379731) (.w4 167693830553806082 373317704972839574 84937254006990163 142611016788151342)) (.seq (.w4 149676661990959326 106898787838660486 286897933427481018 37092439540437142) (.w4 149963346856182422 94367413089671186 357546533410637118 221874078512515386))) (.seq (.seq (.w4 319545886840916278 47359614463190986 47783171507430362 107454681154389322) (.w4 104642894776042078 373170546704326514 244784294450105330 33573472891800498)) (.seq (.w4 386822409447604226 265930955463262426 76776567221985530 104361411060893550) (.w4 101547150978781942 196550728254825806 222156575786869562 95914730828670574)))) (.seq (.seq (.seq (.w4 62840725261190786 46938488588010798 359242294163211570 354167343337114154) (.w4 104642894776042078 216808023073032146 166996736023135706 373317576124606950)) (.seq (.w4 109989501051833330 168963058111810190 33567087161838582 75692495405874) (.w4 333337709994780266 103797215553323270 149815707141868198 383585137827188902))) (.seq (.seq (.w4 332961105828844170 119565530843388337 105484575087332950 326303004539555998) (.w4 93241513134729286 332919087951839838 358397765959755106 221874095692908942)) (.seq (.w4 46515163772946742 46796647327147954 104644939054917230 359242294020611954) (.seq (.w4 47218881234143786 377392671333352762 332961101282618006 142646156863546973) (.w4 129126879910625946 149965953764103314 283240811811120750 47220307183862366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 86071911561102650 359242293873542470 354167343337114154 383586288861775322) (.w4 107605198304907914 75649761055119379 202031849312288842 80433109118166994)) (.seq (.w4 56650187254598262 107032648837433466 1759620255518882 28079734077325590) (.w4 377390892966939830 373309471712553622 80463279133322 149541963040235290))) (.seq (.seq (.w4 9789538561761878 1759620323410718 377392671360748726 59186471766823586) (.w4 61013752512612826 21192646750834566 149542160600998114 129135314965168786)) (.seq (.w4 58626602229762522 82971520445252926 107457644395300142 114490000476407946) (.w4 383585120842623342 363428818670135666 83116398341195030 107605515824596278)))) (.seq (.seq (.seq (.w4 13159253985625367 358644929734050454 52717126850390294 335452366151060466) (.w4 351214343087784170 309275207272698006 47218975806138218 91560699379909946)) (.seq (.w4 45811660969280846 354176826719934154 107597304005463510 373317704972839574) (.w4 337981080464040535 28221184286596734 358716379730481802 108866234808475425))) (.seq (.seq (.w4 280466022668380822 317297243859522433 301248845341336894 358674048508431958) (.w4 361909696219254938 114499385066587902 47218975744001930 47641098034939194)) (.seq (.w4 149821320606722018 124625393468123082 377392671052601362 309317203495947250) (.seq (.w4 197105156761786177 219907524916879334 67908018018918346 47220500475348554) (.w4 46515163760362810 357545043057642026 76914465506527546 373168733992715642)))))) (.seq (.seq (.seq (.seq (.w4 341048396981021158 88314502874470990 34104066828600698 2191823057649682) (.w4 341081243669562002 205692402951586170 136590304484199442 47219499710881986)) (.seq (.w4 166996735983027514 205734411809401318 142609092393375961 139829727801320066) (.w4 25409071884992738 223846915883204670 493386553562662 108861003473035094))) (.seq (.seq (.w4 170365965945999038 149536826291333070 286755731503651182 205692398395401550) (.w4 95914327083125042 46515163760363138 76917609421540334 67907343792279338)) (.seq (.w4 377391378262197566 167700423656280714 252422955897424882 211129881789682) (.seq (.w4 105067065561514194 270573020654015970 70628875764646 341084993407880790) (.w4 56648911485993862 46657009316857150 76917609421538602 37085039114782074))))) (.seq (.seq (.seq (.w4 167693830891180198 341117583727471078 32018807490815649 167689097714663430) (.w4 318531756054358678 307168869207444378 149538780534217670 60455506700212590)) (.seq (.w4 23293186364346518 136592009683213178 76922475622768834 56648911586659798) (.w4 94366274885453334 46657009316857150 47359614463182122 47783171507430362))) (.seq (.seq (.w4 205267024827188554 166995838552576162 107605198310681062 80434835477403667) (.w4 348114257043463698 65375782445194786 202037054891821974 1767888045811990)) (.seq (.w4 76924082021794166 67909332351126998 50738194636932682 205267024827190242) (.seq (.w4 82969948777156770 244392703714198830 47078130903224926 377394191756502866) (.w4 373317576123820694 345585254795938802 25544225672470446 11372782))))))))
def a18 : List (Nat × Nat) := [(1458,1135019269706301504),(2030,38690312263648546520277009),(1312,596757827995871240984493899822),(2455,64306110349975112106898063377331396665),(2388,42205585329074899347580267516397854736),(2038,149915694034844014924800145),(630,125133231183004442620567694),(325,116971616746975793821753409),(2473,430841823983576001804809658385),(2495,68009604525712311760060554),(2548,38690238422646649547784209),(1590,125133231137968446413987997),(2423,4315539964675571189024475554132193989116682268),(1777,91580853774316909366198334),(1540,1135036862161289354),(2012,1135019269706350730),(86,717056993653798405732105254290578401549747023959133635736640550302581197407256605)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 228350515846906201 70577076902810 136590291565225218 69879532577164110) (.w4 171351158439085374 166996546908261278 373176842930956950 297034906875366223)) (.seq (.w4 31744337360524338 105202223889458434 383585120842613342 354271725304222370) (.w4 351780483982231386 239327747621195454 23300165635343062 61715306395012906))) (.seq (.seq (.w4 149676910898516742 46938488882269034 149395771011564850 67345995726520582) (.w4 322923775539225402 319545921201703466 104639767892920718 82969948543852402)) (.seq (.w4 205268966146639150 165444376106176674 47078130903226386 107605198288004946) (.w4 101870463286061542 79731728054685653 69879270598056554 91559419370079706)))) (.seq (.seq (.seq (.w4 244392703715247438 47078130903224926 383586641244137298 107605198108961254) (.w4 4157693897509711 3729674462107166 275782540970098690 358248176492544658)) (.seq (.w4 222157220195929898 97743734063564226 46938488877681454 149816454466176306) (.w4 91559419338361850 129129864688371022 358390735179292646 67344960766808214))) (.seq (.seq (.w4 105071498048117538 380204672037492194 56656315964263750 164175294584653118) (.w4 82971365936665322 205268734291156850 52716997717591342 107605515936535198)) (.seq (.w4 349072925090327014 39759700048288774 774960307176246 7388720388571142) (.seq (.w4 262975682905440454 104506542449164478 175572449892306822 285487917347439194) (.w4 149966202717671210 105061508221444070 197106793213267270 236940312740300458)))))) (.seq (.seq (.seq (.seq (.w4 124632522855613818 164173572522707790 170372412720615998 45816669010860834) (.w4 67910410315303918 47220272824125002 47783171242657082 221883613629973834)) (.seq (.w4 354167308976326966 167553076222952922 377398963478270622 62991520515066866) (.w4 341503683880224718 114494510451722878 377392671351047046 92823788108491414))) (.seq (.seq (.w4 47218950081030610 383731725234668858 52710688713019558 377398963200396350) (.w4 149509893659366026 129137063327239014 31742374911222686 234543523668103334)) (.seq (.w4 56648267183368858 86062410839820774 358398822426150214 166987317106378202) (.w4 376722355814869478 52717152465129257 184756421496482278 297026552966619001)))) (.seq (.seq (.seq (.w4 298153226177552474 317830851751651990 320673281549076978 37094745763941218) (.w4 363740615172489878 13167624883342258 8942463532207050 54818774372387758)) (.seq (.w4 94366274885453218 47078130910169818 357545034467445134 358389442217183546) (.w4 46515163760367778 47783171507430362 74945064373650762 109716367759574490))) (.seq (.seq (.w4 107605516132487818 286156022185666930 25371015336364854 132785822427710178) (.w4 102107214876840094 37087242405617914 247487275102962326 107455952224194346)) (.seq (.w4 377392151321578542 167840843326755466 70590893857147890 28079733918597494) (.seq (.w4 124634537262786886 98870218084124042 47078130896274850 46657009479657418) (.w4 91560699379909930 52716997718639950 373176945960749138 377392671360748530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 369509550911030667 55522968586882858 149398055986200854 101130826971158878) (.w4 286192644103408650 67907300644954078 100700552776059642 359243376205038910)) (.seq (.w4 46515163760367778 52708476530927442 49896003375533238 377390858682837654) (.w4 3419858393442670 298160592022208534 383580993036684306 279865005249499810))) (.seq (.seq (.w4 365715277793266582 62988248869963250 94509164190304486 46654775919584746) (.w4 14004808211694890 373177156658990262 177083244452580338 310822795445731354)) (.seq (.w4 136593130660238630 246221006845968982 234261902391191134 192888834576552410) (.w4 4434036199982122 43699812656415714 492591956558778 3025858147319830)))) (.seq (.seq (.seq (.w4 2744469072969818 298162606361874006 67907257661587710 28221145666618686) (.w4 377392138461315470 383585142313521802 335412708399713266 124633764149788906)) (.seq (.w4 149956092481962066 49896003369245022 46796647327147954 47501529026208634) (.w4 91560699379909954 77064583204111694 376687381588019282 377392671360748530))) (.seq (.seq (.w4 340381089950706030 370493360168046038 38353849647959850 33573478373589890) (.w4 149682700494635826 97041584248918166 50738194636939206 109425005705364798)) (.seq (.w4 46657009431677946 317297892484384042 47783171507425886 83116398582760778) (.seq (.w4 358398822425625910 92820936986133282 114501442326824330 373176967484476402) (.w4 243237947108567702 167841160805425434 129126897133977855 3307603822847742)))))) (.seq (.seq (.seq (.seq (.w4 37511099790196754 274653784846827798 149544870725353870 376685410250852942) (.w4 46938488877681846 77064712338605362 383583308064032850 376730460412383882)) (.seq (.w4 236555921745451585 246646500656485893 368947266486208162 301672131419898554) (.w4 46515163693778158 147423955762743598 297031268945953798 383725338318020286))) (.seq (.seq (.w4 383585146416474598 256076771519398215 24419146092715302 209210328874680690) (.w4 129133167585200190 262272845895893242 11470124634276674 276910073015505318)) (.seq (.w4 124625217263044910 56648911522044730 46657009316857150 383731166588634410) (.w4 149960357279113322 373170546704329366 11508573331853978 191057507885589305)))) (.seq (.seq (.seq (.w4 11474273625376950 334606503256068254 47783171237947814 110279150174405962) (.w4 245246354411030502 88319931558725514 46657009479651422 47078130908464426)) (.seq (.w4 107598906177825134 32863541440062759 119557774291180442 132791285949464902) (.w4 38358548528174682 262264328909292510 340940368800581774 170366021848466438))) (.seq (.seq (.w4 136594183073632678 165446600725043262 47641098034947366 94375449022629826) (.w4 371199701854396522 369654230997077054 376685616370621242 147433456268679690)) (.seq (.w4 82971520450496594 47220444601058606 167559690445194554 167692001033398758) (.seq (.w4 201371549726485142 142637841755348261 119567648435277502 158969137146298618) (.w4 218358381706944762 170372412758364934 203394086 0))))))))
def a19 : List (Nat × Nat) := [(65,41875103746992998955905505154667094032),(532,138552156946570),(2425,2920939359053222062827402248298513),(717,116972982026736175091876027),(1914,4685981954810795237393),(63,1225041225414058001),(2676,112163608985738),(1680,153542914242570017215881403),(2377,64306536330103457971185131179805384768),(1551,1215612242317083689278644414010301997622842097503305363418106494608850914419611355022788063242536763268306022420252434438)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 291970131031955517 236513912901408006 149959597380404102 147433847256844262) (.w4 82685347087849994 88315791222572618 91551172885678714 359243376205563214)) (.seq (.w4 46515163760367778 74945064146511698 166996547239216602 373177156463823858) (.w4 107734567008381595 247497144775804142 95915838888674334 107605515883186810))) (.seq (.seq (.w4 326301419545994591 191057851482972986 69878235417347838 47783171216704830) (.w4 71427107943023946 326340147454093678 369657284682124001 110270517310458798)) (.seq (.w4 196937203416762958 377113549827541090 336577506641256982 106193987931279510) (.w4 100983724496200762 98870157977782254 47078130904271526 46938488877681334)))) (.seq (.seq (.seq (.w4 46657009479648562 47501528990025002 47783171473605954 373167801971443018) (.w4 101017616121008778 2191822774010945 132789761160970482 70862440030865646)) (.seq (.w4 222303669887899318 170364235314959094 287040118651693006 98870157935970610) (.w4 47220500480199118 46657009479648570 77057140081100074 357548152913988510))) (.seq (.seq (.w4 97039926341339450 149403248541372574 383583106418019130 107605198304907914) (.w4 194010275289213298 124632522813408938 28781832473484186 37789186002059282)) (.seq (.w4 136586847005255050 317297681971878058 165440256989926122 149397411904424646) (.seq (.w4 56655572973194034 82966186096003010 47783171216180526 100983711642223946) (.w4 46796647327147954 373177156463045094 340769378670285466 39618958136773686)))))) (.seq (.seq (.seq (.seq (.w4 375135794629774198 98871296402729226 47078130898635654 46515163760367778) (.w4 357554878588324926 36241331371837754 149956762458984602 383585137827194330)) (.seq (.w4 108766411236903922 108445688900685397 32873222480268254 74936466080586) (.w4 297031316319053310 295060312615100094 340939883519083898 47219156130792326))) (.seq (.seq (.w4 46657421667140922 47359614463182122 357548152913987726 149957221962942778) (.w4 107605198304907914 299246403707808406 107880484178298278 108579949557390234)) (.seq (.w4 47219216248146446 46515163760362810 47359614463189882 74954423044083878) (.w4 354176826914964954 373176945974380198 166996547245642394 27521954124237810)))) (.seq (.seq (.seq (.w4 261984185579012110 2049380338697426 110131652654473466 98874513079470938) (.w4 82971520445252926 77057140024739118 322925485032670214 105202726436538922)) (.seq (.w4 369937286394874826 83116398332285082 149956504703272246 74954208386555846) (.w4 354176826914964954 167832738522409622 210660224153096842 317864750745854953))) (.seq (.seq (.w4 210618661594401226 47219216248146446 46515163760362810 47359614463189882) (.w4 129128473173494702 357548152913993730 23293482443147578 286193000571932838)) (.seq (.w4 74954208386550582 91560699379910106 354176826624771406 107598906177825134) (.seq (.w4 38211032589642390 18234195837649978 149677439498093063 46796647327147954) (.w4 107605326957980310 18227667381685083 83116398582767618 102246891287807286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 91559591078858902 149533987296314702 286194258879908662 52708476809980570) (.w4 377398383643797474 383583308362486410 12737535347040259 43699005166780726)) (.seq (.w4 44302246364513514 98875608286956257 82971520445252926 221911199914460462) (.w4 169101244113421521 369928894038089730 46796647327147954 102250348832556038))) (.seq (.seq (.w4 108724269068913722 376695597905420230 47783171507430362 52708541217441098) (.w4 373177156637362258 288339212926003686 288728994011746261 185285956569080634)) (.seq (.w4 136587882138637622 91551868689653762 286195461493425486 74954208386550582) (.w4 94375423411029466 377398383353857342 107605198310675082 55804718596136963)))) (.seq (.seq (.seq (.w4 124624551406536374 108724269068918786 322923603741836874 77055228765473322) (.w4 376695598077905718 358398977049954386 377392671351056210 158972056852859890)) (.seq (.w4 31746708426923710 377399281114484890 26361108129976970 181629247098258494) (.w4 2040695993336110 342212267726547250 23300066723433306 83116398582759802))) (.seq (.seq (.w4 149534687375197494 377392671159816862 142602667124402838 197810480590168078) (.w4 136587882138637458 47078130881462650 373177156463045094 196399167366660475)) (.seq (.w4 297031256061320426 32440706495489518 60028479555177798 124632523004642998) (.seq (.w4 164316027834663290 165440257057432378 149961572754858970 100983711642230726) (.w4 52708476809980570 94366215000369122 46657009316857150 47641098034939178)))))) (.seq (.seq (.seq (.seq (.w4 46796647327147954 383585146417129298 373168734032177638 341394239721220043) (.w4 162348030921744741 373167626122628142 204005185016242535 100700600044686534)) (.seq (.w4 46657421633717566 46938488877679914 91559689864676658 317579096762942798) (.w4 86070648702182266 162210763658822982 359270907057088458 111545057502108553))) (.seq (.seq (.w4 79590410803420866 320113642848322130 100701154096516254 83116398282081598) (.w4 109708241618404662 47641098034947126 170794633814675974 47359614463189810)) (.seq (.w4 373317125147797330 107598906177825430 11614117902853871 145738039451910282) (.seq (.w4 240171794678484582 163469953691489274 240456224484296906 19915675602847722) (.w4 262273374079231170 350647729513503934 47220500481640330 46938488877679930))))) (.seq (.seq (.seq (.w4 109708241793254706 47641098034947126 170794633814675974 47359614463189810) (.w4 166995967218886482 167841161144772974 350685920268069350 28080610064276145)) (.seq (.w4 47220354689993718 317577490730648890 383585120838690762 352443081336559) (.w4 4856171447779658 204008054138798674 306324495837372718 350657092575105058))) (.seq (.seq (.w4 317016237061247734 47220500469326658 53129877224359226 47501528735745326) (.w4 46938488877679938 110415717328815410 47641098034947126 106197372249515858)) (.seq (.w4 166990151838274202 348793382858591218 373168733971613674 297034687888007635) (.seq (.w4 167841161105444010 349486517556023946 46657421710656786 46938488877679914) (.w4 10667780539698 0 0 0))))))))
def a20 : List (Nat × Nat) := [(129,21270102383928393108889374868786978845),(2546,13691846794),(2425,356559980353176521341235601425),(2137,89732950422067499173634637428126204072),(2552,42374031010732265880595732080921935888),(2491,23295492566927698477107920151004098662886025846813),(2164,9408924973758686961802),(34,61964827817649526612025373),(2483,4315537240588906767445061597112766306183348254)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140361127987586765 226523114488922214 78840572871866 269310248760311942) (.w4 31886140009152562 383591541623427722 45680277060162210 109293326517734602)) (.seq (.w4 363879205046651894 86068746170214322 240171884734383430 107178291371641794) (.w4 355158106503320570 46657009424074730 46796647327139114 163468665330141998))) (.seq (.seq (.w4 91559689856817386 95917552603301198 109715680502023486 373311284174979210) (.w4 349568442736126318 349525055170612557 62418976863756722 166290600460229290)) (.seq (.w4 355156040795756970 224412619079359558 4858555118461394 47220500481640330) (.w4 82966370784576826 46938488588010798 105208430259668274 47783171476622382)))) (.seq (.seq (.seq (.w4 358392968671462730 107605198310675082 382456553528138823 47220500715873162) (.w4 47641098034939194 46796647327147954 166995967219017554 378242266324110322)) (.seq (.w4 297036109541386902 347415002176622606 47501528987669238 358392964376495426) (.w4 373170546509163158 260015883758118639 136172584789936086 331088422779162638))) (.seq (.seq (.w4 297317240901537898 358395786166733830 373176967484476402 136136108785996450) (.w4 371452118282076298 76633965538641898 324620210543994606 100699805673266246)) (.seq (.w4 47783171216704830 47359614463182154 46796647327147954 234549961629574994) (.seq (.w4 166988313783634862 170788157110393927 229757897946927866 166988433815965254) (.w4 275916483981254251 276904515321008166 303547284099246566 254106158977585189)))))) (.seq (.seq (.seq (.seq (.w4 26811790759494670 6685032850857654 110560401841004406 338263526076522930) (.w4 273945759456372414 46796647327147954 358397705792333650 107605516132487818)) (.seq (.w4 54825607631415102 234549145532565122 47359614463189810 355021251515060738) (.w4 47078130863639498 383583308170471250 119979608875771279 192885626350407886))) (.seq (.seq (.w4 38352174648204182 59469592502272970 105351731970771894 273526682410093610) (.w4 321943732878513830 106186583471105422 58618712286759034 357545025877248814)) (.seq (.w4 110409987735095610 109289817579785134 86070648702182210 162210763658822982) (.w4 167693813711316938 183004243361868142 29492931809477494 160236165426646362)))) (.seq (.seq (.seq (.w4 40885561301078482 636679541294182 101685698176685734 59472603551173702) (.w4 301391760175074230 47078130910168706 46796647327147954 317577477669850178)) (.seq (.w4 47501528987669238 358392964376495426 107598927456709270 273952245136394859) (.w4 331650023847960946 54825607907058498 105212080874652990 93848426394495342))) (.seq (.seq (.w4 353465859224445301 46938815069102870 165303337690924338 86070648702182210) (.w4 358392964090758470 47219100487984526 107597020665546042 147530936195158666)) (.seq (.w4 147848212722948482 166996735954330386 346292349216131691 109573233581296554) (.seq (.w4 204002419107759386 301540864506799938 93804802611291062 317014527721547150) (.w4 47220500463428418 47641098034939194 357545034467445134 354167317566523706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110415717511533058 167841161148566446 338301021292145006 377388213069618901) (.w4 217060868763232918 151508538461062158 345443350145076426 378381007480757978)) (.seq (.w4 165019723868867402 378519700822887482 84093864372799702 47359614463182466) (.w4 220896561192963138 162345643106964226 46938488877688778 106197269112882482))) (.seq (.seq (.w4 354167326156719522 107605326957980310 111546135510690311 94509661561918090) (.w4 302386041980259486 383580262912826550 382598819154334362 42863160594895498)) (.seq (.w4 239887686980927686 45954296924282342 31877107691752366 166996736023270042) (.w4 115201500592511651 378516337849080482 166996546988608518 9086043395697302)))) (.seq (.seq (.seq (.w4 239927329359466534 266769887345577637 34136423756408702 639853616762922) (.w4 278035388895272662 47218975744000258 46656395137713466 166988214981690666)) (.seq (.w4 383585142066194798 326019729697053743 34273021016610246 111957911184279610) (.w4 360358345536769098 349250670988820730 20907993199347506 113649033048172414))) (.seq (.seq (.w4 104364168623623290 164455128934713674 79593275556170810 50737997080372086) (.w4 46656395137714518 47359614463182122 171213895636290626 358392968492689522)) (.seq (.w4 46796647327147954 85086135017212718 354167326156720518 31181125632468178) (.seq (.w4 373176967484484246 79457789626387442 79457983868733651 47078130881470834) (.w4 297312950235637586 162345643106964226 383583308170471370 278871756354657327)))))) (.seq (.seq (.seq (.seq (.w4 64812802736463182 70309231313619274 164455129117688066 360924804459079858) (.w4 319406158849840806 50737997355883566 46656395137714518 47359614463182122)) (.seq (.w4 234549145513823298 164039393286490502 364304213641208066 162345643004863886) (.w4 46938488877688778 47078130910168370 167559496997349202 383585146361162094))) (.seq (.seq (.w4 255374260974823943 133067718542689230 40608024913578974 65093066522035254) (.w4 257622525933060102 110132103655656518 237777801536146330 106188580631554498)) (.seq (.w4 119838609434675414 353466812792251150 378516977771810850 50737997080369286) (.seq (.w4 62840763965704534 47501528735745326 46938488877679938 234549145513821490) (.w4 354167326156720518 297312950235630598 254674808472146690 166995967219012098))))) (.seq (.seq (.seq (.w4 167559368344277662 259988878109903858 147572321346716954 331088422779162638) (.w4 358399565705580650 166992801991953414 373177156463831526 253398975457307143)) (.seq (.w4 151476739829861362 174445068258970238 2189447626032038 108581834964795614) (.w4 78748846231332938 108304655161297986 364304213628364606 358392968492688782))) (.seq (.seq (.w4 46796647327147954 354167326156720942 93840004220654218 147572342784073977) (.w4 93811640005634558 171218706091681598 100705444976601202 83116398282081598)) (.seq (.w4 162210763658298678 167841161130873350 254711057812360178 15129780361953749) (.seq (.w4 194861723490124874 316732949606370726 179940208322347914 121671323502182638) (.w4 125189773468046294 79589465738906710 204010669743606762 347447850101711754))))))))
def a21 : List (Nat × Nat) := [(2390,4422060527645530871329172861722629),(2491,61964827817666024655290397),(443,15274872473064937046158),(2156,2810220599321575396133021894779760552618057732),(1521,940910596906454230461395509277),(1973,2596457951153051731286866631303180),(2718,4868273528649998153931663599714333),(2688,4868273537112478904744869859115055),(2454,326704306716880299521392408070747505025053),(564,1064705511587946939055372091438),(1803,5172556727121795090258780739862574),(1866,18963676295621784231950),(666,42374254127135985939004412920378949661),(1809,631425591069943663727041052701),(2468,50244885318193290011551690215620635628412658027780678092700560686780915442700535945267347026280154588038638227384806103091454977911424253958)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95914670730847889 96476984978115374 83116398281557294 254667854624392502) (.w4 47783171476622382 109292411582350666 86070648702182210 162210763658822982)) (.seq (.w4 383585142121506762 107605202595943074 38632902277768851 147708334112702950) (.w4 194718434850574202 105485992493385326 269169309460539242 95914146713111498))) (.seq (.seq (.w4 326160565974009474 354167343337114154 16541454553911814 70452719067406) (.w4 156856777790661682 331094006030601386 373317576123819978 16576961359580146)) (.seq (.w4 107182611929175065 16540810451421438 42580398371447054 326018393925157874) (.w4 156856721955951014 144609283537709390 124205345645071530 109287871809922706)))) (.seq (.seq (.seq (.w4 47219499960705842 47359614463182138 254675422464255826 166996418139589678) (.w4 167841161148574066 197394362807395987 106329206173542074 290422641552591798)) (.seq (.w4 86907471480036834 63966977400702370 354167326156720858 2751688955989038) (.w4 158827107078176770 107595448523886954 58101104599574898 18929765576282057))) (.seq (.seq (.w4 322649030833411682 106048886734785462 70590899289002818 319405368406511390) (.w4 5847913866010894 29062293493186638 41595515189535794 156856721955951014)) (.seq (.w4 87477413887804190 331088422561580418 297317240723017834 67916440359086194) (.seq (.w4 58618712300783178 46656081603921214 47359614463182122 358392968492689234) (.w4 373311301176597574 167700423656279026 382746436907537058 124766895197200850)))))) (.seq (.seq (.seq (.seq (.w4 100700600001700626 46657009316857150 46796647327139114 234549961629443922) (.w4 383585120838683694 101966713685575991 46796647327147954 102002778521806674)) (.seq (.w4 136172584520064481 101974414330241294 52575358523351238 100699805673261366) (.w4 47783171216704830 47359614463182154 46796647327147954 254675422464386898))) (.seq (.seq (.w4 107598905982659222 273806687643347310 47219216248154506 47501528987665722) (.w4 328527901767566658 23573896638565310 297035576662887402 36529222998499806)) (.seq (.w4 71991148866897178 357545043057641510 106187863084435770 383585146416463922) (.w4 275186284622326246 30336683534779554 276619539962594102 1768884686094534)))) (.seq (.seq (.seq (.w4 8382094958723978 316770024021496474 316734156435171841 383585120775242634) (.w4 297026823816651231 151508353892680358 167841161081196134 112775223115582450)) (.seq (.w4 271976907894228430 33144995013394662 158832582885049166 260865999541567502) (.w4 36522892276211390 114915550148494618 305052021546749026 106197269367563674))) (.seq (.seq (.w4 47078130863638090 317016409053924386 354167334746917262 383585120824922626) (.w4 107605198304907938 253399185877280155 125053215153130746 104500688315942554)) (.seq (.w4 124907911908630790 79598670047422482 46938488877681586 317577477669848370) (.seq (.w4 47501528987669238 358392964376495426 167693813705550486 382458008678271986) (.w4 338696184178219126 47078130881471298 234549145768372050 383583308362486410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 238201418371736987 13440484155662098 47219216244345802 166988245046461754) (.w4 271028502060018150 248613973660867697 20767273026256902 172336621530451366)) (.seq (.w4 279863764924956942 360362064830858190 247912274811750194 270993772662687954) (.w4 101685388811242390 45954150913610306 125189773505800210 319406158742752342))) (.seq (.seq (.w4 69877891769768142 46656395137714518 47359614463182122 234549145513823298) (.w4 164039393286490502 364304213641208066 338695703012512258 83116398475420726)) (.seq (.w4 47220500435895606 167693830863783226 373177156658991754 87475887812742130) (.w4 354167326156719490 107605327111333834 111084603930519918 31880861528689278)))) (.seq (.seq (.seq (.w4 253827600180252034 364304213641201402 47078130910176666 46796647327147954) (.w4 358392968492689234 166994983757486602 226210665171856022 383585120520569706)) (.seq (.w4 372040648147633915 360924435053217530 319404633943640318 279584106621243166) (.w4 158827107035325490 297027871626826094 147854835534073954 47078130913060250))) (.seq (.seq (.w4 354167334746917262 326169250687685122 107605515937192458 338731338361279114) (.w4 124770602042204993 47219156361750334 234549961808217402 383585120838683634)) (.seq (.w4 104364692595059271 83668490526854070 111120345546957642 356428514826718686) (.seq (.w4 171217383203348194 319413975656900458 84092197679074226 91552809306490498) (.w4 47501528736793934 85079181263701314 47078130896282834 362894987720854498)))))) (.seq (.seq (.seq (.seq (.w4 83116398572013758 166995838262379830 88351242174802406 264517009176731097) (.w4 31881660473871698 346257479548211850 94516027528128714 366137799428349278)) (.seq (.w4 55101971604774978 228634541955550218 204007336794457474 327147627023636602) (.w4 76352160050259054 162203028456932886 331650487719891462 107032296604764550))) (.seq (.seq (.w4 243690334855439294 357545992538884938 86484614714689850 358398822425363758) (.w4 373176967484484246 111079703363259378 108586512197552766 253825285266413702)) (.seq (.w4 110551992275642482 47220500465657930 46938488877679930 162345643097523506) (.seq (.w4 338688135347382218 166992801980688966 297697376451766934 158971538195163318) (.w4 297031256061186466 78752728751607906 326170749612919778 83116398341069894))))) (.seq (.seq (.seq (.w4 358398822425625910 167841160897303178 82270211534989678 217233289147521454) (.w4 63270758903518858 62426274035468898 273809828136162038 317583894492292014)) (.seq (.w4 58618836875675530 96476984978115290 47501528735745326 46938488877679938) (.w4 162345643097523506 373317576034691018 38218157761727474 9077621944424746))) (.seq (.seq (.w4 167834550940410138 42544824325450390 31742765673284830 112802048274400410) (.w4 115197102512082126 105915935874029866 309840910075758878 46657718218987626)) (.seq (.w4 67907266251785514 354167326156719898 373170546710088774 137300030735295079) (.seq (.w4 383580301871615762 31745929943290506 78102036025394 104505640533696762) (.w4 76523970 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2250,309517049934593527106500812817),(1755,4868362680282870083397697691320458),(446,7140259921922654785030411734646864),(1809,77078319222405232388554816),(685,2832537684887026006435570308365373094841417866),(2201,58129214066578423269181922460604869834070874344202384487590488271949993992221),(1706,345768760017295687183944098715204797571089),(583,240789923072746092473106289041770357796639557387689771320479506966328228783497130596832326985043027263494)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 9084897434470685 47078130881470746 71286885997422418 377392671360748462) (.w4 373170563880391330 113224651789474475 374724156566863878 79317053007791258)) (.seq (.w4 115197102512082126 102958928326102138 321518080097193030 197672496285292010) (.w4 297317794817446658 96480554152831090 95915250521541550 71988662004288218))) (.seq (.seq (.w4 357545043057641510 354167317566523706 254675422464381442 166996735933353006) (.w4 171112989673990630 270011105612732509 47078130905712942 109706291703122486)) (.seq (.w4 358392968694532074 140494005933123410 339248349312652702 41739181848206454) (.w4 47078130879631794 373317125042939730 377399281113704814 20759241259389363)))) (.seq (.seq (.seq (.w4 330385332166922138 43981064566542314 256916291435430242 47219499813379126) (.w4 358389528402658618 373176842930421810 12495569701120662 212405815551649)) (.seq (.w4 43980467408015822 349810885184661266 145593900253259398 28088066072711218) (.w4 107598906183581746 140350841596875418 194711549980246502 133489510002004426))) (.seq (.seq (.w4 254947152294782738 31737435671174262 152071303747932134 47078130879627618) (.w4 166995967114028882 12502158372448626 344606320929866977 115335636882627702)) (.seq (.w4 358388394308734110 383591417069251046 183036685308760714 42714710363020162) (.seq (.w4 41454738766626822 137152872270866734 91975322348621586 105072099356641478) (.w4 66360962172004314 211037665858230482 170790158403176598 96480592808450114)))))) (.seq (.seq (.seq (.seq (.w4 50737937169589042 86062410839819906 162210763658822982 254671643075744262) (.w4 167691932224785454 107598906183586458 264624608101607790 43987175997639654)) (.seq (.w4 106196513446109426 47078130875959178 377392688212944722 383591412774408842) (.w4 254102654321859939 43990895439323386 374722867907599222 122514404177677210))) (.seq (.seq (.w4 102950441363512674 125330021329865798 321518183141019070 197672496285292010) (.w4 297314762711831298 96480554152831090 86907531563438846 47078130907417254)) (.seq (.w4 47641098018031614 46796647327147954 358392968492689234 377389750527925318) (.seq (.w4 107598905982659222 372184249070233966 171106697803926914 316733495314026545) (.w4 166996735893115646 152076913158818487 383582968829120102 44835568493499018))))) (.seq (.seq (.seq (.w4 111115766811918930 96479063804152930 96515828969843350 28081580955471465) (.w4 43955961606115978 330245380799136962 167559496883569818 297001364373580146)) (.seq (.w4 330244440191607958 166996736023275226 336302285367584475 167840134420697314) (.w4 195248761386379926 269871824060350886 2182403921347614 111537979285897898))) (.seq (.seq (.w4 106056377019206814 47219499754788718 254675422643029306 373308840071203886) (.w4 166990151838274202 322326978327161494 163049343373613130 63272953631807518)) (.seq (.w4 67907266251786850 47078130902304706 165298355625469778 373168734172417058) (.seq (.w4 382458008415742322 321377389791349310 47078130907423554 301256365901686610) (.w4 321412522689497510 129552768628365381 166996735987879494 31877296669235271))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211318874380358 383591378495143974 28926400959122103 43988898279530746) (.w4 129837005269042194 383591541623558810 258605337993777802 167548952698618094)) (.seq (.w4 218638631527230102 218675968751636070 28922569785809817 43981820173418514) (.w4 115056352061365110 115197102508805326 173462229383977030 105066975637081034))) (.seq (.seq (.w4 110552439166282142 197394139371475486 297314663811061850 321379060544645234) (.w4 47359614463975794 95915319241017226 47078130907416346 358392968492689234)) (.seq (.w4 71286886016162314 373170546710090394 21470920634633202 45680720575930374) (.w4 125331369909748598 373317893951400422 125051174829982995 44825858902924630)))) (.seq (.seq (.seq (.w4 166985887030248722 29492755558935190 110691402568113494 45672705955400902) (.w4 330769676953266838 37095497520710878 269302040815534982 125189511464423642)) (.seq (.w4 318562524025652498 50737537540761450 86062410839819906 162210763658822982) (.w4 383590961942432802 318597772922393250 305337224506975409 47220354428504674))) (.seq (.seq (.w4 137257090750285114 112383078601402706 104368412111604322 328132789335300194) (.w4 47078130879636290 78612493739561478 354176826646793138 373177156463037486)) (.seq (.w4 258858128927959410 249598212652602450 42152190111714794 167700234569449482) (.seq (.w4 256963175454151306 9503545197661433 349814196392364982 372187784937542018) (.w4 27796996366730118 254109268314357762 1761557313825102 373168734233891466)))))) (.seq (.seq (.seq (.seq (.w4 12884522021978903 278731658729030794 297037208740233218 9085786663100158) (.w4 83116398354960606 358398822425625910 166990147388774922 377392697130554010)) (.seq (.w4 216387652139191282 339250934781250958 297033665642437630 31744320437944322) (.w4 27800535214925586 47078130893389874 71286885997422418 383585120838683618))) (.seq (.seq (.w4 351954396104559602 110693253946611641 47219950955463586 46515163740177722) (.w4 234549961629574994 297001737834015086 262696471308865954 32870267332137410)) (.seq (.w4 115053848095303174 347561967162690766 237920029140125882 219342517473314754) (.seq (.w4 364305008172010438 162345642986117218 67908765218049070 358398822425888062) (.w4 166996736023267458 351952557854632306 31747472727416105 151794480087892018))))) (.seq (.seq (.seq (.w4 351917910113194210 109708087029212822 364305682410179590 162345642986117218) (.w4 354167326156720806 383585120824920042 351952557854626466 372189352518295213)) (.seq (.w4 137433896177576294 66368465453124730 219345395098782790 108308614996367978) (.w4 105344409096886370 47220354428503946 162345643097523514 109712644134741962))) (.seq (.seq (.w4 97744524372150250 166990152039344614 347589695715748206 172060738552143877) (.w4 8374853393390658 373311283845596022 276619736536689302 293937092855401514)) (.seq (.w4 125326877498870854 8382094958732438 171069601966392202 328132789335299950) (.seq (.w4 67907266251793218 354167326156720806 71286885997422538 383580078225688706) (.w4 373311309766535534 125328569687647343 208768350 0))))))))
def a23 : List (Nat × Nat) := [(2346,190086924311073998252869668587050761456595422253801489),(1837,3204937659346792884244122215596049),(694,41875570512307482004003276054189580352),(197,1509861515555983208876516178600658278894474075449003826535253517090833),(2433,1186319938275485729082968248419070089999027651603687071457951185346576),(2469,41875570512307482003881678864250576960),(1808,2832499566447446654889136051270806799200124939),(2331,190087381231075044036551521465601086282099713087234065),(1592,37636499655395838096654141507618822938483361021976)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 32869103652903137 151927091734315010 108297551002668650 226141665503816046) (.w4 27799470051497697 32870623848893826 28077182858625026 27842544411149190)) (.seq (.w4 22033631262744317 316310758614567994 27797301385437606 248613660090762470) (.w4 32863503015550518 31744320180650614 102954963946379546 197249613773605958))) (.seq (.seq (.w4 364308061910276186 28077182919576582 82685346774582598 47078130905712202) (.w4 358392968492689234 71286886016162314 347554210419641314 107605202605648358)) (.seq (.w4 328169734607284590 224976629739356357 109293275044578454 31173592367832586) (.w4 211042574778700326 14848808078216134 37092018560368642 2182403902473466)))) (.seq (.seq (.seq (.w4 67915851951574222 109712644004186790 301258556072593386 358392968432658070) (.w4 91551172885678018 383590832842016078 373317576123812850 329786000594113178)) (.seq (.w4 28086193762275778 2182403887408470 94368443861897442 377399281281866822) (.w4 127264754850140834 301258556089117302 47219559885514390 47641098034939194))) (.seq (.seq (.w4 166995967219017554 219701626899442 306324495703154938 124764421236662674) (.w4 358392964197851422 166988313592402586 106756795091495574 82552653950552322)) (.seq (.w4 232296306340596806 60167301447753970 302376007779424110 67907266251788322) (.seq (.w4 47219379481676078 46515163740177722 316029687332939602 105342063755601610) (.w4 306042771890176698 151233368523084294 167553097496861194 166996422681897622)))))) (.seq (.seq (.seq (.seq (.w4 159955909081402354 70581534654470 297026613236793534 298152599146799622) (.w4 162349796002696666 383583239629246978 167834572472789478 206963724771888114)) (.seq (.w4 76631792236431022 298866718801725706 151086308803420446 97745688502936058) (.w4 354167326156720010 234549961629569538 383591417260743750 330630528547492490))) (.seq (.seq (.w4 11614178020625386 59048441189311282 13444255076784334 56651467242934322) (.w4 47359614463182466 106197269352878594 354167326156719522 373170572479892402)) (.seq (.w4 124869692052017802 366412935280271794 166985998782507522 382146728784761506) (.seq (.w4 106337249875428618 151511596610824430 94514485549932794 37095991517718702) (.w4 106197372109128582 167693830891186662 327261393047851658 58618836842518734))))) (.seq (.seq (.seq (.w4 47501528736269630 327331601978033474 378694493123448297 269312542266302713) (.w4 382175533840535006 327296584809382942 106197269352884738 354167326156719522)) (.seq (.w4 167841161148566450 112777460738232970 225394465689376718 226238731617373238) (.w4 42576481133200290 78611875220489126 326025798552059906 297031316192569518))) (.seq (.seq (.w4 378094782221852350 105353557160824002 254675422409853230 355017472030352594) (.w4 47078130863639498 167553097496078162 107605326958766742 45951762846092235)) (.seq (.w4 383584652481334890 276348114330292874 94509172966236410 378373705992972910) (.seq (.w4 377399281114485386 36529072938723843 2182403902481902 111537966469809402) (.w4 254667726084181194 167836612517766354 166996547245640690 260020977572678603))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125335832277090898 383585202124948762 260052790243568102 103796421010331469) (.w4 209950244580301322 277472885421966249 45958724919565986 125327684724138266)) (.seq (.w4 377392697130554010 13874051352072842 109290242720076242 145882444933178170) (.w4 641253681464526 9078519579614494 70299777935805930 69880357145219298))) (.seq (.seq (.w4 47783171216704830 358392968671462730 373170567983208970 9088177887357590) (.w4 358392637764603358 325993819349002902 159954844958000350 31184711968693214)) (.seq (.w4 251052200816738562 198935659022197109 234689453721460326 46944016490368006) (.w4 58618836872791346 47501528736269630 358392964376495426 377399281058382726)))) (.seq (.seq (.seq (.w4 116888885842319887 301671096453107122 158832686182898586 297029774310837146) (.w4 276347750274902002 41449610753281058 69883823157874074 73397394097374526)) (.seq (.w4 83116398282605902 162351501146654006 166986135917242314 167841160953139870) (.w4 279409530510707698 317585122834320282 235391032140832430 262264328909292610))) (.seq (.seq (.w4 137293240337891586 69886773718885874 358398822425888062 383591687525704914) (.w4 167700234430386850 107313659112952458 203155670433602666 137012087537732642)) (.seq (.w4 209919655770924906 56657269599176334 47078130870977954 354167334746917262) (.seq (.w4 382173618477797890 167695875247250754 373168734032177814 372183623293240963) (.w4 137011756762864234 47078130881466578 354167343337114154 373177156641296902)))))) (.seq (.seq (.seq (.seq (.w4 24840919734391434 30751156561977726 346574026050307222 317296002785287274) (.w4 251009049316235882 91551172885678018 162351501147440462 31739518625589194)) (.seq (.w4 383581130539731938 166996418195565030 38358149141006523 262267644592849866) (.w4 70305636084163386 372182686822764006 91551172885678018 162351501147440462))) (.seq (.seq (.w4 263542610147485642 166996418195565206 223426833999112531 263531915515078994) (.w4 89158927641019702 47501528736269630 331658828773393730 383591412718443018)) (.seq (.w4 211562818278026 35124575729949302 113652683743494738 44832047913052106) (.seq (.w4 31176873503425542 377399281305848918 340767806768222858 342485938486051938) (.w4 264242445107928310 237918766617136162 31180515600041726 36240871962119254))))) (.seq (.seq (.seq (.w4 114915679033296122 67913880562371786 91551172885678018 162351501147440462) (.w4 97752306990393290 167553097439451658 373176843126385302 107320225828672138)) (.seq (.w4 218504642366220274 67910290107203738 354167326156720066 107595212275394506) (.w4 125299485189679470 322221664353983554 45959335062084830 137434785347866218))) (.seq (.seq (.w4 301258715248797522 383585146608489098 280005695285070834 24145367689265390) (.w4 358395674286296450 251045591189750662 129698140675055865 382182771043146718)) (.seq (.w4 166996547245642402 344595905835080671 336292965050556666 358392637749661734) (.seq (.w4 336332534701173398 382494405312581153 43418797243699245 634360268528534) (.w4 105491228194183714 164914183634486834 0 0))))))))
def a24 : List (Nat × Nat) := [(694,623994626288227468785854005312),(82,23204148713227405543960493301036731766436511735825),(2715,76776087785515972597637217),(2690,42208100627662870089638710901003903006),(2688,628949711138946863460749008913),(754,5111751588272175718862589486694447),(1491,91057270067300387288438432339059540032),(2470,343044507239934502101763663375003791663121),(1872,2832537684720142278307329102199945320578007057),(221,5111751588272175786419885183868992),(326,23204148713231393369942046132535676575439405826065),(1783,23204148713231393369924714972428430137556694999057),(2389,2810220599321575430798366453166231919117598737),(2717,7564065885814505603118),(1171,51228148800714498837946527336936432028779481546856723926846973732127609740858652612952092)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 87475888981485553 218496056921492486 336295438959315094 69877891756006366) (.w4 358398822425888062 382173618424587474 107605515937190538 273525616323570030)) (.seq (.w4 49620841945436774 322220401925494806 69879429362419894 47078130867439738) (.w4 354167343337114154 70307569144762886 45918001441475570 238311413378653150))) (.seq (.seq (.w4 71440352347186 24145367924022378 113646889823699974 115197038087441614) (.w4 31185025317411806 331655663386430410 167700109994560218 212270558594017942)) (.seq (.w4 372047141822070926 167553076217191458 247598906778260126 171353357616749430) (.w4 35123686535009082 43986351561444386 257619978909189174 20900781922387190)))) (.seq (.seq (.seq (.w4 167700423660212874 165305256432472730 108298474690254358 47220148340326994) (.w4 47782617207342394 46938488877679946 358392968671462706 59466203912933574)) (.seq (.w4 166996735967170010 213718957838207463 298155090013914878 79307389507407322) (.w4 315748212331448270 221032836249882826 106189937804257086 82685346821514450))) (.seq (.seq (.w4 46656347891893566 358392968671462698 373176843012086282 61338066639721122) (.w4 107174902653592385 297031316367944014 373317894143413234 347310058792888806)) (.seq (.w4 212452741424597 109987234087370762 348821169962294170 347273087593030466) (.seq (.w4 103805079736223702 234549832673199422 242711438752426610 297031320477176226) (.w4 109709388664874178 383583308170990238 109745178449095022 269163665752794673)))))) (.seq (.seq (.seq (.seq (.w4 53559945466285854 47502250381609098 50737593339675970 162210763658560830) (.w4 124202347774288142 326018393953214114 331094006032306598 315896960030016390)) (.seq (.w4 383590961784360106 167840843069723274 170936389231740323 62843628910352410) (.w4 255941699212086278 47501528736793934 46938488877679938 234543974623806770))) (.seq (.seq (.w4 32863107847619358 158972942389150770 358398118284038562 382316271314600966) (.w4 166994670125515654 167834572674509286 255969590604802414 106331212050534265)) (.seq (.w4 339535553837864974 67910251448697830 28087937255933246 49611263908059890) (.w4 71371876011466 297031316192568370 315896959921759426 147564362828419178)))) (.seq (.seq (.seq (.w4 166996418387054702 167553101791701654 365709552765142203 194994236158839758) (.w4 94509378851112434 124202347496804450 326018393953214114 31741150642774286)) (.seq (.w4 382317903551997622 315889804785028266 46796647486916302 354167326156720010) (.w4 373168734233896906 330072367538705034 116891548919595246 290415520336776590))) (.seq (.seq (.w4 166990151683745254 46240323627625110 114915627531701446 72416290649607266) (.w4 70723089793092270 213857251707128782 382457399620211310 363883830785679490)) (.seq (.w4 319554142029289846 204848411577623362 325044931348073278 98870157994173870) (.seq (.w4 46515163732577070 357545034467445134 162201383449856314 325887775449354758) (.w4 47641098034948042 354167326156725318 107605198108957194 330773233378339478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 297026553129010398 1759629024632922 383580301815514126 47398471107684838) (.w4 263962223943556845 298153333459063510 167841161148563714 43846639558300314)) (.seq (.w4 276198263670122298 269583288298836762 160515995413979142 218221986413740426) (.w4 82692338938478734 34130286310662426 262264328915584102 151648468630700290))) (.seq (.seq (.w4 358397959402491086 47218881234143786 166992187826439482 373317576068508310) (.w4 278630164476144102 104500920481030977 156721683987114318 354167326156720066)) (.seq (.w4 383583308023408586 247209475439825562 151928392934034782 218216849434811898) (.w4 156720258071592998 47362358932605134 82687099354808578 115341529579063450)))) (.seq (.seq (.seq (.w4 91560673612861654 47078130860754254 167834572453128018 373177156658991754) (.w4 72414923575241074 367259554816792614 88033852620080686 105202786729657998)) (.seq (.w4 84093666559592330 331650487689219134 47783171506644014 47078130896274762) (.w4 377390858874857298 278839515332291222 298152422780378598 167841161148563714))) (.seq (.seq (.w4 62991599083226699 54819581799639418 77486795668653374 345768212944718818) (.w4 80283777967289 56655903594056774 1759629024632922 9088118714074126)) (.seq (.w4 110271646864187674 115341529579063450 91560673612861654 47225199130903886) (.seq (.w4 383584974792099130 373176842930426530 30892508066908231 107312758166069254) (.w4 234549145694052086 5418648853742474 151648606070972666 47783171506644014)))))) (.seq (.seq (.seq (.seq (.w4 354167326156719434 166988549776023834 373170572474132850 37234253938272918) (.w4 6685033101983822 110560633769238390 218217669795978990 77479812285668510)) (.seq (.w4 1619454144619730 280006297616449774 358397959234850410 47218881234143786) (.w4 383583544567989562 107605326957980014 258577818134844066 317577447786220522))) (.seq (.seq (.w4 67908722329983042 354167326156720066 107597771984676810 218541841132628334) (.w4 151931189041899233 218498324411520858 257762223980742986 84093666642690202)) (.seq (.w4 85786657024444786 129838878121861490 358397959234848838 254665939069897258) (.seq (.w4 115345180036236606 377398963286118914 107605516128686754 212161765878309235) (.w4 36521788704758758 297035662624493378 31877090512412438 115338999603859050))))) (.seq (.seq (.seq (.w4 91560673612866770 47225199130903886 162207113222358330 166996547245640690) (.w4 74567072909693602 151367448762063173 32873372878575902 315603819790009162)) (.seq (.w4 344884957216448762 37085060475198950 634674037457798 166996418047843614) (.w4 275185193756732054 250450819760200790 234820501495153498 156720257813381262))) (.seq (.seq (.w4 31740484840261838 167548257190088742 373170572470332054 74383826986308234) (.w4 106327565693423822 269311601514054918 145461293137986218 77479004631141854)) (.seq (.w4 91560673612866770 47078130860754254 110270096462653266 383585120709581894) (.seq (.w4 308257442854545778 372749867317142370 173463097170267794 31315094353415146) (.w4 13898250126688258 0 0 0))))))))
def a25 : List (Nat × Nat) := [(557,60453412266213258812326026),(1508,32040223973959370811875340),(779,5152356033952484313520146112577595),(1809,9298221972622501036096),(1152,631420754038468106705863188544),(336,25922866926494391938363025934585667601),(1113,272257466474612169527161538688913569357829),(783,5132034005129640782079274360373386),(402,4722875442957006381073),(2456,626459624447943150644304773258),(529,584368151954772027884109045824),(1666,321259788988226147665749391409243956445201),(98,971899913060184649737040417576875655700931032413013123069447336307000302661301023522112875701043973564469001974258115992034753336907055562252178214247996956890292618928143)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 279444232520270217 297029774299178758 109291093171970874 38352320858233750) (.seq (.w4 262264328909292510 63967320972001538 71990019213821246 357545043057641510) (.w4 354167317566523706 94506329718460934 166988313465652490 167693830881487218))) (.seq (.w4 45428146466663062 383591541468503997 49646663340826559 373131772507793773) (.seq (.w4 49480614261000342 71461639755826559 373132438248040813 167557649092547358) (.w4 115662548118446895 115302712780983505 166988531513135754 166996546994998463)))) (.seq (.seq (.w4 114952439699901623 113613849839865029 166988836454240906 125085538870922715) (.seq (.w4 125295362021068253 377391377261367946 377391420210385546 125936384777948671) (.w4 123747267024981485 377391407324697226 116922764538711539 111080635374963965))) (.seq (.w4 377390969226236554 123966059939138651 373132820785334601 77205899467393186) (.seq (.w4 77654278222022803 373132610051975533 70169025034028742 70757930839214027) (.w4 373132429657844077 61161825788594146 110730315045308107 119806170674433101))))) (.seq (.seq (.seq (.w4 166988608826741386 117492135468764423 119603197840264517 120087924628065617) (.seq (.w4 166988703316284042 120729097703951711 118821248578161965 377391252701293030) (.w4 120869835192438115 119102792470302061 377391214046843530 120300464262384959))) (.seq (.w4 118117539661548825 63695100622907878 49083696207529747 373131768212695405) (.seq (.w4 63413625594939138 37120644634806027 383544903493036693 36533083089895486) (.w4 114108014768981007 147673262619693105 166989545155564170 147603537028747375)))) (.seq (.seq (.w4 317121507837153617 166989223190827678 138039808787779395 112487868328643705) (.seq (.w4 166989184345549286 127337338686705439 122480998996971333 377391317129204362) (.w4 377392671130684831 137048225392267051 354563735588251481 377391733957168114))) (.seq (.seq (.w4 127484497151299363 171456313253497453 373135500841003378 167693490244127306) (.w4 354767307604529503 111500266243435157 377390982111531658 121707839147248743)) (.seq (.w4 128954442424978821 377391514703735270 166988978202579594 129870613479460447) (.w4 130080608619794045 167834184817682918 89054929342206263 144999237456039973)))))) (.seq (.seq (.seq (.seq (.w4 145702912208867978 166989171491574410 146202583119990547 146406629715415093) (.seq (.w4 27244408992803302 27409461585543943 383544899197938325 169811484717847238) (.w4 27972428718838491 383550014660094613 169389272252912330 168714212041462479))) (.seq (.w4 383545809758792341 166988445536060298 112144110906281071 133317647965425349) (.seq (.w4 166989107055530634 377392671127146199 134239896598646463 133739890691215073) (.w4 166989055516322278 133958421621673639 117836056094903569 166988900882688486)))) (.seq (.seq (.w4 127062284685839895 122058619028180649 377391304243909258 131277988364324243) (.seq (.w4 14538317542005269 373306618446588274 133529788180103571 131347327423418057) (.w4 167696071555525094 373315118397756066 131700200829788287 213046486312753061))) (.seq (.w4 340695392545744337 143591798147977193 377391969983900134 377392671136321535) (.seq (.w4 128181763617624023 131769389760581181 377391961382949514 143099937397182455) (.w4 123325462385856361 377391342899794570 135359375530429879 113192260341010185))))) (.seq (.seq (.seq (.w4 377391033652712074 118611614400547991 142325165243699181 166989369056930278) (.seq (.w4 141833300000804811 141902935402811357 373308233472911846 377391115214104942) (.w4 115944023095413987 149996074544861349 146547594837037321 107596405218191846))) (.seq (.w4 88914191853717875 151194830860393365 166989631058186890 152676507590365375) (.seq (.w4 149362310244405481 152176969621252582 166988849375062502 115233914676874727) (.w4 149861757836660897 152880738667401441 377391875503270374 140425925115940775)))) (.seq (.seq (.w4 373134456971923261 373132296795522914 66746788940941158 373132305385335154) (.seq (.w4 66324585065809774 383546866638727538 166989656720638974 148172907958800599) (.w4 94050436960029053 27666621409102834 373306850387004402 22071993720930923))) (.seq (.seq (.w4 151328653642891885 166989665418056330 153380195032797407 130221315847425633) (.w4 377391411625699814 166996547027766775 152817245078851743 146264968809090265)) (.seq (.w4 166989472139815398 151825661683339307 137118174527295745 377391776704336522) (.w4 241200263294259019 35367659092122313 248578670413294054 377393670888723098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155871519847191178 155343742599074127 14395157489324345 373306622741424498) (.seq (.w4 144648049770529175 147469220534620253 144717857164562557 166989540857850342) (.w4 114255173233578091 124310178127744457 377392103109929446 132403888272216187))) (.seq (.w4 148235804747173557 71294925022144998 70617189055891435 373132214902925677) (.seq (.w4 65524687922628426 70476447272568647 373132317985286509 64258050526250790) (.w4 64143067023050531 354977276479613293 76924424748895218 77935761788668043)))) (.seq (.seq (.w4 373132618642172269 76642949513709722 36276193934870659 373135504948275565) (.seq (.w4 65946900388218714 1372231670859603 383544890607741589 28229571276537906) (.w4 28113170502157091 139791752818397037 141058415983405542 377391819657685478))) (.seq (.w4 140854558557507443 112910093678611589 377391832516372966 134937163064971135) (.seq (.w4 139369420290199293 166988926672540298 127906709616758319 118399706323947421) (.w4 166988780624122506 123121635008220583 140073266449813393 166989317515219594))))) (.seq (.seq (.seq (.w4 166996547027636123 113832960768118939 130362246805262101 377392244849486310) (.seq (.w4 156194944802525439 1095811669753885 2294353623587533 166989205717750434) (.w4 137899071299292979 373132197722532205 65243212945262390 63580099889760063))) (.seq (.w4 373132236378417517 64821000478361342 64706034156341043 128532479068016237) (.seq (.w4 377391501818434186 129729875990974027 373135453407095445 166989463573730070) (.w4 241622475759718435 383545805463693973 32170220978668430 168854953824781203)))) (.seq (.seq (.w4 383545835655070621 167552748532503254 150981236752421211 152458496137564357) (.seq (.w4 373306846208305638 66113451989566055 383545960087235221 93109235613533210) (.w4 92572907254221399 373133099693189485 92968498176821826 151544186706365011))) (.seq (.seq (.w4 35301442507572201 238667113181026941 143875206055925489 166989399123143142) (.w4 168995695608106983 34591355372372949 174343659834905433 34450596409836497)) (.seq (.w4 248793808354876317 174202922538177365 174554969004118853 167696312113932658) (.w4 172801968443923363 173006835353326385 172485179172688522 174766108714636071)))))) (.seq (.seq (.seq (.seq (.w4 175399406819152721 167553319768525810 175328843735405423 175117957619591533) (.seq (.w4 176003616383536114 377392967703761803 355332095804478367 176806837537280901) (.w4 176426146677756554 176314010449777559 249286734245603693 373311630892044954))) (.seq (.w4 167555591808985454 249750378178515614 178706878647671739 177305568065950637) (.seq (.w4 177653525915704257 373135689627544038 166990494371124150 179662791084446366) (.w4 373176842942452723 204462624995709947 178918002953234797 177833203735696010)))) (.seq (.seq (.w4 179832812914250687 178009130963904877 178572080917850477 373137910203361941) (.seq (.w4 181210903457666058 180395780047541279 250762303613119125 373137923088657045) (.w4 107601473311314958 251298490552003222 167696389494770674 182512730595433451))) (.seq (.w4 373135822785554797 107604664474768482 182366165014062975 251615150840814573) (.seq (.w4 185186867606000781 252030770587048953 373135951638505837 184166390716666998) (.w4 107601504638768243 167693830768860159 182225423230737411 213117277050055317))))) (.seq (.seq (.seq (.w4 183704112633549474 184870078157918858 181802746730943623 373136037519889661) (.seq (.w4 107604673068504278 356174682489399175 356247508872145261 166990726465817586) (.w4 377393679420991974 377393254231675530 187825565415608970 191936606279996635))) (.seq (.w4 185749692830656877 373135977409096045 188951465323107518 189400758633010427) (.seq (.w4 373136016064981357 107604685953930470 241903950736697235 187579280180980077) (.w4 373141148475664277 186981140487181534 107599592121543026 213327961331766539)))) (.seq (.seq (.w4 192293488823969697 373136136304142822 192751695339951406 166990151860262247) (.seq (.w4 193068166785963327 373137991730535449 373139327660794102 190640315187959114) (.w4 192218089846641963 193208775593235825 189614460102584981 373136054891784562))) (.seq (.seq (.w4 190358840209806622 191232897363383587 373136127737539221 190077365233358118) (.w4 373176842951628059 167693839349224723 253297412356872927 253511135298398869)) (.seq (.w4 373141784382083738 253691027952740262 193344024113224747 373136179278719341) (.w4 195003177328678270 373352764817184167 194821794417813869 181506698))))))))
def a26 : List (Nat × Nat) := [(322,1557195080400585407793687856744136380889504157411917930513),(2031,572019281592721419),(352,13758603405),(350,10537279629),(549,12953559197),(351,13758505101),(507,16174686353),(505,12953460881),(1223,4973667840705105190613632997186403526260269118),(2251,981902380738756692),(821,1080976070419546128),(820,1008918476381487120),(819,1144024266179592208),(815,1008916277358231568),(813,112163608985616),(816,1080973871396290576),(817,1117002668415320080),(807,900822189719633936),(886,1008916278163537948),(888,1117002669220626460),(887,1080973872201596956),(890,1144024266984898588),(885,112163609083932),(895,1144026466008154140),(894,1135019266753396764),(891,1008918477186793500),(879,900822190524940316),(892,1080976071224852508),(830,900805697581842456),(831,918820096091324440),(789,900805697044971536),(790,918820095554453520),(880,918836589034422300),(594,139035177109791426989342860),(552,16980091061),(548,12953559221),(551,12685058205),(545,12685107381),(433,12148088997),(498,11879702697),(502,12953460905),(503,11879653521),(504,16174686377),(434,11879653541),(786,900803498021683216),(787,918817896531165200),(851,1008916277895102488),(833,900806797093486616),(834,918821195602968600),(849,112163609051160),(852,1080973871933161496),(853,1117002668952191000),(855,1144024266716463128),(857,1080976070956417048),(843,900822190256504856),(844,918836588765986840),(856,1008918476918358040),(858,1135019266484961304),(859,1144026465739718680),(846,900825488791437336),(847,918839887300919320),(854,1135017067461705752),(838,900815593186639896),(839,918829991696121880),(452,15771984011),(348,9731940491),(349,10537246859),(448,11745452171),(450,12550758539),(263,8523735087),(14,3154239499),(15,3154370575),(259,7584210991),(810,900825488254566416),(1036,1144024268998164538),(1049,1117002671636545600),(1051,1144024269400817728),(1048,1080973874617516096),(1108,6226120),(2253,1053968771943579748),(976,1144024268192858158),(980,1144026467216113710),(798,900815592649768976),(799,918829991159250960),(967,900825490267832366),(904,900815593589293086),(977,1080976072432812078),(870,900815593455075356),(871,918829991964557340),(970,112163609231406),(973,1080973873409556526),(2518,14684391995878981845006),(2519,14684391995879048994830),(968,918839888777314350),(905,918829992098775070),(667,149311710749391465173336174),(1218,129364397809718645843378316),(658,15906726093),(1111,6471910),(2520,249604576297160),(230,8523603999),(792,900806796556615696),(793,918821195066097680),(864,900806797361922076),(865,918821195871404060),(916,918839887703572510),(917,112163609100318),(919,1080973872335814686),(922,1144024267119116318),(927,1144026466142371870),(924,1080976071359070238),(1101,1138692),(632,144476007398866557538582622),(1033,1080973874214862906),(1030,112163609329722),(1035,1135017069743407162),(964,900822191732899886),(1038,1080976073238118458),(1037,1008918479200059450),(1040,1135019268766662714),(193,7181393995),(194,6107521035),(13,2080497675),(1201,663567),(1206,778255),(198,7584096337),(1204,614415),(1202,778315),(1203,909387),(1198,663627),(225,8523620447),(226,6510338079),(795,900812294114836496),(796,918826692624318480),(945,1008916278968844328),(947,1117002670025932840),(949,1144024267790204968),(943,112163609182248),(953,1144026466813460520),(952,1135019267558703144),(950,1008918477992099880),(937,900822191330246696),(951,1080976072030158888),(836,900812294651707416),(837,918826693161189400),(901,900812295054360606),(902,918826693563842590),(938,918836589839728680),(867,900812294920142876),(868,918826693429624860),(932,900815594260381736),(1669,11215908654132681310224),(103,91884856049064108966133800),(100,91884856049064108966084624),(948,1135017068535447592),(946,1080973873006903336),(933,918829992769863720),(1712,1324149553536237607),(2079,1315106069458231300),(935,900818892795314216),(1513,152835740336151),(2420,205616728432694),(1018,1144024268729729078),(1020,1080976072969682998),(1023,1144026467752984630),(1013,112163609296950),(910,900819991635869726),(911,918834390145351710),(936,900819992306958376),(1021,1117004869988712502),(1016,1117002670965456950),(986,900819993112264756),(876,900819991501651996),(877,918834390011133980),(961,900819992709611566),(962,918834391219093550),(804,900819990696345616),(805,918834389205827600),(842,900819991233216536),(1019,1008918478931623990),(1011,918839889314185270),(1010,900825490804703286),(1007,900822192269770806),(1015,1080973873946427446),(1008,918836590779252790),(476,15791259700593754931340),(824,1144026465202847760),(823,1135019265948090384),(1065,139651668574334),(1090,1144052857508446332),(1041,1144026468021420090),(604,140244250521373593769738320),(631,144476007394360208863248478),(1765,23757406308),(1074,1144037464077221984),(1071,1080987069293920352),(1084,1144037464345657440),(1082,1117015866581385312),(1061,123158994157664),(1081,1080987069562355808),(889,1135017067730141212),(818,1135017066924834832),(1064,138552156946556),(1080,1144052857240010876),(1086,1135039061183922288),(1001,1135019268364009524),(997,1135017069340753972),(975,1135017068938100782),(472,15791475879972938481804),(473,15791475879973341184140),(474,15791475873375868715148),(475,15791475879973341184164),(471,15791475879973341134988),(255,7584211051),(1077,1144046260170244208),(1052,1080976073640771648),(607,140244250521373594038632528),(668,149311710749391465442230382),(196,12322920488879407054862),(154,95512076283807312384524316),(156,95512076013591334742294556),(155,95512076283808961853341748),(1075,1117024662405972080),(1079,1144050658216755320),(1089,1144050658485190776),(920,1117002669354844190),(925,1117004868378099742),(893,1117004868243882012),(1063,136353133691000),(1085,1117024662674407536),(822,1117004867438575632),(1039,1117004870257147962),(1034,1117002671233892410),(1078,1135043458961997944),(1088,1135043459230433400),(974,1117002670428586030),(978,1117004869451841582),(1713,10995025138144749379594),(1714,1342130966965370923),(251,13430292596752579903588),(1766,22683533396),(1419,1513271053890756624),(1107,8487613),(1103,7603067),(1105,7897785),(102,91884856049055862427549712),(101,91884856049064108966133776),(1027,900825491073138746),(1047,112163609378880),(1055,1144026468424073280),(1028,918839889582620730),(1050,1135017070146060352),(811,918839886764048400),(882,900825489059872796),(883,918839887569354780),(1054,1135019269169315904),(940,900825489865179176),(941,918839888374661160),(1053,1117004870659801152),(506,16174817457),(501,16174686383),(453,11879702699),(466,15906349233),(465,15906250917),(500,11879702673),(477,12953559217),(457,11879669901),(456,12685025451),(455,11879669925),(499,12953460911),(2522,1792528318869921930),(546,12685107357),(553,16980091037),(547,16980091067),(550,16980123837),(544,12953559227),(257,8523751535),(1219,153543024963571804995805341),(470,15906152589),(468,12684927117),(9,1140973579),(11,2080514063),(12,3154255887),(200,7583965201),(199,6510223377),(987,900822192135553076),(993,112163609280564),(1002,1144026467618766900),(988,918836590645035060),(1000,1080976072835465268),(801,900818891184701456),(802,918833289694183440),(991,918839889179967540),(958,900818893197967406),(959,918833291707449390),(990,900825490670485556),(907,900818892124225566),(908,918833290633707550),(999,1008918478797406260),(841,900818891721572376),(873,900818891990007836),(874,918833290499489820),(996,1080973873812209716),(995,1008916279774150708),(998,1144024268595511348),(1062,131955087179888),(808,918836588229115920),(965,918836590242381870),(926,1135019266887614494),(1087,1144046260438679664),(1109,6258892),(7,9740493382459808882692),(1715,10995025111756470312970),(16,81607731906486479412649994),(972,1008916279371497518),(979,1135019267961356334),(449,15772016811),(461,15906201765),(463,15906349227),(451,15772115115),(458,15906250923),(447,12550791339),(460,11476967565),(459,12684976293),(923,1008918477321011230),(913,900822190659158046),(914,918836589168640030),(921,1135017067864358942),(1207,909327),(1221,120901474228942589679247496),(1032,1008916280176803898),(1716,1342130966965346314),(224,6510338139),(227,8523604059),(228,6376087583),(1199,778321),(231,105789200138155115810603038),(1205,909407),(1110,6340822),(1072,1117015866312949856),(1073,1135030264822464608),(1083,1135030265090900064),(153,95512076283808961853292572),(469,15906349221),(260,8523735147),(262,7449960495),(661,16980484301),(657,16980484331),(659,16980517101),(656,16175177963),(660,16175177933),(1076,1135039060915486832),(250,13430292603349851021412),(1695,1639378441399517284),(1468,12839492372788973043740),(1022,1135019268498227254),(1017,1135017069474971702),(1200,909393),(245,13282700634162641838180),(1238,1549304248956297300),(244,13282700634162172035112),(1767,7114276869),(1237,1067465823306514478),(1233,9482774981755804811384),(1240,1342104577880973317),(1768,1282576607361602429924948656133),(1227,9408758316929886191674),(1228,77076548132237400477122590),(1229,76774169103442180965924894),(1225,1927666547213861004),(1241,975567782912856898102094815242),(1236,7379557886285773651998),(1246,17636231371381860974686),(1243,12691940956889063890949),(1245,1621361843597803525),(1242,975557808167837771005598720010),(1244,17194410240135376060621),(1250,14536944153425794539659),(1255,139035804299089933114097809),(2524,81924),(1249,1549304248486494232),(1256,11954053164699302469636),(1253,100949364658416948789518350),(1252,85739282849008319389700164948032847876),(1270,1801550364820086929),(1771,155350067152725003317985294),(1267,15791336268384892698788),(1772,572024779352735803),(1774,282578448146475),(1269,15791354292129251016868),(1259,85740317281622269713563924360006443034),(1776,14021047783070444068924),(1262,155955120349335477221949444),(1261,1213256805255801213170052718698),(1272,1621361843598295080),(1276,135406813095836015066874013),(1278,129363954952752888798331020),(1452,2233917922099142831),(1273,129364397674607358487380108),(1271,145137145610249),(1263,990414903134958533556044939280),(1277,18743031527049958891677),(1264,15791552450512452616349),(1268,15791408335324779462820),(1779,34494570507),(1282,14758300579260504711313),(1287,14758300579260437602449),(1281,18300323175131606753392),(1781,107296852459235205349720078),(1782,42205585329070365838791165265328857130),(1283,14758480736988488122507),(1784,91580816804245026078539790),(1785,18963748355414845145099),(1786,1302351611566642702992869720144),(1296,85739100267717477301379498998971498512),(1293,14758408679396530692241),(1304,1927666547146752140),(2527,8722421599663449569878321300324398),(1295,1064700371771569120168870264878),(1787,21103725745755339417077767394516107272),(1315,85740317212297627513672713055515672636),(1790,91580853774316909164740670),(1323,18300255619487526133905),(1309,1228109365533442170262620610672),(1308,15791498407316924170385),(1791,42205585329074899347566764963852828677),(1792,282582877954107),(1294,14758408679396463583377),(1288,10425475487314911929007769857155114),(1514,1252067221225021463),(1305,10466139320264194373233510191398928),(1313,129363770404240760535072937),(1291,12691832849606950461464),(1343,8265042151813134163997),(1333,129364397674607358487421068),(2529,11034264722533111333736530526339184),(2530,1346956142887342686059196121200),(1336,15791552450513593557137),(2531,1053968771944464584),(1326,7708117910700141252739627577999364),(1421,802270982879882235700960247820),(1322,10466109631164525850549607089807372),(1334,1228113899115955198962762391664),(1363,120900256595215486096072720),(1319,129363770485302804645970065),(1329,119087273829294245328044171),(1327,119086757306941134026686603),(1342,990420041180291294829246251024),(1345,2224917870005838058),(1338,153542914242567268437024955),(1337,18743031523750820151483),(2532,126458535673994),(1718,1342130966160039946),(1332,129364397674600761014911121),(2533,2044882735152595144),(1335,153543024963571255239999669),(1328,89727758078152431740709207380111491120),(1346,89395735067617483876857382371417473134),(1515,1252036434362441751),(2536,1035947775425675464),(1366,5537692071705558636991490671509508),(1355,1228113899411116614940997525616),(1369,13577366650333239451665),(1359,145138219417609),(1371,1277592810780948607193720520732),(1798,940936588811575944989121151003),(2109,163818156474948317863346381),(1362,18300323182828389474479),(1354,1064700371623990661231458500654),(1365,975557808167824255258914283530),(1372,129363770431266206522638475),(1368,82212268612278387671662600),(1347,1927666547213811852),(1351,129364397674604059952496809),(1352,129363955092361178242171049),(1358,129966536195575596396650638),(1364,106390194929471084095078417),(1353,15791475879423920955561),(1350,153542914265085266909429941),(1348,129364397814215648400973964),(1719,161631296618535),(1799,1272658579125611073761039499290),(1800,34494824538),(2681,558499136593936468),(2537,19849822654076043485386),(1802,1272679131897854952050663079995),(1373,18300309664331852226735),(1376,14758300578710547538065),(1375,14758300578710681788561),(1385,129363770404238011688788108),(2652,413833540102683474204981063042604724256782),(1379,128153553285516624678559784),(1384,1272633191462038230515218374682)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140e281a5030a0514092810501ca02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f727e84fcc9f913ee27da4fb09f593e927d04f9c9f313e527c84f8c9f113e1 else (if page < 2 then 0x29125220a43148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a299450289e5138a26944c28965128a249448288e5118a22944428865104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b else 0x29f653e8a7c94f829ee53d8a7a14ef29d853a0a7294e429c45384a7014da29b0535ca6b14d529a65348a6894ce299a532ca6494c8298e5318a6194c229825300a5f94be297852e8a5c14b7296852cca5914b1296052bca5714ad29565298a5294a229365268a4c9498292e5258a4a94912920523ca46948a)) else (if page < 4 then 0x2b145624ac415872b08560cac095802afe55f4abe157b2af455e0abb95752ae855ccab9156f2ada55a8ab495672acc5590ab195612abe556caad15592aa65548aa595492a8e550caa095402a7e54f0a98152c2a5654a8a9395262a485484a90151d2a345464a8a950f2a1c542ca8215032a0253fca7e94fc else (if page < 5 then 0x2ba2573cae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d4ad995b12b6056bcad715ad2b5856acad515a92b50569cad315a52b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c else 0x2c40587cb0f161d2c38586cb0d16192c2c5850b0996122c22583cb07160c2c145824b0416072c0c5814b0216032c045800aff95fe2bf857ecafd15f92bf057dcafb15f52be857ccaf895f02bde57b8af615eb2bd4579caf315e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5750ae995d2))) else (if page < 9 then (if page < 7 then 0x2cd659a8b3496682cce5998b3216622cc2597cb2f165d2cb8596cb2d16592cb0595cb2a96542ca65948b2896502c9e5938b26964c2c965928b2416472c8c5910b2196412c8058fcb1f163d2c7858ecb1d16392c6e58d8b1a96342c6658c8b18162f2c5a58b0b15962a2c5258a0b1396262c4a5890b119622 else (if page < 8 then 0x2d705adcb5b16b52d685accb5896b02d5e5ab8b5696ac2d565aa8b5496a72d4c5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b16922d225a40b47968d2d185a2cb4516892d105a1cb4316852d085a0cb4096802cfe59f8b3e167b2cf459e4b3c16752ce859ccb3916712ce059b8b36966c else 0x2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c72d8c5b10b6196c22d825b00b5f96be2d7a5af0b5d96b9)) else (if page < 10 then 0x2e925d20ba397452e885d08ba0973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96172b2e545ca4b9417272e4c5c94b9217232e405c7cb8f171d2e385c6cb8d17192e305c5cb8a17132e225c40b87970e2e1a5c30b8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd else (if page < 11 then 0x2f2e5e54bca17932f245e44bc8178f2f1c5e30bc5978a2f125e20bc397862f0a5e0cbc117812f005dfcbbf177d2ef85decbbc97782eee5dd8bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417662ec65d88bb0975f2eba5d70bad975a2eb25d60bab17552ea85d48ba8974f2e9a5d30ba5974a else 0x2fc65f78bee17db2fb45f60beb97d42fa65f48be897d02f9e5f38be697cc2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bcf979e2f365e68bcc9798)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x306a60ccc189830305e60b8c16982c305660a8c149828304e6098c12982430466088c10181f303c6074c0d981a3030605cc0a9812301e6038c06980c30166028c049807300c6014c02180330026000bff17fb2ff45fe4bfc17f62fea5fd0bf997f22fe25fc0bf797ee2fd85facbf517e92fd05f98bf297e4 else (if page < 14 then 0x310a6210c41188130fe61f8c3e987c30f661e8c3c987830ee61d8c39987230e261c0c37986e30da61b0c35986930d0619cc33186530c8618cc31186130bc616cc2a185330a46144c28184f309c6134c26184b30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836 else 0x31d263a0c6998d1319a6330c6418c7318a630cc6098bf317c62f4c5e18bb317462e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d9899312e6258c4a989431266248c489890311e6238c46988c31166224c439886)) else (if page < 16 then 0x326c64d4c9a1933326464c4c97992e325a64b0c95992a325264a0c939926324a6490c9199213240647cc8f191d32386468c8c9918322e6458c8a991432266448c889910321e6438c86990b32146420c8399053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7898f0 else (if page < 17 then 0x330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ec65d0cb9997232e265bccb7196d32d865accb5196932d0659ccb2196332be6578cae995c32b46564cac195732ac6554caa195332a46544ca8194e329a6528ca49948328e6518ca2994432846504c9e993c327464e4c9c1937 else 0x33bc6774cee19db33b0675cceb19d333a46744ce819ce339a6730ce599ca3392671cce319c433866708ce099c0337e66f4cde19ba337266e0cdb99b6336a66c8cd899b0335e66accd519a8334e6698cd299a433466688cd0199f333c6670ccd999a3332665cccb199433266640cc7998d3318662ccc51988))) else (if page < 21 then (if page < 19 then 0x345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a163428684cd091a11341e6838d069a0c34166828d049a08340e6818d019a0133fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c0cf799ee33da67b0cf599ea33d2679ccf299e433c46784cf019df else (if page < 20 then 0x34fe69f8d3e9a7c34f669e8d3c9a7734ec69d0d399a7234e269bcd369a6c34d669a8d349a6834ce6998d329a6434c06970d2d1a5934b06958d2a9a5434a66944d281a4f349c6934d261a4b34946920d239a463488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a33346468b8d169a2c else 0x358c6b14d621ac335846b04d601abf357c6af4d5e1aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9d35386a6cd4d1a9935306a58d4a9a9435266a48d489a8f351c6a30d451a8935106a18d429a8435066a08d409a80)) else (if page < 23 then (if page < 22 then 0x36306c5cd8a9b1436266c48d889b10361e6c38d869b0936106c1cd831b0536086c04d801aff35fc6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d751ae935d06b9cd729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6b9ad635a26b40d679ace35966b28d649ac7 else 0x36da6db0db59b6a36d26da0db31b6436c66d88db09b5f36ba6d64dac1b5636aa6d4cda91b5136a06d3cda71b4d36966d28da49b48368e6d18da29b4436866d04da01b3f367c6cf4d9e1b3b36746cdcd9a1b30365e6cb8d969b2c36566ca8d949b28364a6c90d919b2236426c7cd8f1b1d36386c6cd8d1b19) else (if page < 24 then 0x376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e80dcf9b9e373a6e70dcd1b9937306e5cdcb1b9537286e4cdc91b91371e6e38dc69b8c37166e28dc49b8437066e08dc09b8036fe6df8dbe9b7c36f46de4dbc1b7736ec6dd4db99b7236e26dc0db79b6e else 0x380a7010e019c0238027000dff9bfe37fa6ff0dfd9bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf69bec37d66fa4df39be637ca6f8cdf11bdf37bc6f74dee1bdb37b26f60deb9bd637aa6f4cde91bd137a06f3cde71bcd37986f2cde49bc637866f08de09bc0377e6ef8dde9bbc37766ee8ddc1bb7))))) else (if page < 37 then (if page < 31 then (if page < 28 then (if page < 26 then 0x38b47164e2b9c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31385670a8e149c28384a7090e111c21383e7070e0d1c19382e7058e099c10381e7038e069c0b38147020e039c06 else (if page < 27 then 0x39407278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638e871cce391c7138e071bce371c6d38d871ace351c6938cc7194e321c6338c47184e301c5f38bc7174e2e1c5b else 0x39c8738ce711ce139be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a1cb3396472c4e581caf395c72b4e559caa3952729ce531ca53948728ce511ca1)) else (if page < 29 then 0x3a5e74b4e961d2b3a5474a4e941d273a4c7494e921d233a447480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a28744ce891d113a20743ce869d0b3a147424e841d073a0c7414e821d023a0073fce7f1cfd39f873ece7d1cf839ee73d8e7a1cf339e473c4e779cee39da73b0e751ce939d0739ce731ce5 else (if page < 30 then 0x3afa75f0ebd9d7a3af275e0ebb1d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4b3a947524ea41d473a8c7514ea21d413a8074fce9f1d3d3a7874e8e9b1d353a6874c8e989d30 else 0x3b827700edf9dbe3b7a76f0edd9dba3b7076dcedb1db53b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7e))) else (if page < 34 then (if page < 32 then 0x3c0e7818f029e043c067808f009e003bfe77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1dda3bb27760eeb9dd63baa774cee91dd13ba07738ee69dcc3b967728ee49dc83b8e7718ee29dc2 else (if page < 33 then 0x3cb07958f2a9e533ca47940f279e4e3c9a7930f259e4a3c927920f239e463c887908f209e403c7e78f4f1d9e3a3c7278e0f1b9e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e233c427880f0f9e1b3c347864f0b9e163c28784cf091e113c20783cf069e0c3c167828f049e08 else 0x3d627ac0f579eae3d5a7aacf551ea93d507a9cf531ea53d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e923d227a30f441e873d0c7a10f419e823d0079f4f3d1e793cf079dcf3b1e753ce279c0f379e6e3cda79a4f341e673ccc7994f321e633cc47984f301e5e3cba7970f2d1e59)) else (if page < 35 then 0x3e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dce7b90f719ee23dc27b80f6f9edc3db47b64f6b9ed53da87b48f681ecd3d987b2cf651ec93d907b1cf631ec53d867b08f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb63d6a7ad0f599eb2 else (if page < 36 then 0x3e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e167c28f841f063e0a7c10f819f02 else 0x3f1e7e38fc69f8b3f147e24fc41f873f0c7e14fc21f833f047e04fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763ee87dccfb91f713ee07dbcfb61f6b3ed47da4fb41f673eca7d90fb19f623ec27d80faf9f5e3eba7d6cfac9f583eae7d58faa9f543ea67d48fa89f503e9e7d34fa61f4b3e947d24fa39f46)))) else (if page < 43 then (if page < 40 then (if page < 38 then 0x3fa67f48fe81fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f90 else (if page < 39 then 0x4048808d0112021403a807100d20194030805d00b20154028804d007a00d4018802d00520094010801d003200540088009000a0003ffe7ff8ffe9ffc3ff27fe0ffb9ff63fe87fccff91ff13fe07fbcff71fed3fd67fa8ff49fe73fcc7f94ff21fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd4 else 0x40e881cd039207140de81b9036a06c40d681a1033a06640ca818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d028a04f409a8131025a047408c811502220434084810101fa03e407a80f101da03a407280e101ba036406a80cd0192031406080bd017202b405480a10132025)) else (if page < 41 then 0x4bb2977d2ef25dd57b8afd558f29be4c908331065a0ca41908319061a0c2417682e905ca0b8416e82d905720aa41468289050209a4130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b2075 else (if page < 42 then 0x46c8af5113ea88755ba9c295dbabb957a4862543222f55024a8051e8a88150848dad566abd551d89ca11792af2551a8565594a1b842eca2c50bc28284edaacad57023ad525aaa2d492a65f4df4ad09151218a47e2a6bd0ae2ac44eb6ae39445a6fb557aa129373a65547aca48146029b1553098811ea2433 else 0x491c9231245a48848f291e1245244a48928ba5197a32e465a8ca5174235846bc8d6d1afa389494e9135226247648ea92cd25324b2496a92d925624b1495c92bd256a45e48d0919d232246648d491ad2362a024bfc8cc1199229646b88a5514ba92644f29ee51a42acf459291192c822874b6ea121221271b))) else (if page < 46 then (if page < 44 then 0x49f6950929ea540475e9611269a4d649a2933926624cb4930925d228244f443aac3d2c723c94bf28f4926024ff561cac352822501493c927528424bf49fc915922aa50b4a0ea8112c5a54f4aa495412a1a461447485190a2a23e45f28bdd14a229345f691f923ea48d490c92152492491491e920d2412490 else (if page < 45 then 0x4a5494c9240a45c48b693e527c24a449469445297a53449be9319262a52c4a6c94cd298aaab4e4093794ab27e749b893a5275a19b433c9ef126da49b4934938525ea4bc48f891ed27724e049da93bd27824e649d893a9274245348a4886510c25e54bd497a52f5a1fd4bda97a10a221f943f0951d2a22545 else 0x4b1096192c526c2503a88c93f4a7e84a1294152bba56d4a829519236a5744abc92d126a24cf4af095b92b521d243a687450fda3d3472c954d2b62236461c8c49188a310461e941928e25204aea95bd2afa469496095c12ae25714ae695992b4a81c475c8e4d2a425794ac091b9237a3134a4e94b92932529)) else (if page < 48 then (if page < 47 then 0x49aa93f122fa55d4a3a946928da4a14940920128f24c34984945527b24f54a2c916522c251f4a26948528c251243fc87fd0a1a14242808c2d186a5fa44708d5d1aea35a46c08d65588a32a45fc8bfd180231446568c21184a2fc46588cc52aa24e449c6955525524a948c4954529da5564a9c94e90ce219d else 0x4c2a982d30826004c08980d301281f4c1e9821306281e4456983511625e74a6094d5379a7d6446295ad1e5a3c747948f211e6223d44768c310e825724ad0959d2c6a5ec443c979910da21a442e9fad29fa5fc4bdc9341264a4c849a48c09181a2f646028be9183230445f09429281a1474fd484f92c62576) else (if page < 49 then 0x5632ac6133626764c84996132827214c7e991541ba8364ca6995133128354cb4a0c93232b164c9e9911323a8315060a0bd31d282d505898e131f2639505498ad313a6344c4c98b931826e34c6a98cd317a6244c4aa09d311262c504aa08d31528224c5a986d30e261f4c30ac4d30f26194c26984530a2612 else 0x4d3e9a695c9a6a04d2c9a5d34a28415640aec141fa83e4fdc99ed33ea6804d169a1533fa67e4cf49a3d349a68c4d029a254ba283d4d249a1934826824d1aac7d39126794cce99b958e266b4fdaac6d33826714cf099d533326684cbc9a29336a6614d88999558d266f))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8503 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-8503)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 56, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3192) : wantedMask i=outRhs i := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := outPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := outPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := outPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := outPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
        · by_cases he15_16 : i<1024
          · have h := outPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := outPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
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
  · by_cases he25_37 : i<2368
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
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
        · by_cases he28_29 : i<1856
          · have h := outPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases he29_30 : i<1920
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
      · by_cases he31_34 : i<2176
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
        · by_cases he34_35 : i<2240
          · have h := outPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
    · by_cases he37_43 : i<2752
      · by_cases he37_40 : i<2560
        · by_cases he37_38 : i<2432
          · have h := outPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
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
          · by_cases he41_42 : i<2688
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
      · by_cases he43_46 : i<2944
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
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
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
