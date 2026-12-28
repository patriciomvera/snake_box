import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 40).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x40410003fc0f903dc0f203c00ea039c0e603680d703540d403480d1033c0ce03140b602c80ae02b40a702940a202840a0027c09a0254094024c0920244090023408a0224088021c08601e406f0194060016c05a015c04a0124045010c04200fc03d00f003b006c01a00640180058014 else 0x7181c507081c006fc1bd06d01b106bc1a4068c1a2065c1940648191064018e063418c061c18605f016e05ac164058415f05781570544145050813f04f413c04ec13904dc13604d413404cc13104c012f04b412c04ac129049c12604901230468116044410d043010b04241080414103) else (if page < 3 then 0xa7829d0a682970a582940a4c2860a0027009bc26e09a826909a0264097025b0964258094024e090423c08e823908e023508cc23208c022c08a4203080820108001ff07f81fd07f01fa07e41f807dc1f407cc1f207c41ef07b81ed07b01eb07a81e907941e107801de07681ca07241c7 else 0xc503130c183040c0c3020c043000bf82fd0bf02fb0be82f90be02f60bcc2eb0b9c2e50b782d70b582d40b4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142bf0af42b80ad82b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029f)) else (if page < 6 then (if page < 5 then 0x115c454114844c1118445110c441110043e10ec43a10e4438108041e106c4160ff03fb0fe43f50fc83f10fc03e00f683d90f603d70f583d40f4c3d00f2c3c40f0c3c10ef03b70ed839e0e7439c0e643790dc036d0db036b0d483510d3c34d0d083400cf833d0c9c3260c943240c58315 else 0x147c51e147451c146851914605171458514144c511144050f143850d142c50a1424508141c506140c50213d84ee13b44ec13ac4ea13a44e8139c4e6138c4db12e04b712d84b512d04b312c84b012bc4ae12a847e11f447c11ec47a11e447811d447411c846c118c461117045b1164458) else (if page < 7 then 0x17445c8171c5c317085c116ec5b516d05b316c85b116b05aa16a05a11658595164058f1628587161858516105831608581160057f15f857715d857415b456c15ac56a159c56615945641588561158055f157855d154054e153454014fc53e14f453c14ec53a14e453814dc5231484520 else (if page < 8 then 0x19a4668199c6661994664198c6621984660197c65e197465a1960657195865519506531948651193c64b1928649190463318c863118c062f18b862c18ac62918a062718986251878618184860d183060a1824606181460318005fe17f45fc17ec5fa17e45f817c85f017a05e417785d5 else 0x1ca87291ca07261c947241c8c7221c847201c7c71e1c6c71a1c647181c547141c4c7121c447101c1c6fc1bc86f11bc06ef1bb86ed1ba86e91ba06e61b946de1b746d21b306cb1b146c41b006bf1af86bc1aec6ba1ae46b81adc6b41ac86b11a546921a386831a0067c19dc67119c066a)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x1f687d81f5c7d61f547d41f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c41f0c7c11f007be1ef47bb1ee87b41ec87b01ea07a71e5c7961e547941e4478a1e247871e107821dfc7791de07741da87641d7c75e1d587541d3874a1d0c73b1ce07351cd07321cb872b else 0x222c88a2224888221c8852210883220888121d087321c887121c086f21608572158851214084f211883620d483420ac82a20a482720988252088821208081f2064818204880e20247fd1ff07fb1fe47f81fdc7f61fd07f31fc47ee1fb47ec1fac7ea1f947e41f887e11f7c7de1f707db) else (if page < 12 then 0x253494024fc93d24f093b24e092e24b492c24ac92a247891d247091b246891924609172458914244c91224448fa23dc8f223c48ef23b88ed23b08eb23a88e923a08da23648d8235c8d623548d4234c8d223408ce23348cc232c8bd22f08bb22e88b622b48ac22ac8aa22a48a8223888d else 0x27909e327889e127809df27789dd27709d927609d727509d027249c8271c9c327049bd26f09b926d89b526c09ab26a89a5268099e267499c266c99a2660993262097d25f097b25dc97325c897025bc96e25b496c25ac96a2594964257495c256c95a2564958255c9552550950253c94e)) else (if page < 15 then (if page < 14 then 0x29b0a6b29a8a6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592944a4d2920a472918a452910a422900a3f28f8a3c28e8a3828dca3628d4a3428cca3128c0a2f28b8a2c28a4a28289ca21286ca132848a10283ca0e2834a0c2828a08281ca0627fc9ed27b09e927a09e6 else 0x36f8db436a4d9a35f0d7a35e0d7635c0d613568d553540d453500d313458d0d3424d063404cf233b0cc832b8ca63184b392cdcb352cc8b2d2c78b162c44b0c2c18b002be4af42ba8acf2b18abe2a3ca8e2a34a8b2a20a872a18a852a00a7f29f8a7829dca7529d0a7329c8a7129c0a6e) else (if page < 16 then 0x40c102c40a5024405500d402d009401d0013fc8fec3f88fe03f6cfcc3f18fba3ed8fb43ebcfa03e64f863e10f823e00f7b3db0f653d7cf4d3d2cf493d18f403cc4f2b3c98f173c40f093c10ef53b30eca3b08eba3ac0e963a18e743980e4a38cce1937f4de33784ddf3774dd83724dc3 else (if page < 17 then 0x46d91b346bd1a5468d1974659189462117c45e517545ad15d4571158453514b450513e44c5124445d10b442910643f90fd43c90f043990e443710da433d0cd43150c342f50ba42e10b342b50a942990a542850a04259092424108c4229088420507f41e90754151052414104b4119040 else 0x4d1533f4ced3344cc132c4ca13224c7d31d4c593124c253044bfd2f84bd92e84b952dd4b512c44ae52b24a9d2a24a5928d4a1128349f127249c1261497d2504939242490523948e1221487d211484120f482120147fd1fd47d91ee47b11eb477d1dd476d1d1473d1ce47151c347091b8))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x51f147b51e947951e147751d947551bd46e51b546c51ad46a51a5468519d466517d45c5161451514144f513943f50f943c50ad42a50a1424508d422508141b503540a50214075015404500d3fe4ea13a44e7539c4e5d3934e453894e1d37f4df53734dc936a4d993624d653554d39348 else 0x543d50e54355095421507541550454094fd53c94df53794dd53714db535d4d453454d0533d4ce53354c8531d4c653114c353094c152ed4b852dd4b452b94ac52ad4aa52a54a8529d4a652914a352894a1527d49d526d4985259495524d4925245490523d48d522d48a522148251fd47d) else (if page < 21 then 0x58f563a58e163158c161a584160b58215fd57f15f557955e457615d757555d357215c356a55a656955a356895a0567559c565958d562d57f55d5573559d55e5569551553d54e5521547551954554fd53d54d552f54a55235485520547551b546951954615175459514544d5125445510 else 0x5c3d70b5c297075c157035bfd6fe5bed6f95be16f75bc16ef5bb96ec5bad6e95ba16e75b896e15b816da5b616d75b4d6c45b056b75abd6a65a656985a5d6965a516935a4168c5a256865a1567f59f567559ad66a5991660597965c596d65a59616575955653593d6465915644590163e)) else (if page < 24 then (if page < 23 then 0x5fd17f05f897df5f717da5f617d25ef57bc5eed7ba5ec57ac5ead7a85e9d7a65e917a25e857a05e597955e4d7925e457905e157835e017705db57695d8975d5d6d7595d617575d4974f5d1d7435d0173c5ce57365cd17335cc97305cad7235c857205c7d71e5c7571c5c6d7155c45710 else 0x652d945650994064f993a64e593864dd93664d593164bd92d64b19266495924648191c646d914643990063f18f963e18f763d58f463bd8e863858db63698d963258c363058be62e18b562a98a562918a16281898625d890621d88661d1870614584d610983260b98146049809601d7f5) else (if page < 25 then 0x69e5a7869d9a7569d1a7169a9a696999a646985a5f6961a576955a506929a3e68eda3a68c5a2d68ada276885a1b6869a196855a1168359f267999e567699d867519bf66b19aa669d9a5669199f66719996655993664198d660d97e65f597a65e597865ad96a6599964657d95c6559955 else (if page < 26 then 0x6d25b416cf9b3d6ce5b386cddb346ccdb316cc1b1b6c61b0b6c25b076c15b016bfdafe6bf5afc6bcdaf06bbdae86b91ae26b7dade6b71ad76b3dacc6b29ac76b19ac26b05abe6ae1ab76ac9ab06ab9aad6ab1aa96aa1aa06a61a966a51a936a49a916a41a8f6a35a8b6a21a8469f5a7c else 0x71d1c6e71adc627161c497111c3470cdc2f70b5c277071c18702dc0a7001bfe6fe5bf86fd5bef6fa9be86f75bdb6f65bd86f19bbc6ee5bb76ed1baa6ea1ba46e89b9f6e61b946e3db8d6e2db896e19b856df9b736dc9b716dc1b6d6d95b636d75b5a6d65b546d49b506d39b4d6d31b4a)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x770ddc076eddba76cddae76a9da57671d91763dd8d7615d847605d7475c9d6c7589d617549d517539d4d7531d3d74f1d2b749dd217469d18742dd0a7411d037401cff73e1cf173b5ce9739dce67385cdf736dcd8735dcd67351cd27339cc672e5cb672a5ca17281c9a7261c8c71f1c76 else 0x7bc1eee7bb5eec7ba9ee97b9dedd7b69ed77b45ed07b1dec67b15ec37b09ec17afdebb7ad9eae7aa1ea17a6de977a4de907a39e8b7a21e857a11e8379e9e7579cde7079a1e677995e627969e56793de4e7935e4a7919e317881e16784de0f7811e017801df577cddf177a9de87789dd6) else (if page < 30 then 0x7ecdfac7e99f9f7e6df9a7e65f967e55f927e2df827e05f807dfdf7d7de1f767dc9f717d9df667d89f617d81f5f7d6df587d55f547d49f507d3df477d19f447cf1f377ccdf297c71f1a7c65f167c55f147c4df127c3df0d7c31f0b7c29f097c21f077c09f017bf9efb7be9ef97bd9ef1 else 0x8246090823e08e823608a82220878216083820608081e207581c206a81a2066816e0568156052814604d812e04a810e04080f603c80de03680d203280c602b807e01b805e015803600b80260017fe9ff57fd1ff27fbdfe97f89fde7f71fda7f61fd77f59fd57f35fc77f19fc47efdfbb)) else (if page < 33 then (if page < 32 then 0x882220087fe1f787ae1e987921cf873a1cc87161c487061c086fe1be86d61b0869e1a1867619c863618c861618385fe17085ae160857a15d851e14684f213784da13584be120845e110843e10a84260fe83da0f483ba0eb83960e0837e0d4834e0c682f20b482be0ae829609e826e096 else 0x8e7e3738dbe3598d2a3368cce32f8cb632c8cae3178ba62e28b7e2dd8b5a2d38afe2ba8ae22b68ad62b48ace2ad8ab22ab8aa22a48a8a29d8a662958a522938a4a2918a4228f8a2a2878a0e27d89ee27a89b626b898a25f897a25c896a259894e23c88de23688c6220886e21a885a209) else (if page < 34 then 0x9462517942e509940a50194024fc93e64f393ba4ed93764d493464cf93364c3930a4c192fe4bc92e24b792d24ad92b24ab928e4a0927a49b9256494924648d921e48491fa47b91d247291a6466919245b915e452913244990f243690c242f90a64138fde3e48f7a3c88f023bb8eaa3a2 else (if page < 35 then 0x9a626979a4e67a99c6666998e658993664798ea63298c6629985e5fe97de5e9977a5d3974a5d0972a5c7970e5c096ea5b896de5ad96b25a2964e591963e58d961658395f657995ca56e95ae5679586560957255a9556554954e552954654b950653994de53594d252b94aa5289492520 else 0x2828a02e7c49ef67b59ea679e9e5a7789dc674b9c4670d9c266c29ab669c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2257 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 17, refAt (2240+i.val)<10281 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2257) : refAt i<10281 := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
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
          · by_cases he7_8 : i<512
            · have h := inPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
        · by_cases he13_14 : i<896
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := inPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5227, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2257) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5227, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 208230741190976321 167271605339489174 146441271652455062 127300895893032762) (.w4 144326919393317866 126884249623666914 317156403382128058 173179774303306178)) (.seq (.w4 57217878794114014 128007764916276666 302796708478784738 186689152564527614) (.w4 167412342827844706 131382630944805530 179516140451597814 308145892583080518))) (.seq (.seq (.w4 123641755709018118 15842646285292458 96480785120727062 230039507330078886) (.w4 75508581025647982 54959692220271574 218779236768876474 317443096705173458)) (.seq (.w4 317156399041679382 179373766584504122 140108522621838138 46232267115504447) (.w4 166986647030273250 26925737434747542 32308880771055622 146442487128593046)))) (.seq (.seq (.seq (.w4 142641453927834422 26247543750697735 133776679982531070 124632673233864474) (.w4 142637927927718718 127300895927243430 38070815728009798 296186449028260406)) (.seq (.w4 317156403382128150 37795701747786559 69634985678013474 106472331821128017) (.w4 275919713619610378 141936323527773538 29907714990215082 8937163488428886))) (.seq (.seq (.w4 69594703033073994 133775112329560414 124625010946544310 127301067697098302) (.w4 296186448899937258 177262639830475318 126462312132580266 299000472731289395)) (.seq (.w4 168572185784032610 167833786368721577 32762064386069162 54960645862793193) (.seq (.w4 84375837356264070 302800737158105078 137152597292818786 126883884645420694) (.w4 300723626530639370 116886046805401597 141091898476142898 131382630944809314)))))) (.seq (.seq (.seq (.seq (.w4 38070815634299918 492875570549390 144335698254432186 91694358579585250) (.w4 88181277211533667 126883884645420558 52988890617913759 12315529091028074)) (.seq (.w4 24560669845819462 302798830058276014 38070815634299918 126884249859067910) (.w4 123642996797280910 37654964259422559 46654479537472538 116782044277048618))) (.seq (.seq (.w4 24145045609448617 300688820131660922 46233671568003094 168116051744461446) (.w4 177405013602274874 24560669845819462 493867590288466 39484577379452858)) (.seq (.w4 167553080196138194 123641446207000326 126883884645425718 221034780695170594) (.seq (.w4 69174582259287570 144752928550361162 42154809854985698 302797082132154322) (.w4 167553080197454862 127301067697098302 144335698174739666 64813386634567906))))) (.seq (.seq (.seq (.w4 67633054227006563 120092953932531690 214982305394398226 56085768246070630) (.w4 116040857585387034 52992081874325526 128286152728446466 179373938556211266)) (.seq (.w4 241439033462427654 54151435200038890 189787078080274329 128285886631056402) (.w4 179516140628414530 120685873098065466 94790570408349258 84378685096631471))) (.seq (.seq (.w4 181345766604346642 121671099971738798 317156399041677870 56087761189802986) (.w4 120685873128998614 135322988660821379 19352974633797042 44544826004537346)) (.seq (.w4 54960100292498538 128287346835660702 241440635331743290 317156403382391722) (.seq (.w4 54116250827950058 39343839655139879 133772634316017682 123647570879251554) (.w4 167975309961663118 43421790816636450 144335977599140922 177937058143871202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 252694162643158026 53692552296990082 167412342827847698 38074616799761050) (.w4 133772939119592951 126737671056330502 177123165124367562 51444983170008494)) (.seq (.w4 46513742066942986 183877460620281122 300266122460731958 167834563882847754) (.w4 127300968904594086 43418140242547690 296186449019733050 55242125031443990))) (.seq (.seq (.w4 317156399088600606 301079877967875898 634446161845238 133771530307174402) (.w4 276623396769169902 314624060730445846 179373766618190478 128564857420321774)) (.seq (.w4 137158361247454166 236091489680166550 144335698179720694 314657724506513634) (.w4 276620944300643433 128148267064561166 20482782953541110 146442809214436410)))) (.seq (.seq (.seq (.w4 15836976919683894 43419153907519446 126883884645425718 177963672864621874) (.w4 167411127489598034 126601811495588490 18086384325038102 177963668569523258)) (.seq (.w4 142637927924961874 167412338543761974 131382631120703554 20482782953541110) (.w4 308146055801409094 127300930406256646 296183837688242403 215232488275387194))) (.seq (.seq (.w4 54960053140523870 57217968846866350 268072563642797530 11751823170011445) (.w4 86909077977333987 34272398272957958 634072497456034 167127427438805218)) (.seq (.w4 146583499503504826 135322636371960630 125614093559107094 191336521733440190) (.seq (.w4 167553088869958866 45529185508331082 12877722850755902 177264271917649670) (.w4 167129540846096454 284785934900167359 241440635328858090 71320687224882822)))))) (.seq (.seq (.seq (.seq (.w4 210903211666248461 55241523669306130 87330272307643946 64391208578124198) (.w4 41447712194071939 300967314300666510 6967577289890806 36943936445285426)) (.seq (.w4 492600536793098 50315170404564994 307582547498435986 135323125930722398) (.w4 70019063013380102 282680666488899566 167693830689592022 177266234715083434))) (.seq (.seq (.w4 124773462272316330 143521359588689498 288162298862569025 67485320081901138) (.w4 297134314844129162 71427649269603322 144330703227259642 307585712893265366)) (.seq (.w4 128291641687220490 56760010432253754 173742149608475858 123643361909082802) (.seq (.w4 210897825821008127 210932056692950822 144893455563822961 297027695410745282) (.w4 135328279964229538 70019063199764486 282675095916316654 241440270292553710))))) (.seq (.seq (.seq (.w4 317156403382129582 36380874826122842 50313671420870814 279860329140129678) (.w4 167129639531384790 168116055930109954 143520826995311434 124624998282628869)) (.seq (.w4 78467585899433966 173743687158794118 179514551314617482 29629113266540346) (.w4 127157834705076986 50172929664816826 302097147325817654 124625010945757142))) (.seq (.seq (.w4 144610606305937179 144898472196116418 10068840302841682 21604847554334178) (.w4 180923566890752390 56371392241011382 56791014782340458 128287333950228186)) (.seq (.w4 177260659847531974 24281140489293894 30752045321232778 101973064744669142) (.seq (.w4 12877864718503594 144467691341024738 56509535451944430 96481292838831642) (.w4 125615224237659462 308434746301812622 229934997799636950 0))))))))
def a0 : List (Nat × Nat) := [(2256,1416253868773014382064391363577077575824261134),(2241,272256800420323014893251169723059821297678),(494,10668832211885547704246159966183434),(1197,41542512975072119364568499246547247258),(232,767583277363049298269189693447),(2151,7707810883740993421111994849230893),(829,7484493904112235447686441514278922),(2023,737774213228834307511202596490632647286923),(1673,104088559357180952031203494494525759966638088256202377642555867183),(381,343038525226965167621349711349181986701324),(1677,2821326055313305216789478666839951175194107949),(2104,281787699181389370400115500397105737211916),(2254,34397831350752877332854577075329540108),(1904,347130056003579618783504392837528787493003),(56,721424871950876681054970858913952784564234),(175,7040633965970500640901677441912510377928785005376544056612880871546265628),(506,2843689412965809791027939137804286841676980339),(864,73610909122277802843830732400907878539),(533,562186683722340692642237997193575890256011),(1773,284371135328951267914099222854387766889786723648634925),(2111,40213893468910099631244703656529985675),(1498,308314459856012840607403373625158858358257059925295149),(257,34804617236502270285790295866262830341058049089581),(454,6369171839018396201830016577183804),(1633,86990999903493161309304875527170368073491067359706928531113413064914628989235749355427698473189946850123763742241242822408896522)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146441271652981125 137154160800113462 124765576690994838 128567567642723930) (.w4 50172929645544454 63966706728633318 29626755274834682 127585536272669063)) (.seq (.w4 44690580251148654 17386158653771318 313637901603898874 167553088867866094) (.w4 146583503751942818 11330272020341558 7677621303312854 308709010155441594))) (.seq (.seq (.w4 300442787184055002 128005150240348317 249044526926597674 300408444563685602) (.w4 123642996834372318 177405009453319814 11333179891454022 300439943839940826)) (.seq (.w4 140104786014836509 56652583763774962 146442452892190234 131382630943892278) (.w4 57213596559674810 24985209093852682 189785561885121006 12878719329703482)))) (.seq (.seq (.seq (.w4 7959268327886306 167130863419458430 124069774830408346 126456445188902362) (.w4 19351909314658626 14852015215969414 31740119734883898 183452727009548130)) (.seq (.w4 53838018514457210 313639520920994406 61435343251246990 288162298823509558) (.w4 180498773184287770 18226937146319194 49750717166583814 249599264937280918))) (.seq (.seq (.w4 167412424437998150 124063980902617754 58765269527105338 146583508093309870) (.w4 126878683358896950 16537000686584650 126452867589670146 300444453656399290)) (.seq (.w4 96619225694804917 12886663932117834 258473041120661034 210900428597433310) (.seq (.w4 67486539901373206 56929982686496298 167133852750513750 179516140451597886) (.w4 177262639834664762 124773462272316330 124905425124132442 300405274855670082)))))) (.seq (.seq (.seq (.seq (.w4 54960976558988651 128005150323444478 312652223781211634 31462428602209642) (.w4 36247988657914430 16537245666451802 167553080171233498 123641892999860290)) (.seq (.w4 177405009453319814 57213596800323654 64424550359961054 71427296946101029) (.w4 307583385105272854 127157650298575798 317153023124117178 221704346757564038))) (.seq (.seq (.w4 56509084481950578 283201994961522106 102676753313369226 61437924650585630) (.w4 96619268661642806 317156399041680186 241439170753270762 99011002807158406)) (.seq (.w4 25545307043631110 167834572451939826 47780400964471551 211600469491777982) (.w4 25579818201453214 57359513790782937 20622283445833614 127727338798252654)))) (.seq (.seq (.seq (.w4 146583520947538682 31605037632168758 110834145907119210 63686927209303606) (.w4 98871824457605066 51863201143890099 52847891116786202 110834145907119210)) (.seq (.w4 102527906865155638 122515001003286706 177404004289679370 317156403382784938) (.w4 144611667214143126 141092036036559451 132082328360125130 280560404320554966))) (.seq (.seq (.w4 144613406662919074 184156616456340606 41308044140544586 492939875385542) (.w4 20055695534129174 31599412296614454 177401272718661238 140109781197591466)) (.seq (.w4 99999292070630230 110556665256020746 133774889123384398 220893602019481154) (.seq (.w4 166849534547659626 167975314256237194 131382631120703038 127300968904072538) (.w4 122515000995025898 37510442886664979 130535195205634298 142643429616455506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 8092656840540882 247775789286359246 40465839697363254 38633701360997506) (.w4 11751719900479686 633320879621166 19492749893107718 167130863556035098)) (.seq (.w4 131382630944805530 308710698040495674 31601100303830582 127727338881487978) (.w4 177262897513566094 177404640086004646 23715557432001067 141089480273893834))) (.seq (.seq (.w4 281548100760178394 33989136506883110 167692563537396670 131382630944805546) (.w4 140107534883560794 33747213919652942 7252286437527509 227644122451083402)) (.seq (.w4 11752841081330450 74184984695638 255655637153546258 19492749893112790) (.w4 177123542932849178 167130863565738918 137158361247452734 308710698040495766)))) (.seq (.seq (.seq (.w4 181343618971930010 132085515238704002 264378745743541726 315045219577204270) (.w4 40465642119569750 19634131719359998 353529546479222 54540963072774998)) (.seq (.w4 178672230833128990 19496615638275010 128287329655132810 131382631120703554) (.w4 98871970486881838 128005987780857414 110835047888653374 18894603841377386))) (.seq (.seq (.w4 177968779745362878 51861779509740566 167412338395514278 128004630613529250) (.w4 264378745743541122 132085515238706734 26392082312626731 178667966014359134)) (.seq (.w4 109429459593535298 126034662223977566 126458631326081738 19783158401270298) (.seq (.w4 211121290019290 51867169828967346 167548609322354110 146441271652979366) (.w4 128145492627235638 128004484520283682 181627254366866494 264378745743541122)))))) (.seq (.seq (.seq (.seq (.w4 239081190760844846 115765262404885505 55805667659680938 294496417855243802) (.w4 52847521865075490 181343627613903498 264379557440588862 122517462011153966)) (.seq (.w4 176136580040594194 184867807287647730 128285474162674990 179373839598948154) (.w4 186520588941202414 138978284803260542 248618178497937738 130541388602482458))) (.seq (.seq (.w4 71852477309587162 127582662921619430 294502070121995262 269725073716087934) (.w4 131382631120703038 179514577083899226 171773843594218234 4406278983064202)) (.seq (.w4 248618625083442490 4438924052963099 11610849232225278 130534409153872198) (.seq (.w4 138948461730145078 204990308758001106 54959683668216966 202454190664780738) (.w4 44830132299963490 52149486637092382 775153568515338 11611205714247694))))) (.seq (.seq (.seq (.w4 167834568178204998 137158361247453862 98871983498661526 108334874376867842) (.w4 54964107446656865 255652871131694682 124632557407641074 108305084527480538)) (.seq (.w4 317156399041677306 181766364016086842 177405009453321770 181343395648965370) (.w4 144188715894510614 44830509033034686 492604873835978 20759099518288210))) (.seq (.seq (.w4 108301481035628654 144191090981801734 177827226213094314 167975314256630422) (.w4 108336575168322906 181768021919994869 226383562424615023 128285237942753906)) (.seq (.w4 54818928988459022 137158361247454166 238205514676014742 128289563093310106) (.seq (.w4 54818928988459022 137158361247454166 26960447316790934 142641307771404502) (.w4 223429926289081358 270151598395690758 251628414 0))))))))
def a1 : List (Nat × Nat) := [(1633,285119424167259243364199781849720312220469297328529439),(457,46953048498640271592638119776570075967085659660319),(1773,702377203156078601017975988838601935298605),(1025,1544931373350463240816456477910680382106796688388980801596),(703,7626800089683416812732743063969833),(181,74957865446148930460262407),(146,7748477227934829230051262248583233),(2092,1188498911164399764703177990297),(150,653384186354163269640214890798469037490217),(1220,5132046384833039917111913126715464),(1698,5132046389064427859715704914600008),(1990,23928010624150302131242156014174306311),(1251,2230289602237392981249876783144548202126098440),(769,23386847580520687329195085836403794787856426713095),(27,2044765637432639622),(1766,5192893613643552174964499207315528),(1702,42540427911502140419405054144167174216),(1919,517455257897888678335013266391078628309555104138212833138970765329565534794904866517640372230)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 239609458818751997 95912716657302526 55241141475019906 314201895265568278) (.w4 128287329655001158 131382631120703554 144471449289563482 115622789733457407)) (.seq (.w4 54678208683379874 112523051576526362 137996562839833574 33848141322457998) (.w4 184725394503172234 39195590453696186 211129854919678 10485292933382466))) (.seq (.seq (.w4 181343412820312422 132087611144342382 176982796924030978 127586777549444014) (.w4 128287316769969198 128708365265871670 144468636101837742 264376984770381286)) (.seq (.w4 188382364937063982 54959683660090306 19320638829169798 50595249763713026) (.w4 135324470217086134 58759716142517886 253829481392440990 126033369475255530)))) (.seq (.seq (.seq (.w4 269869586542172474 99575395988480298 179516149022262806 144608780877631046) (.w4 177262764512576990 144471449335567270 128286230079933850 168258548971049962)) (.seq (.w4 200483492243250358 97886146699531838 137156376867046938 98871824473198610) (.w4 33184336935063190 33150973612332281 33182872359472702 70985090007577))) (.seq (.seq (.w4 204708941055987566 140109351654200778 128004128168545342 131382631120703038) (.w4 177405009407188314 261284282007459531 261317262977078730 193028103258180725)) (.seq (.w4 55243095672818818 116186620086650398 128146965775064322 168290590561996334) (.seq (.w4 108441226456009725 116184257777436194 96480777551547406 79781294412767) (.w4 4015371483679238 20764472620025862 100987886280180074 105909235748900614)))))) (.seq (.seq (.seq (.seq (.w4 59464679326812174 55522758129554098 112808787106925206 185007122981784718) (.w4 241299876336047070 128146961545634374 137152597421003406 126878584613441174)) (.seq (.w4 101828802066718042 165020110477790062 54678178692240295 168259641203694710) (.w4 179516149087800354 98872095049322046 183843746255146394 110555561443394434))) (.seq (.seq (.w4 127727338943351886 127163615955686311 36521384704153274 176981864981009366) (.w4 166990512577907566 131382631120704150 260686414915373818 270149034339798594)) (.seq (.w4 54683878052400114 173180793146508834 240737587769050638 179516149059490774) (.w4 317155844990766662 131382630939429626 71436240065339 31745157993663998)))) (.seq (.seq (.seq (.w4 126597500491599882 68892686443418730 283522626092469730 240739275691203274) (.w4 167270415645348822 122515000947315354 127727338900885306 302520941423401659)) (.seq (.w4 132090931162845198 633677337133414 52003685250565462 31745952443990018) (.w4 103518034186145802 166990121736145786 167693830689854098 177262764512580258))) (.seq (.seq (.w4 1906189287134122 90283487671029466 260438705909728102 126031432419839886) (.w4 126595189748991642 290137060482026730 227227957156714654 81701108008165678)) (.seq (.w4 106611686229087366 105626717024749098 252137328729593066 171777451202252818) (.seq (.w4 179516140451603014 128287346798693958 137152421263385398 127727338896690838) (.w4 4298344332628794 130537866593116610 123780375772857346 109288773784509694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188949752620457142 173181364377161246 128286131331337878 83496701578257206) (.w4 29207201426902546 267615841054819014 136452277205143338 79167154409643866)) (.seq (.w4 175995968081171418 308007328403231450 136168680544211566 114951121155328998) (.w4 247947021142006661 136586155732181733 114920180220500870 44122282798023902))) (.seq (.seq (.w4 492591960228354 4433361879760902 129413933784694902 167553084574993990) (.w4 313216715782163866 166009267152819186 123782467251539742 492935553912003)) (.seq (.w4 291545156755459626 132935295989646206 201610560332828450 261003691722344130) (.w4 128144440339535466 122515000946795318 102532743084315530 168678945994640418)))) (.seq (.seq (.seq (.w4 165859938661405378 34973268028752622 226517762867528670 93805713062432566) (.w4 114493969094741518 286339407457753726 180923571241687278 127724401177332930)) (.seq (.w4 58478773706760902 118574553107729050 99714196386942226 171632418675558738) (.w4 173605075727617822 122517427699913434 126034335871472622 186126997049385014))) (.seq (.seq (.w4 176001220869427926 308007328399823858 114951254309671534 193028747477195257) (.w4 286333617758342334 231446392447503842 176416127526309162 186130626284946962)) (.seq (.w4 102530595495547662 294643331565818586 137154053413475278 128146961545630698) (.seq (.w4 122515000946789950 62143660702993147 132928600135769146 263957319112917794) (.w4 169662918539808566 77057951887594170 107878748778465010 95071405398625414)))))) (.seq (.seq (.seq (.seq (.w4 55804976187116126 95351574718516166 54961612229905358 177544531567512506) (.w4 308007328403230106 213291719371362926 308004841547697954 179692006486774382)) (.seq (.w4 217518775735228229 100700896380390714 102951149968098858 196401516566349974) (.w4 102530595383876942 28362810951012138 175996144077964078 169804957558181402))) (.seq (.seq (.w4 137292424377602746 308012490986427318 95812527851246190 254250332295203441) (.w4 183877692569355162 118155622099915574 118715513932552830 55804323308833946)) (.seq (.w4 105908196296427050 128285362607950778 123219581714502358 137434033786521586) (.seq (.w4 137855705053208298 95775917681476402 179655585201590078 264134147471642418) (.w4 181341922438881225 137860429442258090 71573502031102770 179655585125437122))))) (.seq (.seq (.seq (.w4 127020954392662082 166009267209052342 137294894085771074 263360508811875254) (.w4 118573346310658126 67486694518754454 99714179145991918 146441271656256682)) (.seq (.w4 169668033890296630 214277892221766382 177544531467898394 278453314813234590) (.w4 292805583851133007 11751999075457734 492600540726582 26114253736051466))) (.seq (.seq (.w4 261423730881269542 134619309677283966 173038702695488818 167975292781268438) (.w4 128567503229227690 136875228403925450 122662399946859206 113506848148622190)) (.seq (.w4 95071396808166702 218923831172204082 308006997722859506 137434033786524270) (.seq (.w4 177544531467902698 261426316409216307 21751700909263474 129415694939790214) (.w4 236816102 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1026,68010305501970618035101768),(1028,10080991471463308436839745015382162),(235,23112682186381681224868080510105458215943340613636),(1195,2821383229065612604649532059046459234393014418),(1257,626470505961055435807301460040),(1761,1257824460501575722926412832925),(702,626470506440697809369298436211),(1276,72844717445312271174148157),(1555,626463553456852387992290877513),(1868,42041703610524516717745427631049351232),(1806,47267640312738331357664005530623127371961242925273176467432524615407903791312178599615345164812941113614737455669967538835504033626151452717)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 66928503450311737 107878186319682930 118713787335903506 55804323308833946) (.w4 105908196296427050 71571693853805498 28222047693114782 128290241614250774)) (.seq (.w4 169664486378770498 173464102073471706 136872273626335982 214276633676812102) (.w4 179378426629656090 19317082656804670 3313702564070842 12459174007341974))) (.seq (.seq (.w4 129412276050657346 78887384585411970 272401254929729758 62559877483404422) (.w4 105906637223823502 294639367319260090 168683558639051462 170224176272839362)) (.seq (.w4 214276985751017426 308006997762313754 177544531396727406 49441884580679490) (.w4 212624540507926 123079136236864858 167834572472913486 178390206221062822)))) (.seq (.seq (.seq (.w4 79907916193533762 78891855536131877 134621019169555922 192324948404276078) (.w4 294639302847957930 98455551949742790 127022122482999858 71570431057794026)) (.seq (.w4 186096516894887746 208787283292390930 58201499231652062 28503522669563690) (.w4 28222073361859378 317156399038404554 169668033844679562 177544531392533482))) (.seq (.seq (.w4 166009267310366530 28258533441212210 265784355340622481 189225399365211242) (.w4 282396270913851174 111821614837074046 54678865809706286 105908179116557866)) (.seq (.w4 167975314256235450 127020954392662082 173604873922355382 137576188571882170) (.seq (.w4 170371188694388126 179374135956282914 137435575608085230 95671373910318826) (.w4 54679316765021481 262545958544674606 25829493094156482 70714774061518)))))) (.seq (.seq (.seq (.seq (.w4 134623741998071922 125047455345348258 317156399213908874 168960502443483698) (.w4 278453314911932222 118579207712247390 222722755634464274 95631911667441778)) (.seq (.w4 122661004204248510 137012104716946274 27937265490792270 28221923038789842) (.w4 294639302847960050 169668721057538758 137292424387302214 308012490986427318))) (.seq (.seq (.w4 3981317773005422 2469183425938874 123782570358014414 271420705475858246) (.w4 178108739843595598 168683558639051462 137292424387302082 308012490986427318)) (.seq (.w4 219342984693912174 243131151724776962 188658871847947938 40047832230071778) (.w4 27373460821573790 263957319087887430 76916497092775186 186128371385173538)))) (.seq (.seq (.seq (.w4 128287321064936206 169804957558182794 137292424387302214 7392525794481078) (.w4 317156399213907762 122657787302447970 263996841503297358 191051146921843761)) (.seq (.w4 1486078013931638 125047416745299698 263956301382491054 167129974437907870) (.w4 137292424386122706 308012490986427318 7392525794480750 317156399213907762))) (.seq (.seq (.w4 83812801487215951 124344137282819374 136586061141182658 40606633038384934) (.w4 255228240453902062 26811735209738510 70375313572162 2322290968305310)) (.seq (.w4 131804766101511762 125047455345346562 168116056039559818 166009267216389002) (.seq (.w4 169101248524260030 124769266212081474 146446915210903762 128007996894585654) (.w4 126738272282543778 26388775173033714 40745072713866326 47922581516387066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128848926709452618 101691251422994546 167693817804557166 178249159496897186) (.w4 177544531392533454 166009267310366530 313215457197364210 275818348310892610)) (.seq (.w4 136308421516400077 167970993533551054 294639302847959722 177544531455451698) (.w4 313215457197364210 68576908813209666 234015070631954082 183878134906029477))) (.seq (.seq (.w4 68616202240724498 919425911951566 233980238376669394 153197414108696802) (.w4 154886319805108494 175715523918106946 157419676202504546 158545614765101442)) (.seq (.w4 159671540442796450 40466913576817090 167834555253721982 158691076734259878) (.w4 168960506739233494 158968123593265398 98450702950798314 278453314911932222)))) (.seq (.seq (.seq (.w4 150664916720099890 149960374565146802 148975186376200354 147849252108570754) (.w4 147004797112619106 146723300689383502 294641343133324154 16255259362758755)) (.seq (.w4 136305857604128875 111260945394898026 2330022026087502 168960506875547074) (.w4 136875705146346222 175997909333509842 55241858919108674 169662957234883346))) (.seq (.seq (.w4 137294893981049394 196368502428996534 148134609724442818 175996144188722982) (.w4 137294486091407542 313215457197364150 270286387483971650 84091480368940066)) (.seq (.w4 134617565970337907 41308044369399922 633342354587686 27233539393519630) (.seq (.w4 161360441844107606 162908605757067766 164175281808282146 164879531891823170) (.w4 69316805815766274 171632410085099346 167975292882588082 169668033890291262)))))) (.seq (.seq (.seq (.seq (.w4 166009267209179618 162349190538662546 173463883028960070 177544531467899542) (.w4 7392525794480438 317156399213907762 309662588548353606 105067082854895154)) (.seq (.w4 196400704841517898 27516380218982422 1478544766078558 161500045465550898) (.w4 168116056129736262 98454864782495294 278453314911932222 7394200819016242))) (.seq (.seq (.w4 317156399213907762 129410570999209295 313211334023253794 166009267346411586) (.w4 306003413762642618 2463402118677946 137574844216841942 190772120114235586)) (.seq (.w4 178108739843591970 308013672110826182 275815449069687406 279156534235303757) (.w4 80996849185655902 17384981975472598 166009267214945790 177544531462394694)))) (.seq (.seq (.seq (.w4 128004583471779650 122092582292197811 134616642704446566 177545441989427274) (.w4 126883343473118746 27373460850941586 317156399213909062 52425026042104379)) (.seq (.w4 137576506289755250 190212730873777682 72130773965280366 167975314256235974) (.w4 78607043511915450 106047400518814438 2885953883016010 128001585325999562))) (.seq (.seq (.w4 493137451225522 123925833330131718 102953349031599762 275775600465350466) (.w4 161500445035135186 179375106665285774 176001220867723070 54683019249389634)) (.seq (.w4 111821000699087798 97182858612901418 263956382834558594 134583035536936410) (.seq (.w4 2326332706196022 159388016739024966 499055889417526 182615294269918658) (.w4 102954401463730634 150443178 0 0))))))))
def a3 : List (Nat × Nat) := [(567,636377349640498545356471607324),(1483,5352527328862515514648263941609187886278189115),(1276,6936813530863398101053),(1662,1025081455549104816997514076314),(1050,5395462648389491688083405121093643),(1875,1188480775321575000624236929053),(1959,71117612745061226714277711209977561100),(1147,165630648514579324504341556002149575236050463451885490454096521884288712382254586057711355803730357222361330534793227)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 78605299796480493 77055563818929454 105484424758756882 7396773448190914) (.w4 294637808243772890 169668721057538758 177544531392533482 166009267310366530)) (.seq (.w4 134588279692005170 2462977040260818 169668721057538758 177544531455451698) (.w4 1345254821235819 26248372654900258 16119813429858982 211784414447870662))) (.seq (.seq (.w4 95182199655567141 122093016083925654 126735098425055302 215961678053704434) (.w4 7533564021768770 168116055988049794 308006997753271238 214276698101322350)) (.seq (.w4 177544531467898394 137438212713940978 313215457205493482 244781090342637634) (.w4 7533563942078094 313220271968292310 177544531596218434 192076553433712238)))) (.seq (.seq (.seq (.w4 199503294750066909 221175467777008266 54678208653626058 61574525966288410) (.w4 192042764754557198 128285633107920494 166009267142729910 127022122495708978)) (.seq (.w4 71570431057794026 278453314992410306 43284802944011371 81000946584458446) (.w4 166009267142723182 263957216206589462 179378426629656090 187431052260347710))) (.seq (.seq (.w4 54678621126726825 134619571679074846 129416029727948870 18225923517519054) (.w4 27373456518086782 167975245405553414 178108739843592874 308009171123114954)) (.seq (.w4 132933097006633582 278453314864880974 125754364074595306 146446915210904010) (.seq (.w4 13760501955633974 55804954694584957 218639414142897490 32440964047114030) (.w4 68611623791825962 98447979898149410 214276698088612402 124625230096567834)))))) (.seq (.seq (.seq (.seq (.w4 313211510240906110 177544531596218434 69070790287757122 183877735688769349) (.w4 105489918173715110 308006997659551250 179373805316412014 137432341535199038)) (.seq (.w4 313211510240911082 137537818545819714 137855588962343038 69037418336421394) (.w4 18085980598116118 26810497998849414 215961785402982518 168116056039558598))) (.seq (.seq (.w4 294639367319262090 166009267142726358 179373805316410902 125757001180448754) (.w4 103515835154235850 13728366899957490 146446915210908658 137435575608091446)) (.seq (.w4 105630474197376746 256502785068434970 129409887997203662 7533563859638266) (.w4 111816353454820822 313220271968292342 308006997890633794 214278308674212462)))) (.seq (.seq (.seq (.w4 177544531467898394 137438212713940978 124631460957495018 105625162267172786) (.w4 137856271896221486 58202972414482434 128285633114349282 137292424387305654)) (.seq (.w4 136872273626338230 137438212713940978 49191958131089130 136310856934166066) (.w4 98451347196809886 94084705575667935 128851696920240778 247490775425156302))) (.seq (.seq (.w4 128287338217801078 214276698025697462 129410304700648986 40048360348916502) (.w4 50459489874542610 165296981110358038 313216329225278122 123782798159581250)) (.seq (.w4 137435640150560450 308009411494747882 187430562634207854 54964605844791217) (.seq (.w4 218496645134617298 122659402213034666 79875970087982286 775278151147286) (.w4 26248376975032338 111819712075993694 263957216206587890 168116056039558678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294639354386386494 179379607754056390 137435575608085230 136872273626341098) (.w4 216392986406654962 292805759886102070 173040850188174186 213154144002054082)) (.seq (.w4 285492744756858222 55804082790664974 105626721366771226 136872385174770630) (.w4 98168596704202550 127022122618127914 177544531392533482 166009267310366530))) (.seq (.seq (.w4 134589718458212534 192326623441526422 146446915353250730 166009267142730550) (.w4 137434033786523442 177544531467902698 290421301366923311 27232719033271606)) (.seq (.w4 236513152500040426 54960053200427150 168116056153852858 294639367319260734) (.w4 308013672110826182 179378426629657198 179655580906622782 289888240216248118)))) (.seq (.seq (.seq (.w4 47921954484323693 122376857627989666 167834572437261694 278453314912719818) (.w4 21612049163718450 136867699489050438 137017623759102662 98841747923737934)) (.seq (.w4 105626691299644450 213711914228844058 308006997865204770 127022122444591726) (.w4 137294894085771074 136867699489051574 137017623759102662 211713213584710990))) (.seq (.seq (.w4 134615457006158038 313213460096028254 278453315041955906 2328629366591282) (.w4 317156399213904086 17382701202835679 211662472028354 203859082983964686)) (.seq (.w4 186131828954170222 105484424757972270 79872632956980154 171208922083820130) (.seq (.w4 128573189907746238 167834568178078350 169668033890292390 137013011114691310) (.w4 137434033786527054 177544531467902698 313215457205489142 179654816532467778)))))) (.seq (.seq (.seq (.seq (.w4 216527999706243119 112806777236557062 101264211390040338 105484424758756882) (.w4 167976061523266498 176001908033523262 98451171104727222 127022122482999858)) (.seq (.w4 137292578967196650 81741794083148726 310120666965942469 134617900960386442) (.w4 57917425700636894 167129545004356354 166009267216388770 124767960542023490))) (.seq (.seq (.w4 292104855516155382 295164191883071310 121958497791574022 177545463464398414) (.w4 221139507250270830 105625162258389570 128286328946890074 166009267142729910)) (.seq (.w4 127022122444590898 137294894085771074 292104855516156854 289851350623915854) (.seq (.w4 136417029522005326 193729102217681158 19775002524196990 26810506564141182) (.w4 236509579243225862 289853064460308294 294637846890615446 169809458545894086))))) (.seq (.seq (.seq (.w4 168819915278983730 177544531462394562 179655581000601410 289887849374224182) (.w4 129412026870601977 203582405578002214 212530057123938 137574796895265390)) (.seq (.w4 262833768726335310 214281671633077878 178107167841127898 173604874038744014) (.w4 179375222613414590 137435575608085230 179656470086360810 52116901868277558))) (.seq (.seq (.w4 195141553504060406 224974486629974894 125891489441192170 128287351130755746) (.w4 173464106372895450 168679903613618926 168960420971356342 177544531560173378)) (.seq (.w4 127863897463494891 46937492155210618 27233543663321110 224410089401287250) (.seq (.w4 58058412405491194 167975309989453510 168682871474033606 177544531392533186) (.w4 213332247769845570 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1504,3772812934553356419310361893781516),(1972,4300383401487583061804589924638766),(1875,7121289991447353647177),(2210,5213205722019422469975922159616042),(794,460562964281869478504134311981),(567,3772812934553356419310362229350412),(580,41874576550431715251414788591497740333),(1333,349850320751949441621778345406720442089500),(2059,6936813530866217017417),(1594,29080371668268747438953094763875098650),(1515,140694105907085148244670978241098273697033117279404043)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137013427594270637 289852913871297870 317156399213907762 273810415569833762) (.w4 26811868112819626 306455883041931726 270850939168555142 178108422008144506)) (.seq (.w4 317156399213908942 27234140667417727 146446915364789842 230743275275920182) (.w4 306035242537883559 175992725259360302 146446915249312722 47085912450638646))) (.seq (.seq (.w4 22307834699128238 59750307397309546 103519868138231718 13299737967005426) (.w4 98450032979021406 278453314911932222 137013427594273330 289852913871297870)) (.seq (.w4 317156399213907762 316731214587926447 292104855621930790 167131911491361842) (.w4 294637846891139750 173604758087078618 137294713595171518 7397215859446710)))) (.seq (.seq (.seq (.w4 634540624904710 4439267580248842 136872780170985486 132936236596798150) (.w4 232149860910015275 278452997038998998 177544531455451698 127444330669578151)) (.seq (.w4 43846228286185670 167553084611300922 127020709440459422 166009267142726358) (.w4 177544531426216830 187431052354326338 217937835640955557 8799999521391230))) (.seq (.seq (.w4 102536754528590278 187396164115959630 30611020293276150 134615491460140538) (.w4 125045659994495774 50455134936441642 6122379248862322 14707623749813482)) (.seq (.w4 774062631092350 26955010739208210 275353727068865294 125748999547589702) (.seq (.w4 289852913871296430 136872690197139254 167834563882979974 146446915248919210) (.w4 168819683483001654 278453314911932222 267474429230617587 263992202918694270)))))) (.seq (.seq (.seq (.seq (.w4 129381864383389817 262835718565462394 177544531455451698 237608911534100290) (.w4 136454295798353462 263958771057624550 167975314112450290 317156399213907518)) (.seq (.w4 173464114958504774 177544531392533482 166009267310366530 137861215456138226) (.w4 137713116311492527 46942367117017102 54683646112893878 92542150848220726))) (.seq (.seq (.w4 127020705145360114 98451050853766090 308007122314661694 136453492681282158) (.w4 54961212776415315 66506737708369674 57920058694633166 12174177266110114)) (.seq (.w4 179375106766343742 179656822114683630 166009267146526178 215578597270032194) (.w4 183882455675240529 213294241470291278 308007908284764834 169101248528847470)))) (.seq (.seq (.seq (.w4 179378426629657410 125050741094813502 213327055165001506 97042554988334685) (.w4 134617076218003818 102954994008790186 294639303023857730 137435223579759318)) (.seq (.w4 177544531467902698 97042177033803759 129409888117267994 146437728160255682) (.w4 169668033890296630 125050676632818666 137435223579757410 292527032466382570))) (.seq (.seq (.w4 134623462878680170 215545972607877814 173603606905426594 179375222613545666) (.w4 102532742957961022 137435223579758414 118856031413968618 132932165097692438)) (.seq (.w4 129412284525912186 167975314155570850 98451347198381594 103516238918394418) (.seq (.w4 278453314911932222 54961212754789047 244290569592573310 183882455675240529) (.w4 134618566583065374 98451050844066466 102531076510650174 278453314901189170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47921125567398583 202456475617264946 186126997042962474 12600061927169562) (.w4 127865233021272410 102536105878951854 146442478538395470 178249464447050550)) (.seq (.w4 179375106766345166 137435575608085230 179656470086360810 279998741960166882) (.w4 46654483878577258 127866053464365154 214274593601427442 12174181561077342))) (.seq (.seq (.w4 127020709440328334 179375106658079686 137435575608085230 179656470086360810) (.w4 136305900416863714 267724487784865902 292524572672199094 58201520714483598)) (.seq (.w4 167833511520050734 166009267169333926 177544531458331330 271873751393571826) (.w4 226237043730875701 225254252217311842 131802429573765074 271834864644984414)))) (.seq (.seq (.seq (.w4 137292424386384838 308012490986427318 53836012865000046 134624253369061154) (.w4 54678860553361410 171071633507027062 292104816958704458 176001908033527854)) (.seq (.w4 166009267209052342 278453314903937722 289889459868996586 117735363761739421) (.w4 55242451410421586 99714187805003506 171636717898236250 170086475369352898))) (.seq (.seq (.w4 128287346878909258 169668033844679562 168960652767339058 179378426629657286) (.w4 179655263079042878 136275673660985158 124771899041579850 117446905248546822)) (.seq (.w4 137715564511823186 117733323738778538 100560154589071186 186128371385173538) (.seq (.w4 167834572472914702 317156399041680038 178390206184756106 168960652770746550) (.w4 137292424387302086 308012490986427318 125050741047235182 128570295099789126)))))) (.seq (.seq (.seq (.seq (.w4 132928531351248431 71612431668694 126735570871584086 216669566068526474) (.w4 87475579786169258 54959692251073466 96059424142985942 166991607875051054)) (.seq (.w4 167693830689723022 178247905329484450 137292424494650318 308012490986427318) (.w4 125050741047235182 128570295099789126 294072504529229755 105064737802749266))) (.seq (.seq (.w4 100700896511858522 132928531554960922 167975314256761486 178390206184754750) (.w4 308006997762318518 137292561826517614 210375858439918518 266487965400498693)) (.seq (.w4 225397588161135994 12177742090536590 167691859339837818 313220271968293542) (.seq (.w4 173604874059714626 137294713595171518 125053756124500918 29629143396325378) (.w4 308010515275517730 210376206332400238 11054200043414297 183877636721410394))))) (.seq (.seq (.seq (.w4 271838352242445182 109568294388045658 167553084654685746 137294486091403934) (.w4 137579392588125110 51304425005621294 123919433858228394 45248681100117118)) (.seq (.w4 294070988364776586 167693830689591946 313215156699206306 98451050983002178) (.w4 278453314911932222 129412319027864114 183735623822640267 12740850870453718))) (.seq (.seq (.w4 57917636254565194 168959231102360966 177544531392533482 125050741188792130) (.w4 170366507347808070 213715101096025646 128570294984450610 137718871650239751)) (.seq (.w4 136170037676018022 183874492775210478 214138589092712238 225393069926584098) (.seq (.w4 131804766164813454 13300094240362078 215547759187656966 128570295028880130) (.w4 169668033844678206 168679031768814298 201429698 0))))))))
def a5 : List (Nat × Nat) := [(1311,1605823814587609867874574708793807119914770444),(1680,196021752479676814528319960643443848519692),(1733,2332657863312899260499267403522060),(2250,460562964097212863492408057888),(1276,846778995466723401),(1875,1563334790867144002471774958522519669207979681823574974588),(2078,38387896309805344763682863),(20,23112470277570236016077715458862914225863930519582),(1531,584375104274444547727158681633),(1735,2843689415956978476783839745193735548432539744),(2059,56825527678431684979073057),(290,1361020678724170445075288082199467934912861378043783118860),(1536,812263021160017308062310651790362563337908560831316493594535561478177)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137292424381798401 308012490986427318 125050741047235182 186096744538771270) (.w4 54959657908115322 215548201625521078 137855498841820194 125054104016984066)) (.seq (.w4 294639303023857730 137435223579759318 177544531467902698 211463755544368114) (.w4 105484424757972270 136557148525759418 112106280836860206 72274724018786082))) (.seq (.seq (.w4 202032721375071986 101126124060874566 87611300634233646 54679488595953398) (.w4 118573028392764954 211461712054783278 169668600780360362 126880006312891066)) (.seq (.w4 105350748264276014 216252138199780078 179375411548720162 317156399086117046) (.w4 137294486091402082 278453314874971062 6834592319311163 4441178720640390)))) (.seq (.seq (.seq (.w4 129415694920390502 115057065191868098 204428484058614974 97042116935880486) (.w4 110832479397808394 98872502994408474 105346032381793450 127019498370048178)) (.seq (.w4 169668600827941842 126877850239046334 216247061521178670 278453314860682274) (.w4 137294893993758542 294638998072660918 119179147110060938 119137425830251257))) (.seq (.seq (.w4 137435575608086042 132895010271469290 306178355258529614 46521997246534750) (.w4 97042344364277874 31740467781247770 134624334750877202 180921200400471210)) (.seq (.w4 103374827134587938 167834568178077226 178530874954814118 313220272014955462) (.seq (.w4 308009171144085570 278453314908263022 137576313096442858 181207550091760663) (.w4 200096528594307054 289716767740727113 127020705145362262 98451050853766090)))))) (.seq (.seq (.seq (.seq (.w4 308007122314661694 100565433150673518 47925316412607414 178390206222766750) (.w4 267192743782157503 215124816646051738 54257803313122710 92261533696102218)) (.seq (.w4 215119873226642154 134623669108804806 71144941527569674 494073716738314) (.w4 190488334374469654 136304916935937630 178108739803487534 289854339885245126))) (.seq (.seq (.w4 278453314874968930 55524575014489926 67485500477737750 54680132834233030) (.w4 317156399086113962 99995688509181098 171632423007356674 166009267209047614)) (.seq (.w4 294639350100988906 22869848321984259 289145318029590718 63687881869296330) (.w4 238623617797655698 98451003599162774 102536105917353790 137435223579758414)))) (.seq (.seq (.seq (.w4 105486383380635370 277186642140171562 134624270562037342 492716544431634) (.w4 136452277184431462 116043670796174822 167831381272762014 278454556158399142)) (.seq (.w4 126457793847829190 119138482351707122 146442727663666706 65938174099792694) (.w4 128287458441365026 179374995109647062 63164939578838846 48348925740254513))) (.seq (.seq (.w4 178107494246319622 114354987144025038 127021190596988130 296924650686325298) (.w4 637267924287581 292808508538033978 122374461184483450 136308039210960390)) (.seq (.w4 127865203035936926 178530630178506498 289854339885241286 278453314874968930) (.seq (.w4 105486383380631366 175997909333511466 120826125493145666 128287458441365026) (.w4 179374995109647062 63164939578838846 71428331943564889 122379065210769138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 253968994789428830 9500993796506982 46935958809542670 313216380651898174) (.w4 137292424515620930 308008200281592758 54297983853859438 53132007587255397)) (.seq (.w4 46380134325358158 178107167741773318 102536105919321038 137579392588123982) (.w4 118574553128309782 308009171022054930 177544531467899502 317156399086117046))) (.seq (.seq (.w4 183840271589510710 129411661995640294 190350801185740446 87188886287093538) (.w4 99714179145992330 128287333954294954 146446915357840266 166009267209052982)) (.seq (.w4 179375089469428410 179655263079042878 119138482351710254 63685927603701507) (.w4 289711334808291990 211464675642248510 129416390622250470 136312278425738950)))) (.seq (.seq (.seq (.w4 127020954216764058 317156399213912246 173464114958504774 177544531392533482) (.w4 102536105870169074 137435223579758414 119139805201374954 291260253511452418)) (.seq (.w4 105344829739306798 216249763085487018 146441271745518926 173608683564245814) (.w4 179375222613545666 102536105869773550 119138482243441686 29493001531231614))) (.seq (.seq (.w4 96058818580909762 177544531455451698 267513234308138754 18367631900483173) (.w4 129414329043289359 4581985178157258 121529950170190478 313211334281203522)) (.seq (.w4 132927457842630722 166009267140501022 203475430875533118 634759701529893) (.seq (.w4 132934720456038038 127020696570371614 146446915249574854 137861215496512310) (.w4 166009267109825194 211458735696711486 271948291608743750 106189532962589254)))))) (.seq (.seq (.seq (.seq (.w4 64676660714473910 271979304668040898 211466355075780390 137572821249625326) (.w4 167833661879684410 317156399213908646 169101248521773618 278453314911932222)) (.seq (.w4 34982466860979186 225399916026855426 29634155631545422 128287346835657370) (.w4 166009267209183414 173464110663406406 278453314911932222 63156916463537958))) (.seq (.seq (.w4 123923135924344589 224976801618657282 79171715692044318 167834568150420558) (.w4 169808771334214310 173464110663406406 177544531390302958 308012490986425162)) (.seq (.w4 119135888190149230 58201498235801378 292813400580886210 774071262446574) (.seq (.w4 22315754573725822 146446915249312722 177544531392537398 166009267310366530) (.w4 128145642852912442 46515314054832371 127863914615342510 79025905945090298))))) (.seq (.seq (.seq (.w4 211467132312946290 52566420474629922 128287346835656266 169808771380876230) (.w4 173464110663406406 119139702121892590 308012490986425162 47892384802083438)) (.seq (.w4 137715564398970222 273107485029236870 132928234937716070 86350440013171114) (.w4 271555812121183890 136451448319970554 178247905366315678 317156399213908942))) (.seq (.seq (.w4 126455637774373570 96056477841036274 137433260658200382 211498326826753770) (.w4 200764696559946565 34378699683732922 20203962287064434 129412319057088290)) (.seq (.w4 17945097267520090 293930246581321994 124625019599913806 167130863571766522) (.seq (.w4 294639367319260698 308013672110826182 169101248524259950 278453314911932222) (.w4 119143129496097778 60261246 0 0))))))))
def a6 : List (Nat × Nat) := [(2059,6936709921680870875169),(1536,5363677711431964451790654214188923426255716476),(1285,72543777158889541642821697),(815,13873068525755959238729),(817,113648177362985671123869761),(1932,42041298039091074419564660919513727135),(846,6936709926631491838017),(448,3306347239948375708585851256938527),(2108,299479723054674030296770266578855961813009),(1502,542274562734674970100025901087),(830,42373706450085321756827705410728575130),(459,4442313217922863372584617463111711)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 35362268620724089 176001732074997050 126884524597519046 217791269676155147) (.w4 197387671170916498 178526412373036834 146446915357840326 168678945994646326)) (.seq (.w4 137435575608087234 292527067926044394 35086991377896102 29634744187815306) (.w4 267757128440287010 64670480341995334 167834572472915834 137292424387302054))) (.seq (.seq (.w4 308012490986427318 289852729348133486 29634704382463290 295064259677851426) (.w4 167134694540906310 98451347196809890 278453314911932222 183875132861129266)) (.seq (.w4 118855464339869146 92542017582466990 126454774388690726 64953917942205754) (.w4 137435640101670642 169101510488039146 64709126472143554 1477840265085057)))) (.seq (.seq (.seq (.w4 198795651641705790 61434312621495598 54678208717588618 137573547090976878) (.w4 265644833314900378 313216715782164262 98451020918231106 183875132976467466)) (.seq (.w4 211462184450591994 137297917611414514 308009149531362230 64672932606841454) (.w4 40744737976393087 293376797124395010 212624791899698 265650936389640386))) (.seq (.seq (.w4 52567425561985870 134617389848138858 167130863496533882 167975314256630418) (.w4 169101248521773618 278453314911932222 128572541215904754 201891875391376698)) (.seq (.w4 218361765885578790 37084364735192578 313216651347825310 137292424515620930) (.seq (.w4 308012490986427318 293652941143773806 35115474636573886 29769137938956294) (.w4 177544531403801150 137439071711726986 221454592437624554 15276664197680734)))))) (.seq (.seq (.seq (.seq (.w4 313216715782160502 137292424515620930 308012490986427318 49055146152923758) (.w4 211396159673946 137720593932288434 110553018895631858 313220194558218054)) (.seq (.w4 137292579134443586 132935055472399286 171069911149877311 298436170050376598) (.w4 128144856957914154 168960502450557658 278453314838270786 105485094832901702))) (.seq (.seq (.w4 146442727663666706 55243151518540598 128288673984088850 179374995109647062) (.w4 136313249151520574 176696481685083031 774071262446574 2463049931751450)) (.seq (.w4 123780401392982062 270295797581023350 178526635703731590 76918185196196806) (.w4 196403011266872142 176418640034074402 120826937006299198 186126997042957434)))) (.seq (.seq (.seq (.w4 289858536112984970 213430404773517430 168960515341094410 99714196384057774) (.w4 308009170968187662 128572687293682286 177544531397252986 37123148502863682)) (.seq (.w4 126316068465477957 48203631556889790 53833221019993062 196403011307376454) (.w4 220325446609211170 65655994755780290 169101248524389246 289852729440145218))) (.seq (.seq (.w4 186126997049379766 120832812598236042 124626097564879186 119138207455057842) (.w4 171632410085099950 166009267209047614 294639350100988906 65694705333376890)) (.seq (.w4 11330611243450669 46094682133168130 53841016504521830 58198797706270674) (.seq (.w4 166989189792341382 178108417713443470 244118019129152462 214276934186509110) (.w4 213432204345542462 87190509845679378 65940884318391818 211463314059363874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 166009267209047614 278453314864881846 40643367991710698 294072032038159333) (.w4 126879971951973006 71430921922713663 103371687442317426 128846774930709898)) (.seq (.w4 292101273424173118 124770322552521546 134617398556558206 127020696516495178) (.w4 98455431720145874 105491593266794306 146442727663666706 213432204345811766))) (.seq (.seq (.w4 87190509845679378 128287458441365026 179374995109647062 211467067933265726) (.w4 136693290408414730 222439708491711350 271555812219227586 137717239668214650)) (.seq (.w4 167130863450523094 11332750191037978 268597618932778118 292104855621930590) (.w4 168823609055579970 177544531462394586 308009291227271874 317156399213908590)))) (.seq (.seq (.seq (.w4 199924210221095091 168964346448516766 203756557993317062 124485952835885165) (.w4 31177526457731394 249879739149782478 70714494616710 129411966863343730)) (.seq (.w4 123921164735288618 128707588007332426 178529380342370954 168824175897809850) (.w4 278453314838270662 175997909333511690 87189268775768130 83952954839730002))) (.seq (.seq (.w4 128287458441627186 179374995109647062 136453986639875902 296748942439059186) (.w4 196407280414166854 99999596910022434 203724053541752562 213432204345544486)) (.seq (.w4 78463810551745810 211463314059363874 128291066231983686 169668033844679562) (.seq (.w4 177544531392533482 166009267310366530 312903467712187914 47358635403182558) (.w4 774066936947194 4011162303528962 136308412854509702 126032828225224770)))))) (.seq (.seq (.seq (.seq (.w4 254388827863584350 178530874991254594 313216724371706810 168960506879217730) (.w4 136447784707100478 79349604673065970 87049175438922509 226943406021512714)) (.seq (.w4 113367665424276798 54676537906497406 259172141483884678 124628090384353690) (.w4 313216715782162638 98451033803132994 100701532205682498 168963122347051962))) (.seq (.seq (.w4 126038184096109246 78326229876412194 169664516349953562 128291212304523826) (.w4 179654193632186174 79349604673064742 45107810316001021 111252986693095246)) (.seq (.w4 183732913458847758 167553088824483974 313216715782163994 278453315041955906) (.w4 168963122347052390 126038184096109246 78326229876412194 169664516349953562)))) (.seq (.seq (.seq (.w4 128291212304523826 179654193632186174 79349604673064742 52430583580659533) (.w4 128006357317783118 134617566091614218 129410527998838990 254531511021539142)) (.seq (.w4 216667040580701114 294637846861646374 169668721057538758 98451347197727422) (.w4 278453314911932222 137013427594273330 240035634442903598 171635455260170306))) (.seq (.seq (.w4 97041850535844310 124765452073240190 243267400845693982 306037471702747038) (.w4 1618603522719962 167129604990114502 168960652770874250 124908380035158726)) (.seq (.w4 278453314812447614 216667040606128046 179660249498323498 169664460441457642) (.seq (.w4 128291212304523826 313213700551151046 239296339796234306 167834555156989394) (.w4 86946195065606822 58515371102505593 128849377605260633 102336934))))))))
def a7 : List (Nat × Nat) := [(66,21104030019034270271284784203485667357),(1902,27085596589657093804735294045723811869),(1551,21270183518507384755465322327842226204),(1580,46590159604700505227339841636116967894613676523546),(1447,46224918330632479206410970870078706411678830133321),(710,2843644497520800975744701868403909509393940506),(2059,846766347861434433),(1539,10993665232843573118489670913908882),(563,846766347861434414),(1728,56825527876591168094838801),(617,5152281722488142119565665165885457),(415,9087116257544082555543507822706752),(780,1617701300868572419663000862647992680039546344273977897037547597709329)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137571537067252369 167133191399868030 79308579174290082 137432315696451038) (.w4 54961212663996138 289853038503729166 177544531467899890 294638998072660694)) (.seq (.w4 86310618200870462 55242125021351178 276767407098759954 173604818032070238) (.w4 278453314904068802 54961212640136714 289853038503729166 177544531467899890))) (.seq (.seq (.w4 294638998072660694 59041245851913790 254950120058064478 279439963274676362) (.w4 94508326703796986 109849335749086118 61575543909714874 70727200051889722)) (.seq (.w4 146441271581674366 169668033890296630 98451347197727418 278453314911932222) (.w4 137013427594273330 50174414701305902 291538624143884302 132930717555560270)))) (.seq (.seq (.seq (.w4 258189547588226598 167691872232479250 146446915247346342 134617827917636406) (.w4 54961212663990826 137294893993760782 166009267209049014 137010146204131510)) (.seq (.w4 234864181413748782 87188886414494105 101688073142208034 169101248525178826) (.w4 47078121393196554 137574397617571174 105064467214568874 178390201984814926))) (.seq (.seq (.w4 54961212649573102 91557615450658830 177544531467899890 127024574909325874) (.w4 137010146204128138 217131257880977454 199924326225220689 65939106115160470)) (.seq (.w4 55241158606916014 186128371427247634 146440498571318030 98451033665119030) (.seq (.w4 54961212633058826 91557615450658830 177544531467899890 127024574909325874) (.w4 137010146204128138 234828997041659950 58056153181100563 217091735538703302)))))) (.seq (.seq (.seq (.seq (.w4 72135129130797998 289853038510149214 105626558148052694 258188100172711450) (.w4 137294893993757226 308012490986427318 175996105670726254 170228538988400190)) (.seq (.w4 195836323696579306 51861779495453234 44550181904254374 137576669481599574) (.w4 167838373417784426 313216715782165158 289853038580011846 111537682985716358))) (.seq (.seq (.w4 244116339820791470 216667040563924722 146439776965038806 258187082265862966) (.w4 294639405975013930 98449788131151386 278453314911932222 105308667283710514)) (.seq (.w4 83390430132901222 11337749568624538 1486078015504386 131806441142026442) (.w4 125047468231428082 169101244208587462 244118019165063918 62989704821673714)))) (.seq (.seq (.seq (.w4 113930220290378062 258188100172711450 137294893993757226 308012490986427318) (.w4 175996105670726254 113969347464203838 105063578137465613 137573555714328098)) (.seq (.w4 182469956887710106 4011020583641594 1619101963453354 292243235134570950) (.w4 105631364346875046 175996144252814874 146446915357838874 179375089469428438))) (.seq (.seq (.w4 137435575608085230 126457699488046826 244118019165066226 317154350308069106) (.w4 213436439245918919 98455431670333642 179655263173021506 91553844581306166)) (.seq (.w4 105485816339302126 186126997055147158 87196552881312650 171632410085100818) (.seq (.w4 166009267209047614 294639350100988906 51863201143885099 20478664084362306) (.w4 3983001429152418 1625840827565498 234824697894473310 171632410085100842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175996144169847662 166009267209052342 137294894085771074 91553844538708918) (.w4 169098890601369106 15979187724029750 79315253533418182 105062229520452775)) (.seq (.w4 132929489133444482 146446915090058538 177544531392537398 166009267310366530) (.w4 79309416806420278 306002103725526770 182470060035866670 241153808703488550))) (.seq (.seq (.w4 244114544524460610 169099959962242802 317156399213904326 250973745799432398) (.w4 112105451970435314 94091057746220818 107736241752574606 293228242861624262)) (.seq (.w4 72135928031152382 128145243501825630 169662918715707458 137435575608085230) (.w4 179656470086360810 118609995357425462 128849377711168429 192467034514066994)))) (.seq (.seq (.seq (.w4 4575413852643458 19914966635708438 137571519826564162 175992716773231914) (.w4 308008462470815926 179378426629657198 134622857397997374 126743787046636074)) (.seq (.w4 137013105402516586 46904246011502638 51164779361928506 137860296255016498) (.w4 167837913876596338 168960798807495334 113931156701646354 137435575608085230))) (.seq (.seq (.w4 44548481265245930 137013105402516586 277220088069300270 52424716607751597) (.w4 109706287493088554 178108417713442354 126739174464754638 91696085166392562)) (.seq (.w4 179660249498325702 279161111640246478 775402702315650 205687965937238022) (.seq (.w4 21048181071089086 137572254482632286 313216715782165146 137292424515620930) (.w4 308012490986427318 91696085112132206 179660249498325702 131773933590613794)))))) (.seq (.seq (.seq (.seq (.w4 278874475042506750 105623607417307458 12033100402728530 196403114294051018) (.w4 80437498532400834 136312716524986082 294639302847958182 168960502425264838)) (.seq (.w4 137435575608085230 244114239753101034 317154350308069106 179656564373786414) (.w4 213402063547600694 87188886337951282 101688073142208034 91558581859847010))) (.seq (.seq (.w4 175996144218344970 308009171123113498 179378426629657198 191021439835115326) (.w4 79168786549375046 294639367319262698 308013672110826182 126598527040950894)) (.seq (.w4 214276882736288754 179378426629656090 291646055359647550 251709013076410494) (.w4 292389684885259666 12176586747086330 87896387728641534 167975309961269026)))) (.seq (.seq (.seq (.w4 168960502454752210 171070306356104718 76916166398251770 169662145499563538) (.w4 176001220856980018 317156399213904074 137434033786523330 177544531467902698)) (.seq (.w4 136448841281216559 46944849646257446 70383896429826 86625438105409430) (.w4 292101977911526774 167975309961662278 146446915249574854 127443278349411126))) (.seq (.seq (.w4 78323541281803970 170086475434493466 126456226108609274 65939389702018610) (.w4 101688073142208034 169662957334368066 137294893981049394 289857848945742774)) (.seq (.w4 2327998088449778 206817688488182122 178108739806762270 179655267366015678) (.seq (.w4 186126997049380390 78325783284353866 170086475434493466 166009267325440762) (.w4 146446915090058814 213470124674458422 0 0))))))))
def a8 : List (Nat × Nat) := [(1834,22107721399309914698320206259582622170008874270858),(1542,4462645157824648691578273241071660),(1668,2576150780028420452552677733515278),(1276,103365032697929),(650,4888607937478767535799603537641498),(2059,66800051350141795354116127),(1420,72543703480021081224273993),(1516,2687546087277433264953282104723919735865327647)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 278453314864879537 128146901376635882 129416493709039539 241157502386638414) (.w4 50173037013572474 306033683461112082 213435850726514782 289848911141080634)) (.seq (.w4 167975309930987722 317156399213908874 127443278349404910 214276882776789758) (.w4 55242593191530010 137433260652694290 308009170968190698 177544531467899502))) (.seq (.seq (.w4 241585005436313782 124625139933058090 241153808703496698 104919851270864966) (.w4 260999830502968926 178387448778132910 98451166813430470 214276882713089010)) (.seq (.w4 186126997042957850 69182154371830666 171073767983615334 117729569900663522) (.w4 101688073142208034 166009267209047614 124908380217873386 177544531570789246)))) (.seq (.seq (.seq (.w4 183701200749006658 316452174650220254 18086113956398454 124628107557799302) (.w4 13308542607622262 124060729495191594 167412347122815622 178530630178378394)) (.seq (.w4 317156399213908934 127443278349404910 127022122452194042 99714196369903438) (.w4 278453314841285390 166009267209047614 294639350100988906 117731090277142074))) (.seq (.seq (.w4 111958602780806419 212026818027787534 129410274523814458 127022122420081618) (.w4 54679733361247798 317156399086113962 171073767983613870 55241476530836194)) (.seq (.w4 128285323909597970 179374995109647062 137292578955403446 212064708300182454) (.seq (.w4 136448377302881873 54960976549973266 137435348006279870 308012984938864362) (.w4 177544531420320366 49892957016662062 52430781284156718 167692881543894122)))))) (.seq (.seq (.seq (.seq (.w4 179655267300348582 78323541281803814 171073767983614686 170934177328337634) (.w4 128287286836666550 137579740517830462 59045510837278602 173602344204832350)) (.seq (.w4 97886052163195714 171073767983615074 308012984938861282 103516234588295790) (.w4 137435575608090670 125896153830203114 353318144677394 136727898063576782))) (.seq (.seq (.w4 237496429562498890 189790290634804734 70581652400446010 214275830516880030) (.w4 55946280633306650 186126997042955986 69182154371830666 171073767983614686)) (.seq (.w4 55241476530836194 128285323909597970 179374995109647062 289852016332578998) (.w4 278453314911932222 189262512246820678 49758254874559861 1484020726300678)))) (.seq (.seq (.seq (.w4 137576961684868702 178530630178379658 317156399213908934 132930447011810830) (.w4 137294893944739786 308007122277700534 212064708300182126 136304259644593221)) (.seq (.w4 137009446242420098 167975309855753442 198831093751812794 124060141094772241) (.w4 195140883628072467 26811868112428430 70383904165374 49611496038536498))) (.seq (.seq (.w4 198800114225844002 168116056040084122 179655267366015674 137857586241146406) (.w4 186126997016349538 166009267209046858 136867433075253430 127022122452195210)) (.seq (.w4 137294894085771074 317156399213908918 91550142170043923 126877609840678378) (.seq (.w4 179655267366015674 76918253783288674 101688515481897498 294638998072660694) (.w4 212025203069883274 137434033786523330 177544531467902698 137580573712523974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2471308160767506 261001831957859934 90990967609825014 212025203248140102) (.w4 54678200072342650 132931795637570322 214275929294181114 294637808243772990)) (.seq (.w4 169668721057538758 168960502443483698 137294894085771074 105629353209336758) (.w4 304774381989987866 237639447537718298 70729068397140570 2467014309514110))) (.seq (.seq (.w4 313220271968291038 137292424515620930 308012490986427318 214278308664644206) (.w4 240842244374990642 61579516711867418 98451055218854098 61153305760140411)) (.seq (.w4 212058411807476666 99579123937383181 134586291121885910 170933129348847498) (.w4 254950119833149074 54684367645380390 313217785231381534 168679031902507074)))) (.seq (.seq (.seq (.w4 214278308638429890 198793379559575346 177544531560173378 128287286824215090) (.w4 231592455691998235 129412026882657402 275356677845096606 254949102051196978)) (.seq (.w4 55804082799842474 181061735945013958 61575638403583074 175996144236168730) (.w4 317156399213912246 168679031768814294 98451347201921730 278453314911932222))) (.seq (.seq (.w4 136873746667872818 244115644045888223 253683487026646466 212058089755577950) (.w4 137856568223401337 275357055726589418 27514202642782090 136450606350402282)) (.seq (.w4 129410321949728882 294639062366753438 137292424377602746 308012490986427318) (.seq (.w4 214278308664644206 146446915210903762 61575638424298294 51580411012549562) (.w4 175992725448630778 146446915249312722 35678492138775350 52425520007152398)))))) (.seq (.seq (.seq (.seq (.w4 254811040371772946 137856568343203622 136306995585289258 308009123760512658) (.w4 126598789004726894 127864185033397234 317156399213903914 192320644905732231)) (.seq (.w4 136449103162575414 212023369114255426 146446915156380602 177544531392537398) (.w4 166009267310366530 212059197928707058 184436570880285993 237636681578782850))) (.seq (.seq (.w4 492600664724586 27381922119092790 26251705674433286 123924415823151170) (.w4 178108422008541838 179655267300348878 136867433027540938 171632508909063730)) (.seq (.w4 128288691055299342 179374995109647062 137435575608090806 146446915084820202) (.seq (.w4 47078121155568438 128010196906476946 59748933066886734 98451317141473242) (.w4 278453314911932222 308009188147664842 131770669437751918 213303117160174))))) (.seq (.seq (.seq (.w4 273104676012628038 134623278150653514 98310661218702054 55806582526774198) (.w4 89722869790344722 76776459646470334 124060141085204114 98451171110621862)) (.seq (.w4 214278308806070082 313215457197362650 65797763251245122 99577010833525566) (.w4 169662957272499738 137294893981049394 249281369939317686 78745856875235938))) (.seq (.seq (.w4 61996751310620202 308008157472688338 137435575608087150 253721046387597034) (.w4 249320667661927801 98450999304198210 179655267363267122 177544531396728778)) (.seq (.w4 218538632764524546 137434089536163005 109286865612414698 178109993974828870) (.seq (.w4 126598436976399310 186655498158281714 136308455804305990 146446915344600098) (.w4 280459696120865590 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1924,82211125026753951110930443),(1522,121506974556233),(1412,10993665239493144818286584585617484),(695,584366036076418854742812860445),(1286,2332756900933893730147218543984652),(1506,1346937100276213104080673382429),(21,477901076229038001571649265681),(1802,549703714127796914861705338926),(1552,9736497510378468493783464726593609),(440,13873109074647628800073),(559,940945659776784402861458530351),(1992,2623856875726533293524891133676406522655000905913744089117)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 280458532055228193 134623797838418025 218215075824475070 175997329617522502) (.w4 137294486091407082 146446915090322358 275324372144038710 109571202180255170)) (.seq (.w4 280423652514273338 105906654409590974 41307992829794370 1337562381353294) (.w4 492600537318434 26248372679934734 129410321949721038 109991584958185558))) (.seq (.seq (.w4 212022703463795470 167975309896781362 169668033845858986 278453314901189170) (.w4 126598789004727274 313215457197364210 310786547179524162 136450606562608254)) (.seq (.w4 166989228441148202 41311677751693966 232150393340362770 123921559832956734) (.w4 105906654457044626 278453314946145198 27514202641336034 308005765066593350)))) (.seq (.seq (.seq (.w4 313215457281643118 136135421529362498 136589754698635350 137860120195831026) (.w4 40040113944203918 55523191892017170 137436696698883010 775548744834794)) (.seq (.w4 126600455593853710 493137522791410 136304749415957254 97887989351908978) (.w4 317156399213907762 90427686999591407 232149216613565646 249319684045605406))) (.seq (.seq (.w4 126601868496409234 123782428696581106 493137420812746 775548744827654) (.w4 58058373792465678 136870194729919026 232191350259393222 278309935895217401)) (.seq (.w4 183877636702806110 127581688016472958 775441361476038 182607722242834446) (.seq (.w4 167409014199615946 175997355388113562 308013672110826182 137435575608087150) (.w4 45426011643911914 273101927273529469 134616401908007662 167973347101971562)))))) (.seq (.seq (.seq (.seq (.w4 137435575608087210 7394200782315242 317156399213907762 242990988696718942) (.w4 255235168250829758 26811734933570286 70375197180074 4011145248050986)) (.seq (.w4 136312591939733990 166988841791455574 177545472055120526 179655267467989946) (.w4 313215457197362650 97886700870242370 137538449652911710 136445070291050114))) (.seq (.seq (.w4 78605329879472138 105906637223822978 175995955276090298 98455551949742790) (.w4 166009267216387902 70724537236264906 37337292351016770 295338459134492694)) (.seq (.w4 16255255097180906 168116056039953038 313216346414060426 27057773495390274) (.w4 136727945431154698 69457156975298274 55523977943782566 78182073571804690)))) (.seq (.seq (.seq (.w4 128287351130753202 179375106766345162 126598436976397038 70724764953809906) (.w4 134617231084818242 105593977676959550 178812848082849074 185990408465484398)) (.seq (.w4 183874518653274678 89724257028610118 170364114901604806 136867433002503614) (.w4 317156399213908874 137435575608085230 126598436976402154 97921915211289586))) (.seq (.seq (.w4 237636849082507733 136453475429060422 98455551949742790 103516350587544114) (.w4 278453314911932222 127867109989457627 17382868756273066 105483299476801042)) (.seq (.w4 4158488267918266 15974325775699782 103520903100565926 146446915247345118) (.seq (.w4 177544531392537398 166009267310366530 136310796727160334 94619258153406046) (.w4 84797212287503714 136165948854836290 314341344335171398 248903115327735522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47359657347063298 36943622919094542 70375187349514 4011145124053114) (.w4 134615478490044662 168960506747756250 278453314911932222 88176243455757786)) (.seq (.w4 136304311240953642 137013427530828226 129417799387914950 10625858838235551) (.w4 9507406449024018 211451982972038 224828260058071042 134615624509882710))) (.seq (.seq (.w4 177686497305498250 317156399213911786 136588414782868954 129413603159640510) (.w4 192319455120627959 122096632424372246 169662918501012582 177544531392533482)) (.seq (.w4 166009267310366530 137010932181440458 131807347383110047 9641065831273786) (.w4 291547046534905858 254387174187925578 137294790820431922 136589540055258038)))) (.seq (.seq (.seq (.w4 87894721155369406 86628105400683230 317156399213904074 306596629166070847) (.w4 123217563116307806 126601868496408142 55523985419506674 134618549617365774)) (.seq (.w4 294637846922599342 137292424387302102 308012490986427318 61997507372454510) (.w4 88176243456937762 224867503337704158 69741105832070897 55523849047448638))) (.seq (.seq (.w4 224831369709554614 146441537875544478 169668033890296630 137294893981049394) (.w4 85504145669198774 82826783511519790 137858479610076778 20907684161064734)) (.seq (.w4 93102012645969710 78047392047631686 52144474410259558 774530823554198) (.seq (.w4 27374281151676434 166988897576223494 168116056040215182 126878653358738970) (.w4 118715037187508958 124908307024905950 98451926980167310 7391950153255654)))))) (.seq (.seq (.seq (.seq (.w4 137432311591800626 179375106665291498 54683019117928630 69740491680844726) (.w4 54961079530752662 137294902615935930 317156399213908918 14285411559445619)) (.seq (.w4 27236318212197938 182610741656358470 90848812559826994 124767646905863970) (.w4 90885410071710238 183593825304386105 90846540796828219 173043951162427918))) (.seq (.seq (.w4 307867432804485022 313215092183991950 124770322682023438 97182016791842326) (.w4 61857349556308798 95351776615663146 186128470317009870 308009170946950674)) (.seq (.w4 176001220869427822 177544531596218434 49296551477317442 127864215138272762) (.w4 183597789489073990 302097178456167914 167975309933093674 98451029369888950)))) (.seq (.seq (.seq (.w4 278453314911932222 124770322682023438 213150149538286282 166009267149276690) (.w4 317156399213904074 97886168124293466 126738014584345823 190635793530426474)) (.seq (.w4 136444997367826066 53837486194623874 137856568293656690 167128479877633122) (.w4 294637846891008674 169809458545894086 168960502446101318 177544531392533314))) (.seq (.seq (.w4 179655267467988802 54960954968840138 55523934969072570 105484416315624386) (.w4 106331280743277106 249888023229076702 267753086639211666 137577773384540254)) (.seq (.w4 128287321065070702 146446915357840266 166009267209184054 173464110663406406) (.seq (.w4 278453314911932222 136411317139341658 225394422683997782 128287333950230074) (.w4 317156399213912246 173604758087078618 137294713595171518 64983990))))))))
def a10 : List (Nat × Nat) := [(440,77680605087607842818039853),(695,734149966079459357),(2187,645244159693553589232920018480786234925201),(755,145379344163379250635284509),(1335,145380192731621039784140829),(1304,145379713116275123335798813),(350,403612280980198972444427673629),(495,272404543123158006693180039333575202672383001622847517)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126601868433362753 69774816863785970 216387794893213477 306177917223900990) (.w4 48768144677736262 200762587650655470 137860386508963858 183596213236991354)) (.seq (.w4 134615624519062750 313215156698418126 124770322682023438 105625162289711838) (.w4 120967103256005350 102955977558656562 169662261341263018 294639405962306098))) (.seq (.seq (.w4 137299098735809418 106370854545331126 191058890918007713 17385243937018474) (.w4 49751254073939542 240872338140758022 232719103003656802 175996144206679842)) (.seq (.w4 137298411570533330 126601868496409526 58620971588064242 55523337993782810) (.w4 106047400542931906 308007212394551210 146446915084817006 106331121687274294)))) (.seq (.seq (.seq (.w4 85363412439239390 75933940614924670 230743309486229618 7395936003100402) (.w4 136450812573323058 55523337989721614 105484416290458562 1483114651390678)) (.seq (.w4 13309371494769350 76071599704837726 179654627309717122 177544531560173378) (.w4 128287286824215090 183875132890581103 293512208946109718 26811734957694350))) (.seq (.seq (.w4 4433233031135554 166987347271286898 178108739836121742 317156399213911786) (.w4 179374995109647062 179655267374010174 129408526515504666 26355412994296782)) (.seq (.w4 639136256298514 7396163709112102 75932081970941746 1478149556734066) (.seq (.w4 55523337994440286 167128990893540890 294637846891139750 308013672110826182) (.w4 137435575608087150 214278308664647402 183841590176845274 237362980394442882)))))) (.seq (.seq (.seq (.seq (.w4 59744418912997190 262690630152034718 271697670493772354 167271605478952738) (.w4 177544531392533146 166009267310366530 124770322682023438 136867433038416606)) (.seq (.w4 137862048689234630 16122733977961791 134619357022331530 137853810816909690) (.w4 98455551949742790 278453314911932222 179655267363267122 136448239899449290))) (.seq (.seq (.w4 292104815727578930 128289099235004230 166009267209183414 173464110663406406) (.w4 278453314911932222 136311299199113451 236519015176933106 224409874406375802)) (.seq (.w4 313215457197360446 166009267346411586 179655267374010174 47256775777258970) (.w4 70873693626873 167548051008323698 317156399213908874 35678397735210438)))) (.seq (.seq (.seq (.w4 270849977352126598 230746364338966070 313214439369410210 137292424515620930) (.w4 308012490986427318 47221591405171310 134615624762038687 47221286488447390)) (.seq (.w4 317156399213903914 72522033638867322 124486004336954006 100002865419197658) (.w4 183740416858590602 166988841723692802 313216702849290894 137433162003976258))) (.seq (.seq (.w4 214277892221771498 47220672309169626 137574277166468550 136450413189603438) (.w4 71612142780738 230743272018608242 59750314844195550 63124871759989318)) (.seq (.w4 136313171804884046 177544531392534942 166009267310366530 230775737619253982) (.seq (.w4 202738981370136273 59184222055369286 225254371464679006 217377587139117770) (.w4 51159646827774946 128006932570899334 58056909248073514 53837700797630662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59184312436858990 167836496583137542 169668033845858982 168960506745524954) (.w4 177544531392533314 166009267310366530 97886795231464974 134587265956384550)) (.seq (.w4 53137745558177750 137576416300700778 294637846944482962 169809458545894086) (.w4 173464110663406406 137435575608085230 97887989351915242 137855082242838310))) (.seq (.seq (.w4 271589609282541982 103514568238369989 134619429967824094 165859346927124974) (.w4 48914027659460854 9500332404311270 4151899788083222 129408526601355874)) (.seq (.w4 136308425739542054 230743319161801174 167553084611298622 317156399213908590) (.w4 278453314911932222 124770322682023438 115019154492689118 127861346118605274)))) (.seq (.seq (.seq (.w4 136585880812588706 88878427586367266 167271605312363570 179655267363263130) (.w4 9503025427978186 212452741808642 4714729527771254 71187183374130)) (.seq (.w4 178103697391288434 20758824631864774 97892601996321478 137292578883048102) (.w4 88637931012559798 33574766528630433 31042269234929978 137579014519460966))) (.seq (.seq (.w4 125757860064993938 178529380342764170 137292424386253754 308012490986427318) (.w4 214278308664644206 5985185202376214 71745299218846 4151762365775986)) (.seq (.w4 4433245948543170 124065531278721122 146446915084812358 97884364132000566) (.seq (.w4 131768178353703382 4433245921943578 124065531278721122 146446915084812358) (.w4 97884364132000566 128848230860365195 266066367342775214 88598408677756714)))))) (.seq (.seq (.seq (.seq (.w4 137292424345619326 308012490986427318 106333711707476590 136867351307683182) (.w4 4011020590587278 124065531278721122 313211913843834950 167973179797213250)) (.seq (.w4 253961069476414782 35398182009905302 11330611214484586 4433233030873102) (.w4 20758884762845302 124060141094764614 166005285772006026 146446915342767046))) (.seq (.seq (.w4 214278308664648502 1514369052511706 20201969353826393 266209136162574114) (.w4 19915190006514926 167975305666429450 317156399213908590 12175233871580686)) (.seq (.w4 137536272190606046 249883570523149802 41314469651349554 166985590427418958) (.w4 294639058071655054 168960502443483698 278453314911932222 124770322682023438)))) (.seq (.seq (.seq (.w4 12174009639964254 146446915085863646 309376745388057398 197384329693955042) (.w4 49336660970774690 167130863411986954 317156399213912246 168960502443483698)) (.seq (.w4 278453314911932222 97886795231464974 168709109383628094 20903685310055369) (.w4 167270664626833870 18405298633380506 311385891430274149 127020979884204142))) (.seq (.seq (.w4 137715504436022798 48343338020308198 48624817302866110 136868678452053382) (.w4 48061854445804942 70583060991773886 134621568862456702 308006997794820794)) (.seq (.w4 129416618263515758 106332590681554986 97892601996321478 183840748316070566) (.seq (.w4 286337874102788218 266209136237810338 114772888485167866 103514576709421862) (.w4 168677988118105678 166009267142727626 1481693109489474 244288340425903934))))))))
def a11 : List (Nat × Nat) := [(607,1173635167400500085615857475771),(540,90060105614687721247078052202080780364),(755,2166321038680989725),(1940,19109133198924181072420465483372961804),(335,734149966079311901),(10,734149966079172625),(1198,734149966079189021),(559,6014201581209552945181),(1735,5131853235053160229409924795572235)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 317156399149687493 244286536530725598 167692885664662153 31604887305687722) (.w4 17666276669068394 292101144579084102 18370092750802722 247489276314845426)) (.seq (.w4 266209136307277646 49751133794665450 211116994921114 48063323344666626) (.w4 128848235176725694 103514576799468462 1481693007253234 167269492159087934))) (.seq (.seq (.w4 146446915239875230 177544531392537398 166009267310366530 97924646778244622) (.w4 114780885760673113 278454186744546802 53588786008362510 123782570503505033)) (.seq (.w4 97185302549173338 105626704139847186 294637846935309226 98455551949742790) (.w4 166009267216387902 137715379914214926 137579392588121586 137855077947875438)))) (.seq (.seq (.seq (.w4 97886979915057634 107175751890472418 211880986912424646 209490811660733898) (.w4 113513574182487922 55804082790665022 105626721366771226 146441271652979358)) (.seq (.w4 169668033890296630 173464020598723290 126598789004727274 136587731873896394) (.w4 53554817059064274 292104855671344962 89020668387856162 113542956004217842))) (.seq (.seq (.w4 134618467787804321 125049452618386338 50033656748479835 127865233163226266) (.w4 183875132822982158 54682194399926150 146442727764724662 179371928310457142)) (.seq (.w4 122799327761204762 88739146355904326 98452412242136906 278454538940124994) (.seq (.w4 166009267209047562 132932040360267598 211231966071518 52568916080662510) (.w4 186127937739887722 105484424757971774 317156399101316026 179375106766345098)))))) (.seq (.seq (.seq (.seq (.w4 308009411494742766 126459172492874350 53554817059063622 292104855671344962) (.w4 89020668387856162 192355949483201522 311385642385739557 211232966778322)) (.seq (.w4 211885900142682734 101263021784238462 105484424758756882 294639302826855362) (.w4 169668721057538758 168960506738450994 137294894085771074 126456505318183862))) (.seq (.seq (.w4 136313171804882758 179654120580778458 65554354365468354 136448149903971433) (.w4 129410300448541610 128282347370126802 317156399213912246 168960506745524954)) (.seq (.w4 177544531392533314 126881384994644530 137431791742291362 136313171804888810) (.w4 179654120580778458 65519169993379522 13869370796053851 25123318877588606)))) (.seq (.seq (.seq (.w4 71144825563452946 127863162927254442 279998837299024998 23434310119137446) (.w4 122795458076409862 292104855461891914 88457718478737194 167693817731942874)) (.seq (.w4 127019498259944102 177544531392536758 166009267310366530 132933097006632462) (.w4 249885360260745950 27373460823409814 2323107015238026 187816358031461982))) (.seq (.seq (.w4 128707587867872170 146446915239088778 177544531392537398 166009267310366530) (.w4 132933097006632462 103409569083493086 26819500232611241 304213545040543750)) (.seq (.w4 137714787180414422 168116051744589298 313219778082182070 179655267504033858) (.seq (.w4 53588498205706974 102955006889366549 16117855057939370 53554821484449570) (.w4 317156399213907482 137435575608085230 126598436976402154 97886979947303922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 17347530830974770 493137448731870 219063512189698822 129411898028130914) (.w4 128144818391553554 126597285794353810 54961079522235378 186128470317009850)) (.seq (.w4 169660676545644050 16119813547693034 137434364544225058 132931975980719850) (.w4 136872273626335966 317156399213906386 129412022691204131 46944957038269534))) (.seq (.seq (.w4 26951244052627582 30898100003603206 167975314256237674 126598814812541906) (.w4 54960955077235698 105484416315624378 262831419194410482 137297917611413326)) (.seq (.w4 308006980539192246 313213979849200238 109286858333818946 128009260709481163) (.w4 46944892384120414 27233642447569022 64247464564690674 115901124915828674)))) (.seq (.seq (.seq (.w4 137571554235324498 136304749535628322 168116056012299566 313216724371706834) (.w4 214278308664642286 136871079429738178 105625162289711570 93382555538361062)) (.seq (.w4 213150162423975278 105484416290458478 166009267209045490 146442727764726762) (.w4 137435575608091446 27514978998132458 67070774198599702 90711377944317490))) (.seq (.seq (.w4 125749437695331434 294637846891139750 308013672110826182 137435575608087150) (.w4 214278308664647402 136871079429738178 54960770257062354 93383247026260922)) (.seq (.w4 128007748730391071 203582405665164894 53841553256547630 198795604381732678) (.seq (.w4 93382104642029174 98170903029156718 105484424758756882 128283854969310146) (.w4 178108662665646146 308009171123114958 179378426629657198 179655267374010174)))))) (.seq (.seq (.seq (.seq (.w4 206639452677672642 137711634674419150 219201908755995990 32306415562326770) (.w4 253683431065853642 167975310021696794 16117167700644522 146446915165425458)) (.seq (.w4 127869382096397110 257199767924837902 61859308171889718 105906654457038898) (.w4 55806105763515022 105765908367608774 99577010819894186 294639405965708862))) (.seq (.seq (.w4 136306999937140450 53554795532454386 98451355721469634 278453314911932222) (.w4 100880134020997682 235669032504598225 169659091678855662 16119860645798450)) (.seq (.w4 88035475905384226 307169247180694214 137010687378918926 97886979915056626) (.w4 136135528867500654 136450533579101754 61575874705296298 235668873567340058)))) (.seq (.seq (.seq (.w4 98449775241798170 278453314911932222 214276689498677810 16117167700641654) (.w4 146446915165425458 89865093293089590 132932040360791842 100875229141338846)) (.seq (.w4 181489454653706013 105629281166888742 57919543150708438 128291594621488734) (.w4 177544531392536758 166009267310366530 136587783495290382 88035475836963306))) (.seq (.seq (.w4 62004542465712838 89583571097685838 137010932187468786 105032543775557106) (.w4 99715734032550766 261003738847708698 98451347198379630 191191884389981435)) (.seq (.w4 220472635061895286 252416849439031366 213152606489615430 117592238235389062) (.seq (.w4 105484424758756882 103519155144952770 129408170009235186 235666245081570554) (.w4 62030539824106290 0 0 0))))))))
def a12 : List (Nat × Nat) := [(130,762625471875860474461229121556),(695,89617915781149),(380,89617915781185),(440,635550059147390846530914039271105337285502571917001509064663515122159090405204626572951743010467496499670759605560254475)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136308464450342697 89582153757953842 53554795551852406 126599909954490050) (.w4 137435631406486514 173604843856924478 278454538976169534 317156399213912246)) (.seq (.w4 173639942459167446 28782287441437293 167693173537178962 178390206221062818) (.w4 47925114630545130 167690141201930546 168995983179715234 49751915722638717))) (.seq (.seq (.w4 168815938142011398 223143219944690794 210200082703392882 167128771847456754) (.w4 278452997075440286 55242691898967594 54537445426136606 179379607754052566)) (.seq (.w4 124766714900321738 169668033912965978 173603606903595570 49438238013854602) (.w4 212624540507926 167127088309667118 278454186781381278 17804801069518406)))) (.seq (.seq (.seq (.w4 49751915735752470 145735131673198598 128851241661173158 167975314256761486) (.w4 278454564748071534 91276336978038342 14426015743152050 75365506989366494)) (.seq (.w4 108016613155734018 172760534733619206 315751437814005878 138284205198214058) (.w4 183877813026495302 273388371688885758 128144491874818478 60450060602118810))) (.seq (.seq (.w4 55241772829313762 54537445421418014 178667914408037030 96058517863338986) (.w4 128287398493361726 166009267214947142 130815544936566262 317156399213911786)) (.seq (.w4 208925679858654811 103801553696657374 198934039836691538 1623963896451114) (.seq (.w4 278452997046996614 196268106356695750 102249592868115162 176001684716852798) (.w4 294638998072660806 4442169951227454 48631985560033074 145735028593725334)))))) (.seq (.seq (.seq (.seq (.w4 145602223985336790 280848768572920938 145877149224999422 177545463464922758) (.w4 178249464449404442 119003105113478094 178667922998233010 169805769327972418)) (.seq (.w4 309838758383913818 166009267212718986 234157478896410806 221732048310698085) (.w4 304768515063873550 131242168259510890 128848913768058942 123785929167542470))) (.seq (.seq (.w4 102955560914721358 167694200119167726 178529380352070306 278454564748071878) (.w4 98026630707880646 54679583031494178 317156399088600590 169665156193520298)) (.seq (.w4 308009291271709286 179690503394759278 144045667602732705 296608402644111338) (.w4 242140311343144354 270293491272584598 775183639840110 3588928364019714)))) (.seq (.seq (.seq (.w4 304770937512725954 167975314256761962 178249464449405878 98026755455128526) (.w4 283237199812043366 196260117632846702 199499167334470362 178667922998233806)) (.seq (.w4 200342746284363842 173603606907003062 128850236790084490 27802114875425386) (.w4 124627420496989634 167133285875391866 55100412557069122 196268106356691926))) (.seq (.seq (.w4 294640045847286490 175997527149974230 280881908585925358 228350378165475201) (.w4 223421611141043786 130397288139530362 101406486559791694 123787191787004518)) (.seq (.w4 55100412556416550 55381896128307058 196268106356691926 179656877910856410) (.seq (.w4 169668033912965978 173603606903595570 79872666284561290 143910900129798882) (.w4 101405356963205090 102958116520927846 169805769084175914 97326061429134314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146442809146017314 294640045847290678 175997527149974230 48878204378096178) (.w4 146297458856099862 232994650855643646 128853741367794254 178390206222766750)) (.seq (.w4 283239677936083654 196260117632846702 199499167334470362 178667922998233806) (.w4 200342746284363842 173603606907003062 280881908585927562 144048970443458781))) (.seq (.seq (.w4 200768845521686506 280848966074828630 102955561111850430 55381896291748590) (.w4 55242434243791806 317156399088600606 96058517863338986 176001684716852798)) (.seq (.w4 294638998072660806 242112236191551038 188771387997227914 128849454990427006) (.w4 211323521489767302 296608618511796706 71496221007362 208933732850139250)))) (.seq (.seq (.seq (.w4 145874456280504910 167978763081158646 101404992046571242 178667922998234122) (.w4 169805769327972418 169665156193520298 308009291271709286 179655319022670446)) (.seq (.w4 100982315604418351 306042642878891478 4011145119727622 208928634994360386) (.w4 167553080381344766 101405236724437662 178667922998234122 200342935083748010))) (.seq (.seq (.w4 309837572787868374 29634920143987398 143772258695187518 196266925365859314) (.w4 173605062862381238 292703857607774938 16116046872385293 225536186799951298)) (.seq (.w4 292668874921282802 1627395348303914 313219778049413110 178667922998233826) (.seq (.w4 169665156393668674 176001684716983754 294638998072660806 292707362181549630) (.w4 207662139075532449 70375211597942 29626845752402542 146446915342766702)))))) (.seq (.seq (.seq (.seq (.w4 59747188332536630 142505238939109598 183877310538255994 60452032019505002) (.w4 179660859351305690 102958116445298478 169805769084175914 292669695266329578)) (.seq (.w4 178667922998233806 200342746284363842 173603606907003062 296644507281724298) (.w4 142500832302663901 123928641258622586 168818339081426026 128848235312128110))) (.seq (.seq (.w4 236933578356362158 283237973015074378 292666611460412966 278458576248839982) (.w4 101404588079515178 55100412557069006 179379607754052566 124766714900321738)) (.seq (.w4 169668033912965978 173603606903595570 211743916158456714 211712938811523914) (.w4 51589628012102450 139830840101373270 239471122241228202 142923268145876802)))) (.seq (.seq (.seq (.w4 313219778189137794 55381896296205330 98030732418552810 179656727591587286) (.w4 55242558861546954 317156399088600606 200342746144639834 173603606907003062)) (.seq (.w4 280881908585927562 46093011391415605 100416822979272098 71430771608590998) (.w4 142923285380404958 105772720257962950 127863128515872290 55529582945176594))) (.seq (.seq (.w4 317156399088600614 200342746147132874 175997527149974230 294639405962306098) (.w4 50462934458603395 27514198301541490 211740429575848714 167697288136687662)) (.seq (.w4 313219778084147878 283237517591383514 124628519926040106 196263910199724854) (.seq (.w4 55100412560216794 102255464135332822 294640045847286414 175997527149974230) (.w4 26783878995190322 46092324196124090 239465461384416846 197234594))))))))
def a13 : List (Nat × Nat) := [(1233,10939686985),(1200,86404850120166658979465793046229622829),(1413,316950433232180391382169649169),(1663,6369300595361726447100936516378635),(1683,143266933982772543584723101),(1276,8707795534233154953261),(1995,67103020647792303642583085),(1504,17226618877383407623971789202236313221917673617192997976333384462024375287767987046296703376134758426)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167976478103246721 127865452207739562 167128887809740246 108724170337357874) (.w4 101406684192640794 143341623714973218 55381896296210222 169665156187755478)) (.seq (.w4 196263910138647530 173605062862381238 313216346535563994 3982297193451586) (.w4 1627421375530426 143341623860858514 124631616682004250 231732918292778434))) (.seq (.seq (.w4 313216715782165134 179372920405165610 108723032006920874 196263910199728718) (.w4 128287398405542618 178667922998233922 176001908033524550 280881908585930934)) (.seq (.w4 143767706150571653 52433628855211542 183877980405438258 280845551497579374) (.w4 108863765267552846 67773598403202610 178667922998233922 169665156393668674)))) (.seq (.seq (.seq (.w4 175996144325432778 166009267209179974 272542395163839962 200348312362488846) (.w4 166009267209052342 179656774903860798 23855874028377103 62141444543552250)) (.seq (.w4 66502502915316670 19073745762190578 41307163854185214 19773975749394590) (.w4 492600536662142 89580242439832314 21041240338006758 108020306659582466))) (.seq (.seq (.w4 167553080316205338 177545472055120542 124767092762416058 98591053904938614) (.w4 55100412556418942 180645210058850518 96058788315072042 310544756333679594)) (.seq (.w4 109147099989216090 175998218687549302 308007908402729690 313216578436272750) (.seq (.w4 142180759797174338 132369391226915146 16256539390973282 82263228872067686) (.w4 66643485033957670 254953435810564218 77204070896049358 55804976149235590)))))) (.seq (.seq (.seq (.seq (.w4 54818928957785646 283238556970587118 179371619030209550 98591053790776350) (.w4 102251267945602942 55242434307495370 317156399088600606 169668033912965802)) (.seq (.w4 308009364283919934 218321269969719918 245235462174475038 183875128441899046) (.w4 23297403865730290 283238556970585566 179371619030209550 145596262739942206))) (.seq (.seq (.w4 179655654019894002 97325155258534746 146442809146017314 294640045847290678) (.w4 175997527149974230 23335736442298930 183882537276613229 245238631889699614)) (.seq (.w4 23296192777886434 67770518900642446 283238556970584898 179371619030209550) (.w4 139268401326002218 169805769127826418 178667922998233806 200342746284363842)))) (.seq (.seq (.seq (.w4 173603606907003062 278454186911798154 26106806262334103 125608850484829706) (.w4 140389576871579094 227368643109522430 23296506264492194 245381327924826154)) (.seq (.w4 142922250461192062 167975305666301814 101404992014193322 55100412556413962) (.w4 180645210093063002 146442809146279466 96058517863342902 173603606907000382))) (.seq (.seq (.w4 179374995109647242 289716388954480822 66080487888847210 108866685927891558) (.w4 313219778083622786 62420303864334214 54537445438065450 257060026977948650)) (.seq (.w4 97325155258540666 55242558871636790 317156399088600606 200342746144639834) (.seq (.w4 173603606907003062 263148985053156234 125609675136508409 111116505617204562) (.w4 239468047053687590 269023486476489754 178249150906700442 105773781208077262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 257061255262964746 283239677931496058 169805769084175914 101406873044587498) (.w4 146442809146017314 96058436171408182 128287398493361726 166009267214947142)) (.seq (.w4 39766885343856471 167975309961266566 181097886853173870 239468592430124925) (.w4 48211452556019698 127865533646438518 167834572319426390 178390206232335314))) (.seq (.seq (.w4 257061255178292698 55100412556419706 55526452010488818 169805769198994982) (.w4 128287398405540522 166009267214947142 146446915357840362 46621310823637814)) (.seq (.w4 127866710635906442 129695881492631394 124769227463919446 196267904596251634) (.w4 55100412556415706 200349493518996438 166009267209052342 263114105498570302)))) (.seq (.seq (.seq (.w4 239467020556732247 263110751087429114 196267904596251634 55100412556415706) (.w4 200349493518996438 166009267209052342 263149289870659134 71569249840075901)) (.seq (.w4 3555639262645730 181058914349679890 70375187088822 47922581561214310) (.w4 239473742165905278 123780220914173782 269025320481394278 116605272120959590))) (.seq (.seq (.w4 263115552902026078 178530625883406550 278454564748071878 98448993514496710) (.w4 97329450282454886 283239677892167202 178667931588432910 169805769327972418)) (.seq (.w4 128287398405540522 166009267214947142 263147829694501866 230881672978702089) (.seq (.w4 282959538718969266 187817242885823322 70163494192880354 167129678234717942) (.w4 101405129292324586 102248716696618678 257060026978866162 97325155258540666)))))) (.seq (.seq (.seq (.seq (.w4 146442809146017314 169668033912972086 173603606903595570 28082855307088778) (.w4 187818415462092674 278453233366665162 98448993514490814 55526452010487654)) (.seq (.w4 139405956241229350 196267904596250038 55100412556415706 200349493518996438) (.w4 166009267209052342 179656774903860798 139688775737580227 12743960506598174))) (.seq (.seq (.w4 124904750939836266 309837358158781122 123501400298166418 283243672399843174) (.w4 313214400795841550 97323604644136490 146442809146017314 169805769199657782)) (.seq (.w4 169668033912965802 308009364283919934 49892909669782126 139542128134529170) (.w4 286338556994457474 138839381302516374 221316583367579334 167692628044352574)))) (.seq (.seq (.seq (.w4 105769666536084130 55242902392081102 317156399088600606 98448804577875402) (.w4 294640045852527470 175997527149974230 102249846336332338 314907348141907915)) (.seq (.w4 292386360645324390 128287320959681358 178671307667870650 7116234839888710) (.w4 139410161061143238 133067666870968266 85782794633579354 183736177742781370))) (.seq (.seq (.w4 257907733224824954 223424085015336646 167553080327999362 101405236724437666) (.w4 55243151470300170 317156399088600606 102248716763469258 200342917883562734)) (.seq (.w4 173603606907003062 139405548416734090 205095188621631434 55242691948779886) (.seq (.w4 273072903080838686 250590968661478922 231733884577581878 167132027457573726) (.w4 120820666 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1286,156560616569590530357927964),(726,113809990508617),(2034,596755108650633367913253904428),(1276,557135585935784096214167158815),(1627,12706294626616325210633597927044089968575881423964337658183756),(921,32402506567573848905614731797287195053871049404141815970381499501341851045349956467860560111839977498)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 98025672926105189 196263880023803426 98449684977488602 294640045852527470) (.w4 175997527149974230 133067512290419250 317156399213906778 48063426426736327)) (.seq (.w4 33004300421112438 128848926709452670 72135571445719154 179655640994748126) (.w4 167834572583931770 105772720257962954 146442809146017314 102952477177881398))) (.seq (.seq (.w4 169668033912965962 308009364283919934 51580879096353390 44549288602174762) (.w4 494064216670790 134197651446891858 123080544972248130 72135571588845134)) (.seq (.w4 178249150906703086 55242692106720206 98449684983252510 169665156192996206) (.w4 175997527196899038 294637846889177650 146446915085861318 128851442558018358)))) (.seq (.seq (.seq (.w4 60589342238383514 108723075067484426 55242902392081102 317156399088600606) (.w4 98448804577875402 294640045852527470 175997527149974230 144018554687529522)) (.seq (.w4 128851443593448854 144016334200968134 292805944517661770 141802230246610270) (.w4 131950262548893606 105348214230685030 143904706965478038 11612326743842930))) (.seq (.seq (.w4 492583465713938 275361793276973010 127019661318750258 120826361531801322) (.w4 54679583031494178 196263901613721102 102952477156774618 169668033912965962)) (.seq (.w4 308009364283919934 313211359806558830 292284531369250882 134478718400925625) (.seq (.w4 114352707789463534 192747998348904830 203302923557340858 313219778150599602) (.w4 62420763405650878 54537445426137398 179371619030207254 98453975663709038)))))) (.seq (.seq (.seq (.seq (.w4 246368844009638626 196261358944982118 169665156192998106 167130833622732350) (.w4 55241476487973698 146442654642275870 102254776968094518 134475570191436087)) (.seq (.w4 183735323051101566 167834555409440890 146446915201733286 249782776053441334) (.w4 12177514603025513 134479130448692038 313219778082181774 224022829427527746))) (.seq (.seq (.w4 183874428343230545 122515692432854758 167132602963793586 55242434441060074) (.w4 317156399088600606 102248716763469258 169668033912965962 308009364283919934)) (.seq (.w4 9330695237735022 48204051133071706 310118802950131434 166004989419785958) (.w4 128853668348236746 493661425538739 29631480010309978 313216651311388894)))) (.seq (.seq (.seq (.w4 20198950168105026 249888014676755326 9359058018829458 175997329617526878) (.w4 313211360051008438 225496927701766210 182712799871960762 146160200355613718)) (.seq (.w4 275353181853257698 220043417503338166 249745508750005906 127015662940266610) (.w4 54537445624192746 55242455714827574 317156399088600606 102248716763469258))) (.seq (.seq (.w4 200342917883562734 173603606907003062 260615710262760330 31745131977442645) (.w4 121953326650950994 139970740304547406 225539811591915198 140529700087732370)) (.seq (.w4 167975314256761498 98026630775509962 196260109042650242 98449684977488602) (.seq (.w4 169665156192996206 146442654642280158 166009267214951222 306569421849824830) (.w4 139970422359786326 46943084414706174 211121306928518 48063323344928770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196267986220552858 102952477151007450 133213210497977162 146442654642280158) (.w4 166009267214951222 261704480164875838 140640292301511918 178249150906697042)) (.seq (.w4 292104953253565390 140670875674021770 178672527271730790 176001908033524550) (.w4 294637846889177650 273844222375173390 139972346659146037 133216019475012526))) (.seq (.seq (.w4 313219778119408878 178667922998234046 102952593321037890 169668033912965962) (.w4 308009364283919934 47329267347690094 21744086104997910 131241812025868394)) (.seq (.w4 173605127332893650 278733273795828975 21321877782859374 46099711616683518) (.w4 4434663263903878 50174450049941522 178529380214710882 169668600828203974)))) (.seq (.seq (.seq (.w4 55242361289515570 54537445426136606 317156399083885526 268214340620587914) (.w4 52432898657816149 5700200307334382 86344946762056614 9508647555762622)) (.seq (.w4 4151758054162754 132513955279339634 183881480790150886 63692572083948070) (.w4 178532811963698658 313219778093454266 139404169543879086 174728909756763698))) (.seq (.seq (.w4 98030732536516034 100987018540289494 98452158980232030 101404502286734794) (.w4 200342746144639818 166009267170513622 55100412527185374 317156399083885526)) (.seq (.w4 174763896733373322 309692969873900933 134202805147336810 177686527336583226) (.seq (.w4 47330933826851782 21744085875228694 178390201937756266 123074940166512707) (.w4 309696822670984582 290556550038618966 317156399213903922 198936379430768206)))))) (.seq (.seq (.seq (.seq (.w4 49896594736910062 122099222395028870 105205251955034918 87753640079327574) (.w4 174729524078381462 108863765320895938 139406768091631154 55242455722696426)) (.seq (.w4 317156399088600606 102248716763469258 200342917883562734 173603606907003062) (.w4 139440732788822922 47922633102394713 12037060433486434 178390206222766750))) (.seq (.seq (.w4 212577303434975 205973418217901802 178390206222766750 310397524976899807) (.w4 3592871182147358 183875098350917334 48628528110960654 12738205256975702)) (.seq (.w4 167692658132975682 178249464449405602 255934243159610318 139403813148888510) (.seq (.w4 96056305930540490 98449083686129230 55242692106718026 200342956608783902) (.w4 173603508187763414 308013672110820926 205728394734408302 129834239311290997))))) (.seq (.seq (.seq (.w4 255231410306883078 48061854445798838 131100696331752554 12174160083881618) (.w4 128848235240298198 167551796188482478 178390206222766750 55242773550276330)) (.seq (.w4 317156399088600606 101685977196989274 139408292771993150 173605063017303614) (.w4 310367633108574770 270431046101304234 183881317580740026 55100412566770330))) (.seq (.seq (.w4 255940801419350998 176001220821847930 205728089804182342 110979028160289953) (.w4 108441329457762958 178667922998232914 169805769327972418 200342917882907306)) (.seq (.w4 173603606907003062 174765842366010250 130397038954745485 10913080370601994) (.seq (.w4 9781425137452002 774058344382638 27374281176186898 28929342810557890) (.w4 166846287578865514 178249150906700426 65410868068291534 0))))))))
def a15 : List (Nat × Nat) := [(1296,2596462900192240208852126762614798),(66,309519769132176383892470882333),(999,113648177412532413984743470),(2064,326695000944453289770534758778283766169612),(990,8301967172857882026015),(1463,623989789514655004040443994143),(1461,4259869769779754639621199281703108104574705680),(1241,77077322967606020411383881),(464,20593200359569526499833078027573013941267492633182975422072314119795760661034517227791259317058192211280570449931)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101685977196988225 109148010450984042 55242434307495370 200342746155386398) (.w4 173603606907003062 183878594737017738 128848982502609766 317156399213904074)) (.seq (.w4 131098437178918723 130394852886380546 128001753101443702 65378535744933482) (.w4 167834572473306770 108443678814835366 146442809146017314 294637846972932918))) (.seq (.seq (.w4 166009267212718986 124908775243191402 273067907987478238 47366469371370582) (.w4 211129879823590 4011145124052994 7109238176415850 313216715782165146)) (.seq (.w4 199499167405772278 97325155258534942 146442809146017314 294640045847290678) (.w4 175997527149974230 174731203322520114 128851456390270842 123076396128175939)))) (.seq (.seq (.seq (.w4 280282781862268630 47359657553235658 4714712303083686 129126716436447350) (.w4 167129699525398254 178530630178509470 313216724371837894 255934225783917402)) (.seq (.w4 196261758444441022 55100412556415706 96063014647698390 128287398493361726) (.w4 166009267214947142 124908775243191402 91838161543599838 5702133947109070))) (.seq (.seq (.w4 126600597312966346 5427367679951042 4433237326364686 2322282378363014) (.w4 134478610878498258 178530630178378382 94929791976936390 199499167284529178)) (.seq (.w4 97325155258534942 126880178125474474 205973126086729786 63690428791987306) (.w4 55100412564278194 127018587829639830 128288334616529774 173605144398071314))))) (.seq (.seq (.seq (.seq (.w4 294639303023857730 131559433440924374 272123160255209041 774874418316610) (.w4 4151899787952134 167548050757451890 313211497396507602 129522026592014402)) (.seq (.w4 45678912089824278 5700059525489374 10913080514388598 15551851102143946) (.w4 633342333223330 27233539393519630 123923333726798750 228348840712800450))) (.seq (.seq (.w4 178390214812175978 101685977200527506 183881880391844042 199499167283745638) (.w4 97325155258534942 146442809146017314 169665156187759414 176001220821851242)) (.seq (.w4 125754012046267206 91275211542990714 192466897071967858 636000948388174) (.w4 52007847274283022 310403297552172482 2604650745895890 131241644242570746)))) (.seq (.seq (.seq (.w4 65938410321813090 123782458629753570 169805769134249510 174731203257371342) (.w4 124907641479433750 220047317447022302 55242691945498386 98454370920367646)) (.seq (.w4 200342917883563546 178667905817841214 169668033890292550 131519399918510642) (.w4 317156399213905730 44403968218007363 45959996332645574 167553084516533714))) (.seq (.seq (.w4 255934960293319634 196261758444441022 55100412556415706 96063014647698390) (.w4 128287398493361726 166009267214947142 124908775243191402 138417538279966531)) (.seq (.w4 22170017743836462 292804617262140926 39759785833864242 211130139869454) (.seq (.w4 4011145124052994 131237924789354602 167129699513339546 313219778093454290) (.w4 125752049054582930 109148010450984042 55242434307495370 317156399088600606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169668033912965802 308009364283919934 139405814589100654 65378849145032158) (.w4 252976500886507163 138419694228275454 167130163446225970 77204071071945326)) (.seq (.w4 173605144398595618 294639303023857730 309698367656529398 270434731133177694) (.w4 128004591823034526 47364377673532702 775574465741930 3729670147342342))) (.seq (.seq (.w4 178108739835723842 98026970203493326 102952477177875290 199499167405771594) (.w4 169805769162427422 178667922998233806 200342746284363842 173603606907003062)) (.seq (.w4 128146549348307850 206008512287938270 71186983360213 129130650911442306) (.w4 102247780424947422 176001220821851242 174730657993921350 130360094791503738)))) (.seq (.seq (.seq (.w4 167975314221506682 206004887527001755 316027514056933501 205973585677457106) (.w4 256075792219049626 221875732271537314 167127762554001614 101404992046568090)) (.seq (.w4 178667922998232914 102248716900700226 169665156192996206 169805769134247414) (.w4 176001220821851242 183878594737017670 65411559626445670 51158199471769013))) (.seq (.seq (.w4 128004677732474930 221739727727693818 258049832328960266 167132585889172278) (.w4 101404991911301794 98448993489586002 123786431501241198 169805769134249510)) (.seq (.w4 178667922998233806 169668033912965802 308009364283919934 139405814589100654) (.seq (.w4 313211351262629342 301214972042219586 4859787839474210 239467033435774590) (.w4 310402455609085518 51439841937137814 211121275470982 4011145123790850)))))) (.seq (.seq (.seq (.seq (.w4 12034062541979754 174871674484366498 134197483807772214 250589980908265322) (.w4 178530922235630218 65938174286042054 102952477156772578 199499167405771594)) (.seq (.w4 97325155258534942 96058788314809890 128287398493361726 166009267214947142) (.w4 124908775243191402 146446915085600578 26783943312745270 12040844453545402))) (.seq (.seq (.w4 78887457610600418 102249223577344962 199499167284529902 178667922998233806) (.w4 65376375287256170 317156399213903938 280282099053561262 109145025429315434)) (.seq (.w4 96058517863337850 175996144209040958 173608683554939442 26812065913147451) (.w4 133638034190303574 146160277688750074 123782458657018822 55100412556416550)))) (.seq (.seq (.seq (.w4 124909853288502230 146446915085600578 280282549955535670 109145025429315434) (.w4 96058517863337850 175996144209040958 173608683554939442 74301056124335)) (.seq (.w4 12737711215026234 111113808395313202 167548051017502202 313219778084016802) (.w4 101685977196989274 109148010450984042 55242434307495370 317156399088600606))) (.seq (.seq (.w4 169668033912965802 308009364283919934 139405814589100654 305866382734593502) (.w4 131241640203322810 221878725652972314 250587077425171962 110274705044349522)) (.seq (.w4 65381198493060746 109149732780315754 98449015002959350 98028786839261850) (.seq (.w4 178667922998234242 169665156393668674 175996144325432778 166009267209179974) (.w4 107985093295803226 128849532385168882 287321541863346986 238388882))))))))
def a16 : List (Nat × Nat) := [(934,475421568671973575540892835856),(990,1013423723329953823),(1818,499121934126035024645165777627823770353093387696618965111419505941243779921684113081036431371)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167555129098443133 54537445624192746 55242902392081418 317156399088600606) (.w4 139405659985611434 196261792719637238 173605062862381238 255971373147034330)) (.seq (.w4 188808237697271233 183879612388151158 313215173819306778 178667922998233806) (.w4 169665156393668674 175996144325432778 166009267209179974 278452241134587618))) (.seq (.seq (.w4 167690179947436415 278454564748071586 245235359210309443 48626797353569682) (.w4 278454491839135758 173609370731487942 293368817087450535 107457433925519170)) (.seq (.w4 281129229983748146 97323849520189302 95914279845301378 146442809145755162) (.w4 134057635428115254 196261792719637338 173605062862381238 140390710835221210)))) (.seq (.seq (.seq (.w4 139408979944348778 9367231466605991 231306312210515646 225535576931244554) (.w4 112663350963804542 54679428412671522 54818928988456462 179379607754052566)) (.seq (.w4 108722722769276642 128291212332698686 308009175305360266 145600742232363630) (.w4 201296801162927850 9641735670668338 9359414490763314 234543274442694750))) (.seq (.seq (.w4 140392651993585254 145596249668525162 55100412570702478 169665156265350102) (.w4 175996144325432778 134052674712441670 313219778022805370 308007006480568386)) (.seq (.w4 12174064637809262 39906368892246842 275352911132688658 7112343438041182) (.seq (.w4 139404573464002610 118152985056709466 108865625012505430 118997470015198666) (.w4 146442809146017314 128291212358001462 173605062897508914 44966621986062611)))))) (.seq (.seq (.seq (.seq (.w4 108021633820593650 59188882243128874 9644802400390230 223424085031325198) (.w4 167834568142031702 119002044153795238 55100412557069322 196268106356691926)) (.seq (.w4 294640045847286490 175997527149974230 166009267142987642 142889360506166378) (.w4 265508863252438674 143768951538125702 184300193006945746 55243151500185114))) (.seq (.seq (.w4 317156399088600606 294639921361786430 169805077706772030 278452241134587618) (.w4 255936188774943478 775595029663310 247628493402604918 242006192325988318)) (.seq (.w4 43986072324738130 172338305137444346 281129216946802214 167692649589575542) (.w4 97322634048246438 54960916274284066 317156399088600598 294639921361786430)))) (.seq (.seq (.seq (.w4 169805077706772030 139404573326910002 184338736030747482 27521731674178969) (.w4 167689703300989750 80298134144258726 128006357305855990 142921193861881206)) (.seq (.w4 172339954486805398 58058665798865694 125752276854445602 127020709440459418) (.w4 97323282564450450 54960916274284066 317156399088600598 200342746147132874))) (.seq (.seq (.w4 173603606907003062 134057523859231626 255939620262186874 59187287784395894) (.w4 140390006292942334 291543280065774878 70383801533750 143772795476706706)) (.seq (.w4 178107743519311054 55241858915439566 317156399088600606 175996144325432778) (.seq (.w4 166009267209179974 255935033237114594 278457700037891190 125616614899552122) (.w4 229757843228528606 234260940299247590 108447793486828186 178667922998233826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200342746284363842 184298754050691798 196265559406090446 173605062862381238) (.w4 98767598654132954 273525303743812709 306033683461113190 2604131284877586)) (.seq (.w4 233698522958598038 184304320328171570 127020954253335658 102250039580098762) (.w4 317156399213911786 304775335524473963 108020465575595090 128570513974566350))) (.seq (.seq (.w4 108443678814179994 196263880023803426 294640045847286490 212452824257238) (.w4 4714729526329462 4011020850630130 178108739690889322 102249876539769034)) (.seq (.w4 255938610851812282 139408979963355698 146446915247346502 33012412746015542) (.w4 202594911005642294 183881317592534270 55100412566770330 96058517863338966)))) (.seq (.seq (.seq (.w4 128287398493361726 306037501734879994 175992446087921666 268461211059818034) (.w4 3729670143149446 178530926668218710 308011803892187202 146446915245118062)) (.seq (.w4 139404573338182454 107987021879118682 127866190879591666 167556172673000034) (.w4 178667922998234122 200342746147132874 49754617154314422 306037501690839046))) (.seq (.seq (.w4 12033169074749442 314900347256771538 2327591049301730 166009267289398078) (.w4 175997527160332010 268501622255067846 242005737059451181 166988957784542086)) (.seq (.w4 169665156263645838 175996144325432778 11329584824783578 3729665848050822) (.seq (.w4 102249876539769174 245375881980744634 278454186911800426 146446915245117306) (.w4 268460691246228278 108723281120368255 52432503471149022 55100412566770330)))))) (.seq (.seq (.seq (.seq (.w4 96058517863338966 128287398493361726 79708267545338 178525871201910898) (.w4 134062067654398918 245375881979956058 278454186911800426 313216651353067386)) (.seq (.w4 183881721481728066 108863742840379006 167557280774559950 178667922998234122) (.w4 200342746147132874 125612123377836214 3729665848058362 7112678609322326))) (.seq (.seq (.w4 177684199467197174 308011803892187202 173603946310734446 317156399213908874) (.w4 15982009520267735 145597215953061330 183882829390613590 44122648105916030)) (.seq (.w4 70375187358202 3729665851850886 245385420939002198 139404573178928234) (.w4 178108714076148378 317156399213911786 175996144325432778 166009267209179974)))) (.seq (.seq (.seq (.w4 53137310819912538 167975314236182422 26924955802607338 30892684275156362) (.w4 133215087342322458 167975314256239214 102248716770677418 200765830427120746)) (.seq (.w4 278453375104917610 128004110869531730 178667922998233922 169665156393668674) (.w4 128291212332700522 308009175305360266 26959352115335790 295063198820929506))) (.seq (.seq (.w4 292523833893129958 167975314256239722 55242558995108790 317156399088600606) (.w4 101688446806723242 278453375104917610 196261792721865810 294640045877039834)) (.seq (.w4 175997527149974230 143032284167479858 70586905015950102 239468979063426530) (.seq (.w4 123786431526536678 101688962293370326 110979006604845162 110271213165941594) (.w4 97323067980975670 102729250 0 0))))))))
def a17 : List (Nat × Nat) := [(229,316950433232085808093547716637),(990,113807171592223),(783,27470080828598173807379918431717262877979609720248545227382814)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146442809197397533 96058517863342902 128287398493361726 166009267214947142) (.w4 13307137004375930 134197191620764406 317156399213908922 7396162512720710)) (.seq (.w4 223424767946326394 205127202233060350 108447793383544978 178667922998233806) (.w4 200342746284363842 245660651126330070 108728207477116410 175996144325432778))) (.seq (.seq (.w4 308007002048369478 101687286187659886 166009267310365526 60876271795080023) (.w4 231308816139097606 97328470955854578 55100412570700514 95914262664907418)) (.seq (.w4 146442809145755162 169805769199657782 102108413038496426 308009171123115582) (.w4 175997527149974126 130959374921800111 105771281413377810 146442809146017314)))) (.seq (.seq (.seq (.w4 125897180294488886 200342930931912570 166009267209052342 231342617502355006) (.w4 143345502115009197 200348312399712226 166009267209052342 110273193144684094)) (.seq (.w4 135885186932314091 231167700629262098 52850043091619818 278452962788050390) (.w4 178667922998233922 169805769327972418 169668033912965802 308009364283919934))) (.seq (.seq (.w4 128848535826010734 135885186932316591 278455496716652306 308009171123115582) (.w4 175997527149974126 140777048328048506 287886673672082094 54685011920095986)) (.seq (.w4 55100412557067790 179520345242407894 103938000415430090 308009171123115582) (.seq (.w4 175997527149974126 140528205523623927 52851301569728554 98032158397629910) (.w4 146442809146017314 294640045847290678 175997527149974230 128848535850787378)))))) (.seq (.seq (.seq (.seq (.w4 59749198309333422 278454538947858194 178667922998233826 200342746284363842) (.w4 173603606907003062 139405548416734090 190070102399749182 143344449843961246)) (.seq (.w4 98032158447704902 178667922998234242 169665156393668674 175996144325432778) (.w4 166009267209179974 275043296590892922 135182508747069818 55100412557072178))) (.seq (.seq (.w4 96063014647698390 128287398493361726 110272888327181194 278454418683009862) (.w4 185142083766754955 13019452539735730 267332119752412642 27514194006442006)) (.seq (.w4 21749514696327946 143770115456569206 134056909525162814 231168370573121882) (.w4 102108889906219914 53130001771338566 167130863520651694 278454538968699554)))) (.seq (.seq (.seq (.w4 69316204554166982 146442809146017314 96058517863342902 128287398493361726) (.w4 166009267214947142 231340611720776538 68472827560136649 295059960427512722)) (.seq (.w4 26951244052635054 142919583167349510 276340865362104182 134059946067825390) (.w4 230881673073203358 167975314256235402 101403755095987126 55100412530330338))) (.seq (.seq (.w4 196268106356691926 294640045847286490 308009364241715926 128707798303052398) (.w4 139407979198618030 51272064634786630 40471478981035282 40745072735748222)) (.seq (.w4 48624804374446094 167130863445411162 178530922236416674 314904058201969606) (.seq (.w4 135847843270431674 178249150906697042 89164149267731406 302241489449717498) (.w4 4433237326102798 71987339233001590 68472544256789986 134760296259584914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 275359714391036766 257905568619233490 77204070978491346 72974399998855818) (.w4 169805769083389458 123923484028374602 229476419984103770 98027025975151274)) (.seq (.w4 146442809146017314 278455496685855542 308009171123115582 132791191239332462) (.w4 177684199472176814 47078121365410630 136032233613886866 134763135278580330))) (.seq (.seq (.w4 129274351890669342 98449014967835002 276344434388307714 178390201927536186) (.w4 55100412557069322 196268106356691926 294640045847286490 308009364241715926)) (.seq (.w4 231305427314086510 278454418683009862 208931113043795631 276342432911138206) (.w4 112663351132494662 146442809146017314 196263605281170230 173605062862381238)))) (.seq (.seq (.seq (.w4 139405548416733914 30891894007832239 129273720404377726 110272935498683822) (.w4 123927791880572490 123781612549118218 139406858189609106 97325155258539754)) (.seq (.w4 146442809146017314 294640045847290678 175997527149974230 312759843993100850) (.w4 14144669499464278 20199658669018902 266627178146497350 295064882659139638))) (.seq (.seq (.w4 250584062422484670 221313478044359278 102952575947053322 208928853891549934) (.w4 167975314256368270 54686072935093174 112663350963799566 146442809146017314)) (.seq (.w4 96058517863342902 128287398493361726 166009267214947142 128707798337653594) (.seq (.w4 130220680294111662 207662104821702030 211121290018942 167834555412193678) (.w4 102255343999193766 276345117284306810 101689890035534730 123922453178947018)))))) (.seq (.seq (.seq (.seq (.w4 200342746176226978 98027025865839318 173605144398595618 294639303023857730) (.w4 195313515665888182 139858821827858309 26957982880436193 214883810218590)) (.seq (.w4 59747331131643310 167128870723066282 177545472055120546 97323068013354730) (.w4 178667922998233826 169805769327972418 169668033912965802 308009364283919934))) (.seq (.seq (.w4 128707798337655406 123817123500202414 31595701471093133 13303976994865258) (.w4 245383952268075766 230883627195502634 177686527315872650 55242455883518918)) (.seq (.w4 317156399088600606 294639921361786430 169805077706772030 139403602664301106) (.w4 276345117284305982 302234699121462291 231724289768234782 22308715366914206)))) (.seq (.seq (.seq (.w4 134059946064675194 139403602599157482 108728637059436106 103939757156274854) (.w4 98030706691348030 146442809146017314 128291212332704566 308009175305360266)) (.seq (.w4 195241253730718318 139826708452025078 101688970912794274 177686497364872074) (.w4 55100412557069122 196268106356691926 294640045847286490 175997527149974230))) (.seq (.seq (.w4 110270942574748210 167973510486756886 280246696750948014 30898091489955378) (.w4 492605113042242 22315157817852038 101689838401290618 208928853986839406)) (.seq (.w4 276341376520358794 167975314220456366 55242455915896554 317156399088600606) (.seq (.w4 200342746147132874 173603606907003062 102250851490927498 135713183101816698) (.w4 288449413168046190 174729704320994366 246368844126686978 268667562))))))))
def a18 : List (Nat × Nat) := [(783,131405531996233),(228,282127913170526907554779506549851063638158634496696334),(486,113648177340474819946815518),(1643,113807977242697),(2049,14081160092969802655452737629977377618711771994891120407100518663010721822)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169665156193001477 102247797576766094 231307669451118386 169803694746177050) (.w4 55243151563498034 146442654642275870 139409473893901110 209069471058141191)) (.seq (.w4 108017871376030358 48069984913004070 15983044334780926 135187160322481106) (.w4 134759927052042290 174733694365015202 132788824687582042 278454234025236274))) (.seq (.seq (.w4 65938822661219014 55243151500184270 317156399088600606 110272076386732714) (.w4 103799079722880242 200343691097216102 166009267209052342 208965356853857854)) (.seq (.w4 133212106519945729 313215375711342166 245664340623035226 278453374967814034) (.w4 99856935384586646 55805680507094570 242001832983332398 167128870765266838)))) (.seq (.seq (.seq (.w4 98026592141904706 146442809146017314 196264803555812150 200342982314889946) (.w4 166009267209052342 183738089053949502 140638969440049582 306035161178374606)) (.seq (.w4 4011162299596822 177686450198487090 173609370731487942 27515267793198499) (.w4 130256546482816338 128852203846831722 68335547687311158 212309555783208406))) (.seq (.seq (.w4 98448976405666650 167975314256761486 278454564748071862 96057023126381254) (.w4 183735958694858618 169665156216592814 55242455818770850 317156399088600606)) (.seq (.w4 175996144325432778 166009267209179974 42292449639894078 139268659102293290) (.seq (.w4 266774809201283114 27943836895090578 108447793383145682 231307669300382378) (.w4 314905307964706330 230887337934787514 55100412557072178 196268106356691926)))))) (.seq (.seq (.seq (.seq (.w4 169805150676787382 173603057147781682 278452241096445666 4715794679631767) (.w4 145739705888474450 92819841886132958 142927348514102790 167834572473307030)) (.seq (.w4 120826443191489482 183735958753448938 169665156216592814 98453361475260130) (.w4 98030036733468394 146442809146017314 128291212332704566 166009267209180042))) (.seq (.seq (.w4 276868816647162942 139264196581196630 226103199907778602 98031157638797590) (.w4 103800273632693986 110274881076268274 196261358921912186 278452997038478910)) (.seq (.w4 166009267209179862 55100412578302986 317156399083885526 260825060914959242) (.w4 147854341628300038 493717229346306 16259425504527110 91692301305061010)))) (.seq (.seq (.seq (.w4 2607455324671506 122094051311952206 168116056090812162 313216702849289790) (.w4 61718454844592854 99854929519249078 173605144398857770 294639303023857730)) (.seq (.w4 177544724833701914 99298257942973450 105063638355713271 169668033985714154) (.w4 220045642389687211 169665242092344378 171068914883663503 65238618573572506))) (.seq (.seq (.w4 91274461143570754 71991260675248070 169804957403253674 54537445487092274) (.w4 55241476470147502 55663379677251102 145031671871507222 54960916433805034)) (.seq (.w4 175997527196894742 7111050768752822 317156399213903946 177544698886426378) (.seq (.w4 279157246009641994 145178533973000790 142780864235901678 10910988620991950) (.w4 774402215839042 315885415024492546 260860922837008726 140252309524644778))))))) (.seq (.seq (.seq (.seq (.seq (.w4 166009267216518718 55241308978743002 175997527196894750 143631104594485430) (.w4 135460049697969258 146446915184432054 245098773760942902 26819831168699890)) (.seq (.w4 315886286902198274 314900201073221202 177684109307088514 55241820123636274) (.w4 175997527196894750 183882026264109238 146446915090063106 139121414685664054))) (.seq (.seq (.w4 245132829780545522 197950406462739445 306041225540603942 32580850960892666) (.w4 314900201316360978 105064351202872962 16259021826759478 308009415780142654)) (.seq (.w4 60449978989613678 54960916274284066 175997527196894742 143631104594485430) (.w4 135460049697969258 139128686084432582 52108552307020726 255228992083657718)))) (.seq (.seq (.seq (.w4 183878654736008094 71788451366315 33010902035664514 142785378284804846) (.w4 145175158136047018 101688103322590374 16259073488264074 127019498259419794)) (.seq (.w4 61718454844592854 60449940372654510 55523986486789666 146442654642275878) (.w4 145038973428114230 279299157149687530 108443653008592650 128002517569798607))) (.seq (.seq (.w4 51301222075664438 126735115444227986 308007908284764834 178667922998235758) (.w4 176001908033524550 177544475637522614 58061967446739978 78886152045398070)) (.seq (.w4 310400436881919890 51447341050036542 267050850885632762 122656477185773606) (.seq (.w4 139119503427964334 55244530380246590 146442654642275870 145038973428114230) (.w4 279299157149687530 16293673714781962 48348723876791693 145460343955981142)))))) (.seq (.seq (.seq (.seq (.w4 123219414233714718 278454538913255450 99292499303236959 4437124543876738) (.w4 50172916746625818 167553084741191042 313216715782164030 55242692001997362)) (.seq (.w4 146442654642275870 145038973428114230 176880336248704010 51448449292640885) (.w4 50172916746618114 313216651347428738 201439428602433602 247490775369324726))) (.seq (.seq (.w4 145173745314505314 167692640855987106 166009267169333926 55242691898443290) (.w4 146442654642275870 145038973428114230 135468356075855594 177544724589512030)) (.seq (.w4 15979272444414986 12041921143078986 140252769205420098 237921154442526794) (.w4 145455323322981534 127019498148402082 118996443514479154 173605144398595618)))) (.seq (.seq (.seq (.w4 278453546949219210 135468356075851762 16255233693127606 176881517335749318) (.w4 153901105846489341 154743653876697370 155730787686093126 156715967303323990)) (.seq (.w4 154604930728792430 153760531567546750 152916119521530262 152212449258836386) (.w4 151649512189792686 151086583710683582 150523650936607186 150101464240820710))) (.seq (.seq (.w4 149679277545296382 149116349066187282 148553416292110886 147990492107969078) (.w4 161922988074406198 147428083210195482 203022505082032530 171212186269979142)) (.seq (.w4 304492846923453170 257767970647117038 44970066513562466 166988940550145498) (.seq (.w4 128287351130755738 158688929252840390 169804695446164182 147286886287090226) (.w4 177685560983883862 136679498 0 0))))))))
def a19 : List (Nat × Nat) := [(770,13892477001),(1984,1148481131797544989),(746,79758872643184476484625560215752015945),(362,628912230195404831847887396893),(115,5829689081385835659293),(343,77680604929976355483131933),(18,2596462900192240208852126762524683),(1256,463037331985491437627936063517),(1042,3702136286686266777887812481810312934901674922300926391339819924226641076097268851360235353543260710507880460)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119003066336088953 107032541425372262 145031680461703454 226381264540868330) (.w4 178667914408037030 127024574918628166 108443653012787874 313211334281991274)) (.seq (.w4 164350134364868674 4011505896989177 79587120535244690 248479975060082174) (.w4 112669918044034002 173605144398595618 294639303023857730 177543650967620354))) (.seq (.seq (.w4 248512286264205034 127441783585051957 247212190903371778 145453111422161910) (.w4 164315448137681666 127019498268069454 166009267216913362 95914279845301182)) (.seq (.w4 173605144398333466 278453546949219210 135460049571614170 16255233693127606) (.w4 176881517335749318 248474464680219465 169803694698597122 55242902455394866)))) (.seq (.seq (.seq (.w4 55663379698746910 317156399083885526 108442661015982986 234370686581543862) (.w4 94513970198549770 88174615804973834 145456628864457886 128852753402889690)) (.seq (.w4 166009267209178686 55100412576598666 62981724750547282 95919507028381722) (.w4 173605144398333466 146441233116107658 177544475600036662 12041921189743626))) (.seq (.seq (.w4 257623874533916738 166009267186506346 55100412576598666 294639302890165206) (.w4 248475946518384666 32866539349542238 176837661418917394 16255233852249194)) (.seq (.w4 317156399213904074 108443653012786954 84515063015840363 46099677258518014) (.seq (.w4 4434663299686534 50174432870072326 178526420994564618 55242361301046214) (.w4 175997527196894750 128149980875399350 142076103004986262 33007221072266150)))))) (.seq (.seq (.seq (.seq (.w4 1767742138291106 146446915090055630 177544724700537654 102535125657160714) (.w4 48350910150285930 32866483598198234 128287617380320170 166009267325440906)) (.seq (.w4 143631104594481990 135460049697969258 16255233693127606 176881517335749318) (.w4 257484524412671133 72130387467244286 315607805644573446 142786585155403842))) (.seq (.seq (.w4 135460328727843746 166009267342741054 55241772797462234 146442654642275870) (.w4 145038973428114230 108443653012791018 16118224344089039 313215156660543122)) (.seq (.w4 55241772788943030 54818928988456478 176001908033524694 91976374669877430) (.w4 16258991850199874 108443653012791018 238767115986898422 70725765689576926)))) (.seq (.seq (.seq (.w4 88179327451961987 145456096288509342 775501653811330 238764930716860550) (.w4 178526167759917018 99855260291109830 183877336076322346 145037964082093826)) (.seq (.w4 314904045212344882 124912013739757186 55241579584626410 317156399088600606) (.w4 108438731120907146 224164932585591734 138143197124171829 85078403840544430))) (.seq (.seq (.w4 94232379323649550 123082477900204666 52428496161021350 207097621579503830) (.w4 145180329436581746 91980270382943874 124911335109625818 143631130400457166)) (.seq (.w4 178108714028174910 166009267209052870 69315057776528010 55523986486789666) (.seq (.w4 146442654642275878 145038973428114230 279337227771382794 267053101723227241) (.w4 26951252642563438 128846104992613134 231022741159219090 167975314256235270))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55242691904873158 223283837319317022 178667931588430614 176001908033524550) (.w4 166009267209052342 278454538913255450 230321329093709374 126735051181200486)) (.seq (.w4 26811704884534322 140248796239036422 243974266485801078 130684367939641394) (.w4 167134170655037862 177686527371186854 55100412578304966 54818928988461346))) (.seq (.seq (.w4 99860062069919258 173605144398857770 308009171123114890 177543650967622254) (.w4 7392577286250218 27946070283723462 128854504883461890 139126757731801306)) (.seq (.w4 270855333035053086 127020954252940762 317156399213912246 145035279746933298) (.w4 279302043399293962 267052448895243739 105066503034309450 196825365434533846)))) (.seq (.seq (.seq (.w4 70504072938862 26810506564665366 26248372679934734 27944794657460838) (.w4 168116056001675474 69315225305686726 279297353180972578 55523986643422686)) (.seq (.w4 146442654642275878 169668033890296630 108442660896186930 65974612788581302) (.w4 126735064118005701 40745072727102710 267054995573768194 100421753542220222))) (.seq (.seq (.w4 233138145762809346 120825249180095114 226377914370296618 127017256181631654) (.w4 99293504347770334 55381896125421770 108442660807316182 55242692106720182)) (.seq (.w4 317156399088600606 308009291382199178 183844841495401070 122797176019427450) (.seq (.w4 108442660898017954 48169388850090934 247495023019623818 58902918872105806) (.w4 101689799909642278 105064467298061862 167975309898090454 55242692005531162)))))) (.seq (.seq (.seq (.seq (.w4 54537445421418014 223283837319319002 178667931588430614 176001908033524550) (.w4 166009267209052342 142782097058500634 95528879658829650 126034700843293705)) (.seq (.w4 207667065590844866 313216715782163994 178667922998233010 294639303023857730) (.w4 314902142520200670 130675163974013882 279298963843386010 132224788268353459))) (.seq (.seq (.w4 81843159722558154 34133176813297594 29766659657499514 145456624645251470) (.w4 122374993597369126 494073743351206 69313356900532246 54537445391927022)) (.seq (.w4 226377948731083090 127017256181631654 223283837177368026 178667931588430614) (.w4 176001908033524550 166009267209052342 142782097058500634 95494373738612562)))) (.seq (.seq (.seq (.w4 128853694117252106 204149276847802291 22310794011681502 145174999461863534) (.w4 122795440848965670 15418904944643478 49751133823369410 774071218667934)) (.seq (.w4 4433361879760902 167266627320742022 178390189052859030 178667922998233234) (.w4 176001908033524550 13301704974737590 128853694040837762 145032097087033006))) (.seq (.seq (.w4 70336869243231978 140252245200541089 123923788885200382 270855333188016174) (.w4 69316406388659982 313216715782164030 55241858778341938 317156399088600606)) (.seq (.w4 278453546949219210 177690689099337690 95494373738615622 69356920915037194) (.seq (.w4 140247933135428273 217795693618204158 128290486484672610 308013551881229266) (.w4 184259182 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1984,63226818068509),(1398,1277659307124365646625440505873),(468,716135567569936413),(461,9482747913420742860847),(678,716152063063040029),(492,1157512523126743069),(1405,3040760765706733425709907717836703065956780556051500212241)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55100412570703349 317156399083885526 278453546949219210 108441149034791290) (.w4 197843839787013046 139122033228585649 20759434650128274 308007908245701242)) (.seq (.w4 55100412570702446 317156399083885526 108442661015982986 294183874319422390) (.w4 29767583005218290 240599865431889002 167975314256629790 226377931550690666))) (.seq (.seq (.w4 127017256181631654 130676770263080706 35397048173922970 40744737686093838) (.w4 124910557495623682 99860062109241998 173605144398857770 294639303023857730)) (.seq (.w4 145035047950947030 128290718394027018 115196694506152247 81843159673406154) (.w4 29767020434366394 115337831461490246 55804976131671570 54960916433798702)))) (.seq (.seq (.seq (.w4 65939870656955926 130682095922512250 48914427023526554 31318426932936726) (.w4 501710211719566 183877340503933054 223282140665422158 178667931588430614)) (.seq (.w4 176001908033524550 166009267209052342 279297460763168794 141198805524878262) (.w4 165861627819917950 126317988218347450 29487632725908530 142078413904744486))) (.seq (.seq (.w4 292813568084607866 167134922315990502 55804976372585114 54960916433798702) (.w4 126878653359130134 55523986643422686 317156399088600614 308009171123114890)) (.seq (.w4 128290718363751022 177690689099337690 18085057176343366 47358291533300842) (.seq (.w4 493661397909526 69320551150846078 177543650921483906 95534699293515522) (.w4 92825597062091881 501710251167250 65939870723014782 169662957191370954)))))) (.seq (.seq (.seq (.seq (.w4 55523986590081586 146442654642275878 145038973428114230 279302043399293962) (.w4 262687812671407955 139122870836461618 309556385851969078 145455022546690374)) (.seq (.w4 128143104547820646 166009267170513550 55243151512898870 55381896125416990) (.w4 95919507028381722 173605144398333466 124767659909387146 317156399213904074))) (.seq (.seq (.w4 177542353878581594 173714693116988426 266349366931557434 145453798556637354) (.w4 169804957403257526 55243151563498034 55663379698746910 145031671871507222)) (.seq (.w4 108445143492006838 178667914408037030 127024574918628166 294391573605191746) (.w4 309557712924254541 128854153648604646 308009170967006782 55381896125420142)))) (.seq (.seq (.seq (.w4 317156399083885526 108442661015982986 309595813631562678 20899519211574173) (.w4 284223264136962210 313216380763966810 226377931550690666 279295218582096550)) (.seq (.w4 183739570715168522 108442660861054490 55523986694804406 146442654642275878) (.w4 169668033890296630 236342102235488818 292386412079421738 284223066573308750))) (.seq (.seq (.w4 167131374708661650 169804957575482942 55243151563498034 55663379698746910) (.w4 145031671871507222 54960916433805034 175997527196894742 317156399040503990)) (.seq (.w4 177542353878589186 132196360986233866 282539327720194762 126034636425070194) (.seq (.w4 279724852818546306 34982717115143070 49751915465999670 51439558436782082) (.w4 167838480785671618 61715744720229030 173605144398595618 126879271990530954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 306178651521745242 146446915144847114 177545407733506870 279294454146468874) (.w4 109713142254182615 308009106559669874 178667922998233234 12182784420680518)) (.seq (.w4 167979119572230750 284228701564506786 313213292653125378 166008365403279426) (.w4 289116156349191094 132227180310102214 58063033941165462 130678973736749830))) (.seq (.seq (.w4 126031101595026706 55241347594527282 175997527196894750 128564067262341302) (.w4 139121264432849110 313213292653126142 166008365403279426 279298671957053330)) (.seq (.w4 284222667171238562 289149204149543518 177542353878581594 289013257681832970) (.w4 308856099876313650 130677788091418822 6975957001375282 492600582930558)))) (.seq (.seq (.seq (.w4 35115083562024966 128564604273631182 140249152790140530 284228284852675070) (.w4 169809338306859682 61715744587981362 54678741217904162 146442654642275854)) (.seq (.w4 145038973428114230 65939647211839210 309560629101138870 58063158435684239) (.w4 99154742493255142 127869008403404263 259595676926154946 139119061113835046))) (.seq (.seq (.w4 77199694315197926 55242902399289050 54537445400446494 7111115191161814) (.w4 65939647211840198 145453102693163614 308012667087297206 146446348266050158)) (.seq (.w4 279298843647222582 108442660808495022 139083877887316918 140252309530943646) (.seq (.w4 55100412522071770 65939647460611030 308011335647693570 146446348266050158) (.w4 145035279756239670 124065514187464426 122801634188894367 309700993039535666)))))) (.seq (.seq (.seq (.seq (.w4 212646023857126 139119310043283478 71855453733322802 55242902358263954) (.w4 54537445400446494 135460204174840790 29769004879906642 284223788216422438)) (.seq (.w4 294637808234471986 173605063038275650 141238593186500634 23399835554354102) (.w4 4855647380504582 72976423103300298 29771109281763246 284223788216422438))) (.seq (.seq (.w4 294637808234471986 173605063038275650 177543651091877914 71834469768962) (.w4 31740051252518310 173746040934304834 140247340453271666 309696745376907530)) (.seq (.w4 167975314256627078 55242902458928702 55663379698746910 309554117955883990) (.w4 240595175219858178 166009267315740702 317156399196605978 278453546836497290)))) (.seq (.seq (.seq (.w4 293411002376719370 310400746197293205 285771337809601166 55242902379235606) (.w4 55663379677251102 54818928988461346 65939647211836374 240595175219858178)) (.seq (.w4 294637808234471986 173605063038275650 51722098632892162 212577507544482) (.w4 278453546963116178 177543651097251870 260162754302347291 34554899663097350))) (.seq (.seq (.w4 142075446095585558 48210739576506394 128291173495407590 95914279845301378) (.w4 126880298264364570 309554117955879258 145178061620577102 127020649441468302)) (.seq (.w4 176001908033527990 108446732505649990 201439484401750966 267053286246389942) (.seq (.w4 775574502449762 4151899906572294 130674829099078966 99153999422759058) (.w4 847 0 0 0))))))))
def a21 : List (Nat × Nat) := [(468,87418892525597),(2091,8892172887584540270657),(2199,842244056536391709),(2054,10330861291647527198749),(2019,842236359820779549),(211,4539461371301276193738442901729398610183758649528564068161447416346583613965444292085300567564296)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 284223788216419149 178108739797983838 54818929053737522 178667922998234046) (.w4 145038973428110150 313211497346834154 135460204352049218 279296855078799186)) (.seq (.w4 138137747048014431 267058479035911586 178667922998234242 48907816977891674) (.w4 99291365359681558 634540799102594 4434049074529034 7116462334607374))) (.seq (.seq (.w4 27938403756876486 145460717866127322 127020649441467062 176001908033527990) (.w4 108446732505649990 198518990420677558 249888024262412506 309696775217419366)) (.seq (.w4 166988940725391398 112664235755901582 173605144398595618 41306811736462218) (.w4 40045822070557446 26810493704667154 302093849831342206 317156399213904074)))) (.seq (.seq (.seq (.w4 142779034548899594 108442661001699934 166009267310367670 102532300655600227) (.w4 53839715145816062 308009093694817766 124772281154867822 41306811490697562)) (.seq (.w4 27945610611326994 146446915090063106 135469279455552310 108447685988517714) (.w4 74245103761200054 72699500684446750 58063158485258158 21607420103561074))) (.seq (.seq (.w4 285354352505982462 145179255603664894 196825365434540642 4433443521364962) (.w4 26810506564665346 27945610611196682 12183239656276842 126876858070663370)) (.seq (.w4 313215195353128706 77199578563678938 73537019196802778 55805680506308114) (.seq (.w4 146442654642275886 145038973428114230 73579019795893258 242705395864901453) (.w4 210195366665330790 127586159006387118 97322041380115082 286191346921311018)))))) (.seq (.seq (.seq (.seq (.w4 102670177692882434 99291979565829054 308009171108040730 55381896151896686) (.w4 317156399083885526 73539424601445258 286228743251628982 145460412886093741)) (.seq (.w4 126032832649695090 61156230584405846 10629462383466042 71426042985783238) (.w4 41315315619007238 178529380197662850 67766984277955526 55944833152386742))) (.seq (.seq (.w4 173605144398071314 294639303023857730 308006237510765414 177543650967622254) (.w4 128145295049170666 88741981051846787 140249152813729390 22307529727086210)) (.seq (.w4 302099459191148030 4573987724395506 77199578563677758 173605144398595618) (.w4 294639303023857730 73539424586371098 256459028916671414 21607192469244378)))) (.seq (.seq (.seq (.w4 67770166843867770 173605144398595618 294639303023857730 73539424586371098) (.w4 130640212543214518 500408791269474 34414754784545250 165300537337124926)) (.seq (.w4 4577771719295190 166009267342742470 178667922998232966 176001908033524550) (.w4 133920217897967798 126878155189979178 266352613977391235 142782462042511530))) (.seq (.seq (.w4 126735046743622534 308009175301688894 55100412578304622 99854946699643874) (.w4 177544767575623210 95915907797294826 173605144398333466 146441233116107658)) (.seq (.w4 92679292393071414 183739570901817642 308009175301688894 55100412578304622) (.seq (.w4 99854946699643874 177544767575623210 95915907797294826 173605144398333466) (.w4 146441233116107658 113226909724549942 145456504333999526 292101544262829422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73957694141693974 256496703316754530 124628099121611346 87188942354584518) (.w4 178667922998234422 176001908033524550 73539424422666422 108442660896186930)) (.seq (.w4 126597281602671542 16967699027561994 141234285265096562 34273480413879050) (.w4 35403726816216350 36943936443712834 4433233031397390 22315754573070470))) (.seq (.seq (.w4 178530922235494466 77204070978753478 173605144398595618 294639303023857730) (.w4 128145295049165834 247311135242387586 99292478020195134 73958093573628551)) (.seq (.w4 173743983633174566 169805197921424538 55241858778341938 55663379698746910) (.w4 317156399083885526 125892992880546698 81839581902836891 74807629465849322)))) (.seq (.seq (.seq (.w4 168116051743151258 55242124984783798 146442654642275870 108447226455728950) (.w4 124626887904661006 215830514044801635 10349258509062086 125892511575384858)) (.seq (.w4 167834568178209426 124912245579518634 71109639603894 775501485375602) (.w4 141235513554960518 493661425435282 178535062698918014 310963468419011526))) (.seq (.seq (.w4 145032225995296270 55100412523257578 173609370731484118 176001220856980018) (.w4 236368751397375550 120225741484135350 64955958162693522 169659783224826442)) (.seq (.w4 55381896125418858 54818928988461346 128002238409018906 4714729526334366) (.seq (.w4 178108739971391550 126602860627559034 73539424547176578 55241347781955610) (.w4 317156399088600606 294638998072660806 177543650952024970 27796511077077919)))))) (.seq (.seq (.seq (.seq (.w4 47359571597922266 4714712303076582 130675438960705654 167266644614652550) (.w4 178108739799159450 166009267342742478 178667922998232794 176001908033524550)) (.seq (.w4 133920217897967798 236371921130424362 283379370744581690 48914822289628026) (.w4 633342357210522 167693817674531598 55242692001993382 146442654642275870))) (.seq (.seq (.w4 145038973428114230 177542585805381354 7538673726098442 145461108549387023) (.w4 27518536451819994 233135512968299274 132225900463202950 125045647109983874)) (.seq (.w4 169668600781542350 55242691910502106 146442654642275870 102676989433160502) (.w4 166009267119525598 278454538913255450 242564121521329103 130677191103420770)))) (.seq (.seq (.seq (.w4 201474916790375170 223849767849497490 35115474619665826 54963437657587718) (.w4 60449978974012950 55944833152388226 102673450266986002 236372423544737502)) (.seq (.w4 145178061620579074 127020649441465294 176001908033527990 108446732505649990) (.w4 43704514756187062 267050855180731622 139122351079755170 240595175412269898))) (.seq (.seq (.w4 167553084621787166 127020954392662082 133914853510422710 145035047950944298) (.w4 178428448620612618 139123364537768529 55241532233810718 146442654642275870)) (.seq (.w4 102676989433160502 133913861365899826 177543650967619626 316172378111450858) (.seq (.w4 215399746020248958 75606709175430 139127264553012270 167553084611302026) (.w4 70160865676174022 252025034 0 0))))))))
def a22 : List (Nat × Nat) := [(522,7718117405),(2209,544492000784426289328751094806713688268938),(194,779965094796056758610039480380),(195,94904919883652308498898955),(1267,576523979121500191),(1679,5866627628619876802621),(1922,37460557083525546691549814727493583861864419070315392579658501639396092956683362901311638299360870417)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55381896125423113 240595166622978774 178388900616540198 126602860627562010) (.w4 278453546743303902 178667922998232794 308009291403169858 128287591766889070)) (.seq (.w4 210164512800312330 141237901687722742 270568669646229466 67768977071214630) (.w4 100558616961027006 70160771174565394 135466646576107230 55381896125420494))) (.seq (.seq (.w4 317156399083885526 308009171123114890 177543650967622254 203830282101399274) (.w4 242142402933752266 285914257080783978 170790141418870614 101404588319641114)) (.seq (.w4 54679583031494178 133913861306910222 178388900604348458 178667931588430614) (.w4 176001908033524550 166009267209052342 278454538913255450 183841439981964862)))) (.seq (.seq (.seq (.w4 210200164110243490 54679583078682138 55523986643420686 236372526713472550) (.w4 101409192365851082 178667922998232966 70166629623075654 133914853514874634)) (.seq (.w4 145035047950944298 313214589772439274 22841073388425282 211821349641698) (.w4 145315766771450574 124489414724623782 105766290682352286 70160771175089698))) (.seq (.seq (.w4 135466646576107230 55381896125420494 317156399083885526 308009171123114890) (.w4 177543650967622254 124524706339430122 26247664032875257 207377099377022246)) (.seq (.w4 99294286027755182 256639167275276118 168116055904029506 169668600827941842) (.seq (.w4 62418757616732038 102673450266986002 133917164167301066 240595166822336554) (.w4 294637808234471986 173605063038275650 177543651091877914 130675168359650247)))))) (.seq (.seq (.seq (.seq (.w4 109708671361158830 178107537143040518 167552418959790110 308013551833648702) (.w4 55100412523254382 317156399083885526 278453546949219210 108443652947513054)) (.seq (.w4 215407039021618119 295202489018555370 167127543611723738 105766290644079266) (.w4 54678419095356962 133913861306910222 99858691985316042 173605144398857770))) (.seq (.seq (.w4 294639303023857730 177544767810900694 212577507544638 166008365273784942) (.w4 237110792847432254 292105087454615781 48210739682938738 236374047262703622)) (.seq (.w4 178388900461746378 308009170967006782 105765895439979118 55523986486789666) (.w4 146442654642275878 145038973428114230 177542585805381354 1625697901054986)))) (.seq (.seq (.seq (.w4 125047438106627714 139124738970947338 294359288247554010 52569882330598146) (.w4 127019498131621370 55242692005405382 55381896125416990 317156399083885526)) (.seq (.w4 133914853623141258 145035047950944298 128853668347448330 1620917710459854) (.w4 130678891976920946 70161501351119366 226665269385824238 53134009213064246))) (.seq (.seq (.w4 294356895967940638 313215195363610190 118998612605211354 55100412578303078) (.w4 99854946699643874 278453546726393386 54818928988461346 294639302890165206)) (.seq (.w4 133921399015280154 120861627562788906 294637138260335933 71568756093293270) (.seq (.w4 173040346729520874 263395421558742386 89864629579486722 67770278345642022) (.w4 55100412564278582 54679973915854574 55381896125416974 317156399083885526))))))) (.seq (.seq (.seq (.seq (.seq (.w4 308007126718681994 120827516833829486 108442660810067678 79836801198789558) (.w4 146446915084944178 177544698910155574 258894586684476426 55100412554184898)) (.seq (.w4 82411096068229771 283804925831743786 169661071672808790 75648468089639642) (.w4 115337440512640546 71568146058118674 135460710992382450 99859649696700374))) (.seq (.seq (.w4 95919506820630058 102671874014250522 251153592249553726 169662270080882178) (.w4 55100412528889406 317156399083885526 143624791131886474 170646448875965802)) (.seq (.w4 278453546767289986 177543650987156018 16123816198968051 139120327943193194) (.w4 170646242806402574 99152590780960386 113367970418467526 215404775623167962)))) (.seq (.seq (.seq (.w4 166009267209046974 55100412528889406 317156399083885526 143624791131886474) (.w4 145032225995296106 313249774144528106 127864442773249125 229334694567808882)) (.seq (.w4 172479403480389382 127581679465600842 251150405506108330 54678419134678918) (.w4 55381896125416974 215404775494847334 133915407533279218 177543650967619626))) (.seq (.seq (.w4 55100412564283114 176001908033524694 173604758087078614 183841478690934334) (.w4 103094640664315346 105067864540647282 170790167000843894 215406270222502758)) (.seq (.w4 166009267209047614 55100412570700734 317156399083885526 143624791131886474) (.seq (.w4 145032225995296106 113372544628362250 125609202666345175 272262712227860234) (.w4 259451967353197386 58202177833471890 310963726217976182 181060211258623182)))))) (.seq (.seq (.seq (.seq (.w4 211121289896102 48063323344928770 123083083402384490 169662974369664398) (.w4 120827516833827990 108442660810067678 67767495143656418 55241167205893850)) (.seq (.w4 173605144398595630 278458112511906522 167131138443907694 128287351130755742) (.w4 142748369790111810 67774096706576706 55102860648579434 241862826421717842))) (.seq (.seq (.w4 317156399041680010 38354773193203922 22311292255937094 177579423779069274) (.w4 132227004271107977 186551821026001258 494151023927894 237777500599025666)) (.seq (.w4 127440907455633990 167696295927816738 137298441588904614 128145269280936658) (.w4 144190721805714634 127724641785283194 177544814933646030 309280089483879222)))) (.seq (.seq (.seq (.w4 28078642902926774 295940879838814426 70757442459837 223283893188235018) (.w4 117028811748085290 228494534422498130 106892791820651322 67485320082949650)) (.seq (.w4 74387341128828814 177544114964598746 167271605219689082 137298441588904602) (.w4 144190721805718222 127724641785286106 138107691806690806 140254233686906666))) (.seq (.seq (.w4 95352910673156446 167268577295533610 137294790881513022 146583508153208862) (.w4 112521870423696182 132223280708093999 243696545375394286 49619046380933038)) (.seq (.w4 5277855542346830 308712785431564934 127727338894725834 146583503858241014) (.seq (.w4 88743698800386870 179092643948077602 5316755212013570 166985994173093661) (.w4 101972647924831114 14041474525235090 0 0))))))))
def a23 : List (Nat × Nat) := [(1250,942153),(1261,20554663987223256595312983870143986466585179701265),(2102,20554663987223256595312980847792543941864823832593),(37,3163239180154734059481228667557230914994207036582585286673),(46,1272640748023246140534010757137),(99,51246599867625489827524050030367367469199111847964)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140254238172840333 70873693880506 285487672418304150 167552337213989410) (.w4 179092643948072510 176000297400602626 295904999642959406 12737792017534394)) (.seq (.w4 279865753429287626 49750704281289174 28078071949362562 167553080275837146) (.w4 169246250914615974 264379243904700418 49583811634598794 28086777848070146))) (.seq (.seq (.w4 273245044262899242 55240432757705662 238482785773227786 167553084680901590) (.w4 295628773135552062 308713176285646654 264379179498279626 46205420424336266)) (.seq (.w4 43137399584133750 193588261451012726 305190920813872854 49619046471507890) (.w4 179093580131796266 303785792225223238 144193895774621314 46552839411536778)))) (.seq (.seq (.seq (.w4 31601452505830781 305190920813872854 167551843502464946 123641781449200610) (.w4 130684028920205382 128291242378596354 203858752534119667 88737265170452442)) (.seq (.w4 99580485565356614 302939322784222166 124769248900748694 123641721192389978) (.w4 295624465281262010 303114935380807230 79031373526667153 51440911633287410))) (.seq (.seq (.w4 46513742064321062 169245168701869698 127724641785286658 54961028112490071) (.w4 194438085137340906 96764549175281890 99578746111200498 317156399041678294)) (.seq (.w4 230599132864222615 288304878846288310 206963523986984622 211241560376666) (.seq (.w4 50315170358427666 206536153300403602 194430517412039610 130675928337290166) (.w4 166845072110455010 167975314256761482 264379561891401278 273247445136379438)))))) (.seq (.seq (.seq (.seq (.w4 308712111006355490 177580896923226826 233414806024555453 177544814993937366) (.w4 183877245927624074 317156399041683030 137294790881517778 253259147349036622)) (.seq (.w4 55100412528888766 146441271721661398 316837339876631350 204851486956652706) (.w4 56935287020652618 54679918059654110 67907897619449386 172479060037017522))) (.seq (.seq (.w4 317156399041677098 90285166973621218 137294838127332202 172517998094258178) (.w4 55241682601969781 99721192877656138 125754119353997926 54961211766966790)) (.seq (.w4 64533402159224874 146578873787293590 90287529174042502 145455331802942870) (.w4 295628773118645174 264379772236271422 10455177804321674 11757011452761002)))) (.seq (.seq (.seq (.w4 52002516980270102 127579501885064642 105770525539112042 55102860608996898) (.w4 178673519410875218 177542100403165914 146441271652323978 137293820359942966)) (.seq (.w4 128849068436036954 276480692233606071 27796712782758606 10492542847222118) (.w4 177123165079539746 177968745334771094 7812053748617254 211121265516806))) (.seq (.seq (.w4 51863351481927042 316172529288938942 188523477145551750 105766170325358318) (.w4 135461518367589914 101965991843923478 166992411001297530 167553088906400398)) (.seq (.w4 295628773135552062 180079081864499006 126879246103945798 128849068436036954) (.seq (.w4 141200390432165746 47648953618991618 288305024884082002 12602003264966274) (.w4 300974718906466666 7811534057574438 211121265516806 38774481609229698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71947192960454 135460801351587062 127581679353795690 167271605339492998) (.w4 167834572473307798 169246251033366078 176000297400602626 177262639832305198)) (.seq (.w4 317156403382391722 21608591521449770 26397751626368250 316176180293600230) (.w4 211924465812918 297450195661291522 116179644922138662 232433552012808154))) (.seq (.seq (.w4 194435813213539006 105625162294692670 64531250210868142 167553088906400398) (.w4 295623009309627046 308713176285646654 264379179498279626 139122939400754058)) (.seq (.w4 103271636196463542 288304492299489313 309271015234670622 126034700953650138) (.w4 130676504022423274 166990121646891386 126879967657005718 99714196331893766)))) (.seq (.seq (.seq (.w4 295623009249204806 49609966840644426 39056184174904514 48203661402898450) (.w4 139128084698955782 144190721805718454 128849068436036954 128008358530418011)) (.seq (.w4 308293261478399618 48206723705413826 167412342827848810 146583220321850010) (.w4 43560136284509190 40745021150004042 4434744859231490 145461271675338766))) (.seq (.seq (.w4 99714196372920362 295623009249204806 169246250923396978 127724641785286658) (.w4 308433804646518350 206395660709725054 207239939533644346 128708154922831902)) (.seq (.w4 11329601926268250 49611482916257798 166991672235991302 124768948412682894) (.seq (.w4 139122939400756570 177123538721641398 61723067520585798 236653129705262014) (.w4 144194578518313846 122516421591012234 49617577751810078 144190721805713522)))))) (.seq (.seq (.seq (.seq (.w4 128849068436036954 73115600407858818 59330156460969530 128005025635829842) (.w4 316168333223854626 249457200299312566 183882936783798882 217654419226561426)) (.seq (.w4 61715783185402126 99715566420429462 146581244700990054 128850588820116486) (.w4 167834568178209426 317156399041680038 144191022293786834 127724641785286166))) (.seq (.seq (.w4 127446873155998647 218620324152426 124060158455252034 167553080316203654) (.w4 264376031440471250 183839004634321802 96761303408648790 61861099231975146)) (.seq (.w4 55524192686639934 104782283552130586 137298441588904590 264379772237190138) (.w4 207275123971396490 127579493406546853 206397443116699538 55241347621134906)))) (.seq (.seq (.seq (.w4 207239063527426834 167126113173964214 177544239489289690 146583499503504826) (.w4 175996629665260342 130676503961608402 140245845779454807 89020595482988506)) (.seq (.w4 285495257283363378 51863441695375374 104785384518257602 49619042194099050) (.w4 303783614748491778 295623009173180034 180079107633123134 124768183778615878))) (.seq (.seq (.w4 177544239406980442 317156403382391722 208504111586122583 62280648609825414) (.w4 285488041798602186 104782283504682882 295623009309627038 144191052398269410)) (.seq (.w4 177544239359267722 31460671142596438 193873318481563178 11329602175574586) (.seq (.w4 55239466384427966 236659164175730050 285489132697358374 126032853996474258) (.w4 167135038162148070 308711870723329598 303820860609860298 0))))))))
def a24 : List (Nat × Nat) := [(1941,306288361358989128400578809496649264422990),(568,347128227970269591447493435503354779418769),(1381,90060369286017102042921557599208956019),(2021,344405968892925216514224745674619869036683),(1261,77681785872902588478677070),(153,37388675337195924657009529960257519633),(1749,37388715954017379208039845340037890093),(2158,57902698660469655349243102954370903452145547513998854333897658845098439426055)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127724641821990233 177123538721641398 246224666431787078 316167354144170427) (.w4 103658771832577114 12740576080634294 193871875262582314 105764727161815558)) (.seq (.w4 50174600373403662 297449585822467458 101968749382534358 128287333950229354) (.w4 123641691136532690 125758624690803626 144190721805713466 127724641785283170))) (.seq (.seq (.w4 316170661148656855 167135179872210906 31634558152413842 174445682450832225) (.w4 140248276729267450 167408618983588738 146442482833494682 145178229235065654)) (.seq (.w4 137292673541147454 105625162288142918 179938297082481570 144194578518316030) (.w4 135425613635064714 297449070468997554 70491196954054 96758992716235650)))) (.seq (.seq (.seq (.w4 99574863453166150 104782283504683990 130674820234937558 128287321138864570) (.w4 180079107594199250 264379772227101254 123643301740352394 246265099095053226)) (.seq (.w4 246365412469183593 236653039519603006 99574863350929758 104782283504683990) (.w4 137298441588904590 175996629550044154 139120766193700398 294783810218728278))) (.seq (.seq (.w4 145175076503618626 12738574776998950 317156399077723590 264379772227101254) (.w4 60063857180611466 37507938951042777 251850313278232346 14285329697145830)) (.seq (.w4 212233679470654 50174432869679118 31456145282499970 138138124873043998) (.seq (.w4 80015200102457618 167553084611300994 264379179521614406 177405009403386706) (.w4 237779875964588102 103657294137200446 99714196372919686 295623009248025158)))))) (.seq (.seq (.seq (.seq (.w4 127724688947613698 102813174346749034 246224481506495294 123639715376170715) (.w4 57641680326824874 211927714596938 142778532002472330 128286024115749170)) (.seq (.w4 137294790881517778 124662364381713326 186549072014671997 145172035666778914) (.w4 74666565642428622 61717174669348310 193869783693856522 56790237382117046))) (.seq (.seq (.w4 273244876797445666 101968749382539878 57635091829164906 308711870677323634) (.w4 177547851556786890 144189454622335186 146583499563275146 249888594518057782)) (.seq (.w4 70714496189574 135460221410279538 169246250913698442 127724641785286658) (.w4 177123538831347130 12775713377292358 194012561305832377 7679605768099211)))) (.seq (.seq (.seq (.w4 49189266156224834 130684123244725118 182892611812000106 232572060436469106) (.w4 128564621228183582 146442482833363598 123645393516695002 317156403382129582)) (.seq (.w4 135463726049729366 127440851663784834 99714196372917154 128286410557167786) (.w4 177544239400820946 175996629550044154 104782197689621094 222157168404663230))) (.seq (.seq (.w4 295623009333742450 180078785511362366 177544239406977026 135469494203880843) (.w4 303504639240505826 126034701041471030 112240116417630126 247916183384427750)) (.seq (.w4 118719044585331270 105625162294692622 145175158222558398 183875149935347166) (.seq (.w4 146583499567732106 137299098755469974 264380871748031482 128291242380041042) (.w4 246120053752270382 177547851540142809 175996629657652798 142748416858328894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128004609065165606 228772212842368914 167553088885820430 112662500595799042) (.w4 103095705798513542 21464522214545538 128289601748930418 178667922998234422)) (.seq (.w4 144192933721739330 176000297559723838 177542521377852974 316168341699466239) (.w4 180074786778710114 127582349428593298 220749896720122758 70161771913874366))) (.seq (.seq (.w4 21467631959867450 128289601748930418 178667922998234422 144192933721739330) (.w4 176000297559723838 177542521377852974 177118200254729527 11757771482759235)) (.seq (.w4 52002516980270102 52566420591674818 127581679393117290 264380480944672054) (.w4 2324223816175150 71428263282806538 144189471907976118 55100412564280202)))) (.seq (.seq (.seq (.w4 137299098735809494 202873408464068818 492600570872142 167413004145591750) (.w4 139089585759392650 21466897363574610 144194578419614286 206927902717973386)) (.seq (.w4 497660202123390 34974346230824962 204319576631349926 281829094903056781) (.w4 139123317371898134 126594274893562654 204286754523910086 169246250877518726))) (.seq (.seq (.w4 71146835601853974 144192933491707658 178667922998233518 295623284326338626) (.w4 130683367298371150 176000297449752558 74804604846575150 142782045390184994)) (.seq (.w4 299560785611916158 25685762277966798 121952592175632414 166991320084450694) (.seq (.w4 125049130474349126 70161771917414062 144189471907977942 178667922998233518) (.w4 295623284326338626 130683367298371150 176000297449752558 294775714277461550)))))) (.seq (.seq (.seq (.seq (.w4 145312627135021786 121530555804095594 282113748004703642 308712776784612942) (.w4 264379243922789066 132226686507225994 135462012359608294 34800572902868938)) (.seq (.w4 245805460153107218 39195598845844230 492815550972058 4433233030873110) (.w4 31736426034561158 166990121629193398 169246250913960590 176000297402568706))) (.seq (.seq (.w4 135459903532109358 241438934530199170 12781605913564078 288873176037661457) (.w4 109427835240287754 288867558198549854 77620760107360838 144189837039700630)) (.seq (.w4 128286410506048394 66641419335671827 169380275498846338 243694461331672538) (.seq (.w4 5419585161593618 70375187227214 166845359777317874 35013821380366986) (.w4 183877250411340045 142779249264500754 77618638299402958 305754454805908118))))) (.seq (.seq (.seq (.w4 145174999302999894 22307525431984750 146583503645249022 135463060325079758) (.w4 71426416504671874 177544157701408742 317155844990377306 137294790881517778)) (.seq (.w4 93247890127293914 109431468600429642 71881930410502 49646006152012042) (.w4 23011273006719325 633329440195230 141231605061976898 127863828611925374))) (.seq (.seq (.w4 142780890107021442 145453841371825538 57634911394144730 139123223034398778) (.w4 21463134976806802 166848138609230414 128287351130755742 169246250885915446)) (.seq (.w4 145033789402583042 264486056519077422 305754609459857566 280988294819389939) (.seq (.w4 145172989413494674 313918869794525146 297596877455950622 167411681297630302) (.w4 308711870567486106 123643254511047370 54012484530017194 0))))))))
def a25 : List (Nat × Nat) := [(16,729600183205224452),(1341,26254849379652885967804165817190572046),(2004,62264771529474588797181969),(1451,53337869793770546287918920713143320593),(907,1013423176393056334),(662,759552616998396816914359189461453383974958),(2166,1059753147078499512790537183372),(352,21270183518508593681271418461284958218),(1194,510078751652709356787265314833),(2172,40214035517576639209811456498202853516),(383,2329667123420140335958566136520241780313756212337278582788)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 188062117303879165 167412338557392258 19356810029109914 281694154297148674) (.seq (.w4 285067998248765458 314057330941957318 315182449313255342 109424597930672594) (.w4 167553088906399290 169246250885915446 177122001172107266 139120383794282966))) (.seq (.w4 96760318573252090 108163982000068958 200904433314630610 179234656885871258) (.seq (.w4 166707366922851919 41737248908313722 200906666809565406 192881773734724322) (.w4 167130863429165822 38214100165399190 47359459802153510 4714729522267226)))) (.seq (.seq (.w4 125889818625770478 51448990355752458 241440854256451586 308717359552730026) (.seq (.w4 192916326742954698 109002879195353929 128003376513747378 116044413728263698) (.w4 192885085326352930 16400347940197482 128287333950362250 179234364836487378))) (.seq (.w4 14145687505407510 35395622203491526 352314023936014 57633648685547642) (.seq (.w4 45106491719615878 4011020581012006 146583499563275446 144190721805722422) (.w4 168111344420328330 125893929027964954 208222048310034899 175997325284018242))))) (.seq (.seq (.seq (.w4 206252449369984499 167408176847590610 30649430232994458 109002879195353929) (.seq (.w4 116040690003544498 183877396273499706 193309294835336286 30614761252659746) (.w4 166988871898825170 295623009309102742 126880315551059774 4433245948546490))) (.seq (.w4 49752460972984838 19352781189742598 186547663221621206 317156403382131406) (.seq (.w4 175996629539955270 145035112101252550 307270592295931438 106897095496371226) (.w4 116047475946096170 169527983569178174 127587785785313338 141234104725211074)))) (.seq (.seq (.w4 166845054825603698 169246250793632130 127723696810168322 25020222497686710) (.seq (.w4 301391721572927913 138142527288446190 126735064026514118 34131102230839318) (.w4 493661511681514 210617785285017726 128291603149821034 57633648685551578))) (.seq (.w4 45106491719615878 137293665481196070 7679653007532242 11334468202466746) (.seq (.w4 168116622823325698 169246250923006670 13584953803870210 317156403336122394) (.w4 183879822977732498 309978675633263314 124767973442915902 4433245948546490)))))) (.seq (.seq (.seq (.seq (.w4 49752460972984838 19352781189742598 186547663221621206 317156403382131406) (.seq (.w4 175996629539955270 145035112101252550 179233471484988974 78324039450665579) (.w4 284507101323534710 205445407723816550 54960053214713997 132225003028154286))) (.seq (.w4 138134302255816610 92535854356174542 23155450772391574 307448471486273378) (.seq (.w4 128287329655131658 144191022293786834 123641755549373322 317156403382393550) (.w4 139121762580498022 128602777802573290 26679029062640409 167268130675167194)))) (.seq (.seq (.w4 11333141057573530 53973756678570202 45107883418388070 127723696661660198) (.seq (.w4 167411148713001827 166571399928582810 128147167579807966 186302416457896598) (.w4 169486460864635377 34270392443806242 109427827505697966 309975248134276342))) (.seq (.w4 179233471647385658 139120766078618118 137298441588904602 19351909422665238) (.seq (.w4 49750824540243202 47359459768074246 4714729522267226 4433245948543170) (.w4 186547671811817910 146583499563274922 144190721805722422 145030396330054538))))) (.seq (.seq (.seq (.w4 186408075714727470 42582202265961890 29071845513960206 176564750492566002) (.seq (.w4 43423354208584950 167271596713379338 176001908053185174 125750111941758486) (.w4 128002112651886650 303187641792008854 243695656371685314 166845334001881006))) (.seq (.w4 175996629677707926 126914164148604378 41588694484194481 17381618985411258) (.seq (.w4 142078366438720198 310398096112422442 307447470856930966 176559536612778706) (.w4 167130859225548266 167975314256630418 38214418104389182 125750515663176002)))) (.seq (.seq (.w4 128145389550895162 492789548122234 42433798032130174 14144669487398934) (.seq (.w4 36380767441584282 45110172621537750 168116622823325698 317156403382131406) (.w4 175996629539955270 127723696658910662 120686023445614619 89020002819580482))) (.seq (.seq (.w4 40322228997136930 128287321065066026 137294790881517778 25268066898121834) (.w4 310256319504122570 137290697682260606 40748607602889938 140248285139766774)) (.seq (.w4 145456620350279034 251850901530550558 145175819668227098 6826848373509690) (.w4 47359360984088590 18084911135786166 4151762353979794 1111356671234)))))))
def a26 : List (Nat × Nat) := [(279,1272637121135106822858380492807),(217,273902948223092224767897870643255031181713600799711246),(1204,23295503662847143038278028625975063906115839221818),(317,13503584178737808785454),(1323,275403180211578754300178638056591143355546719415042065),(777,42041744306569902579578417902330855564),(30,510078751652709356787265273873),(910,374860130064653782366897923028080593401936353579342536811160524808474985195163747719795843082),(909,13503534637492640268334),(901,9000955749280761418533069574264780499906306145586788303046492049748787230),(1030,4178565133539437939299380600619025),(258,63910559160502807057824853693245875153622208651213478780266415329005984268188723777249290)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 40 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff0850908120f441d482010011ef63ac05440a7414e429c45310a5c14b227744cf092d0fa41f1835e847e08b00ff01cf036c069e0cf4192030305f20a900e381a302be051406880a2012a024c04880900036006400b0014 else 0x289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e) else (if page < 3 then 0x291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e else (if page < 4 then 0x299e5338a6694cc29965328a6494c8298e5318a6294c429825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e else 0x2a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0))) else (if page < 7 then (if page < 6 then 0x2aa05538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a889510 else 0x2b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad95592ab0555caab15552aa8554caa91551) else (if page < 8 then 0x2ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac99592 else (if page < 9 then 0x2c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d2 else 0x2ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b099612)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b299652 else 0x2da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b499692) else (if page < 13 then 0x2e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d2 else (if page < 14 then 0x2ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b899712 else 0x2f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba99752))) else (if page < 17 then (if page < 16 then 0x2fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc99792 else 0x30246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d3) else (if page < 18 then 0x30a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a1813 else (if page < 19 then 0x31266248c489890311e6238c46988c31166228c449888310e6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a1853 else 0x31a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a9894))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x32266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d4 else 0x32aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97192d325864acc9519293250649cc9319253248648cc911921323e6478c8e991c32366468c8c9918322e6458c8a9914) else (if page < 23 then 0x332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab9956 else (if page < 24 then 0x33aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996 else 0x342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d6))) else (if page < 27 then (if page < 26 then 0x34aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16 else 0x352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a56) else (if page < 28 then 0x35ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97 else (if page < 29 then 0x362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad7 else 0x36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a else 0x37ba6f70ded9bda37b26f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba7374c6e94dd21ba337426e80dcf9b9e373a6e70dcd9b9a) else (if page < 33 then 0x383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde else (if page < 34 then 0x38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f else 0x393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f))) else (if page < 37 then (if page < 36 then 0x39be7378e6e9cdc39b67368e6c9cd839ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f else 0x3a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d153a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce0) else (if page < 38 then 0x3ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d21 else (if page < 39 then 0x3b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d61 else 0x3bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da1)))))) else (if page < 60 then (if page < 50 then (if page < 45 then (if page < 42 then (if page < 41 then 0x3c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de1 else 0x3cc27980f2f9e5e3cba7970f2d9e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e21) else (if page < 43 then 0x3d467a88f509ea03d3e7a78f4e9e9c3d347a64f4c1e973d2c7a54f4a1e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e62 else (if page < 44 then 0x3dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec13d807afcf5f1ebd3d787ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea4 else 0x3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c1f173e2a7c50f899f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd27ba0f739ee6))) else (if page < 47 then (if page < 46 then 0x3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c else 0x3f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f) else (if page < 48 then 0x3fe87fccff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f74fee1fdb3fb47f64fec1fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb0 else (if page < 49 then 0x406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a803100520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff5 else 0x40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40928121023a046408a81110212041407e80f901ea03b407480e501c2037)))) else (if page < 55 then (if page < 52 then (if page < 51 then 0x417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b4114822504420864108820d0412081410081fd03f207d else 0x41fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0) else (if page < 53 then 0x427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110421e8439086a10c42168429084a108420e8419082a10442068409080a100 else (if page < 54 then 0x430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140 else 0x438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181))) else (if page < 57 then (if page < 56 then 0x440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1 else 0x4482890111fa23e447a88f111da23a447288e111b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201) else (if page < 58 then 0x45068a09140a28044fe89f913e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a242 else (if page < 59 then 0x459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8acd15922b145608abd15722ad45548aa5153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba29645268a41147a28e451a8a31145a28945108a19142a284 else 0x461c8c35186230b46148c251842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8517022df45bc8b7516e22db45b48b6516c22d745ac8b5516a22d345a48b4516822cf))))) else (if page < 70 then (if page < 65 then (if page < 62 then (if page < 61 then 0x469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f else 0x471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f) else (if page < 63 then 0x479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f else (if page < 64 then 0x481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf else 0x489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f))) else (if page < 67 then (if page < 66 then 0x491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f else 0x49a49341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292dd25b24b5496892cd25924b1496092bd25724ac495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498492e925924aa49449269249248a490) else (if page < 68 then 0x4a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e127ba4f649ea93d1279a4f249e293c1277a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d849ae935926aa4d3 else (if page < 69 then 0x4abc95752ae255b4ab495652ac25574aac95552aa25514aa0953d2a7254d4a98952d2a525494a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25344a6694c9298a5304a5e94b9296a52c4a5694a529425274a4c9495291a5224a42947d28f251d4a38946d28d2519 else 0x4b40967d2cf259d4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c325844b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0255f)))) else (if page < 75 then (if page < 72 then (if page < 71 then 0x4bca97912f1a5e24bc297812efa5de4bba97712eda5da4bb297612eba5d64baa97512e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5b94b7096d92daa5b44b6696c92d8a5b04b5e96b92d5a5aa4b5296a12d3a5a64b4a96912d1a5a1 else 0x4c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e6) else (if page < 73 then 0x4cca9991331a6624cc2998132fa65e4cba997132da65a4cb2996132ba6564caa9951329a6524ca29941327a64e4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a626 else (if page < 74 then 0x4d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba6964d2a9a51349a6924d229a41347a68e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a666 else 0x4dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d64daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a6))) else (if page < 77 then (if page < 76 then 0x4e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a4e329c6138ba7164e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e6 else 0x4eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba7564eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a7424e829d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e4e5a9cb1395a72a4e529ca1393a726) else (if page < 78 then 0x4f4e9e993d2a7a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e553ca27934f249e453c8278f4f1c9e353c6278b4f149e253c427874f0c9e153c227834f049e053c0277f4efc9df53be277b4ef49de53bc27774eec9dd53ba27734ee49dc13b7a76e4eda9db13b5a76a4ed29da13b3a766 else (if page < 79 then 0x5088b4317f7aecb517ec15545da8de55d0b0a978b29f25d14a7bd701b068547cae25511a8d850c2be6587bb0615d6ca699759301056ccc241488acd6542ec3a987ca7c44f869f093e0a7c04f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b04f5e9eb93d6a7ac4f569ea93d4a7a8 else 0x5256b0bd5d72bb6576ea11d5992d5452ccb375481294059a6a62584faabf5768b7517fead665072a30980728575a16a3b1865283b5326ac4d4872d395d78baa1455aa455510c2d16d6afad5d5ab8bd7a9ae2c5ba0ad9d7daae29608ebdf1621aea755cebc296892914585ab0ad767af0f)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10281 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10281)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 60, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5116) : wantedMask i=outRhs i := by
  by_cases he0_40 : i<2560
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
        · by_cases he35_37 : i<2368
          · by_cases he35_36 : i<2304
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
  · by_cases he40_60 : i<3840
    · by_cases he40_50 : i<3200
      · by_cases he40_45 : i<2880
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · by_cases he43_44 : i<2816
              · have h := outPg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := outPg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := outPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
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
      · by_cases he50_55 : i<3520
        · by_cases he50_52 : i<3328
          · by_cases he50_51 : i<3264
            · have h := outPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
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
    · by_cases he60_70 : i<4480
      · by_cases he60_65 : i<4160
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
            · by_cases he63_64 : i<4096
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
        · by_cases he65_67 : i<4288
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
      · by_cases he70_75 : i<4800
        · by_cases he70_72 : i<4608
          · by_cases he70_71 : i<4544
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · have h := outPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
          · by_cases he72_73 : i<4672
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_77 : i<4928
          · by_cases he75_76 : i<4864
            · have h := outPg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · have h := outPg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
          · by_cases he77_78 : i<4992
            · have h := outPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases he78_79 : i<5056
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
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
