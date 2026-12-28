import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3480d103380c803180c402dc0b602d40b202bc0ac02ac0a702840a0026809502500930248091024008f022c08a0224088021c085018c061018005e017405a0158054014c04f013404b0128049012004701180450110043010403f00f803d00f003b00a0024006c01a00640180058014 else 0x60417305c816e05b016b05a416605901610578157054414f053414604d813304c813104c012f04b812d04b01270498124048c122047411a04641170458113044410d043010b042810904201070410103040410003fc0fc03ec0f503c80f103c00e8039c0e303700db03680d603540d4) else (if page < 3 then 0x8c022f08b821c084420f082020207fc1f907d81f507cc1f207bc1ee07b41ec07ac1ea07a01e507901e307881e107801da07581d407341cb07281c907201c707181c507081c006fc1bd06b81ad06981a506901a3068019e0664198065c19606501930648191063418c062c1860610182 else (if page < 4 then 0xd083410cf833d0cd83350ccc3320cc032f0c9c3250c903170c503130b5c2d60b502d30b442c00afc2be0af02bb0ad82b50ad02b30ab02ab0aa82a90aa02a10a8029e0a742970a582930a482870a1827109b426b099c266098025b096024e0934243090423b08e823908e023608d0231 else 0x1060416103440c102c40a10244080fec3d80f5c3d60f503cf0f383cd0f083c10ef83bd0ee43b50ed03b30ebc3ad0eb03ab0ea83a90e7839d0e643960e2c38a0e243880e1c3860de43780ddc3750dcc3720dc036d0da83670d983640d8c3620d843600d7c35e0d4c3510d4034f0d3834d))) else (if page < 7 then (if page < 6 then 0x12e04b612d44b312c84b012b04981258494124c492124048f1238488121848311f847d11f047b11e847911e047611d447411cc47111b44651190462118445a1144450113c44d113044b11284491120444110c441110043d10ec43a10e443810dc43510cc43210c042f10b442b107841b else 0x14f853d14f053b14e853914e053714bc52c14a8527149051a1450511144050f143850d143050b142850914205071418505141050313b84ec13ac4ea13a44e8139c4e613944e4138c4e2137c4de13704d8135c4d6134c4d213384cb13244c813184c513104c313044be12f04bb12e84b9) else (if page < 8 then 0x18045fd17f05fb17dc5f617d45f417cc5f217b85ed17b05eb17a85e917945d517445c317085bb16d85b516d05b316c85b116b05ab16a85a916a05a316645931644590161c57b15e457815dc57615b456c15ac56a15a4568159c5661594564158c560157c55d154054d1518541150053f else (if page < 9 then 0x1ba86e91ba06e71b986e51b886e11b806d61b486cc1b2c6c51b006bc1aec6ba1ad86b51ad06b31ac86b11ab06a81a946971a586951a506931a106831a0468019f067219c467019a866919a0666199466318cc63218c463018bc62e18a8628189c6251890617183460c182c6091818602 else 0x1f0c7c21efc7be1ef47bc1eec7ba1ee47971e587951e507901e3c78e1e3478c1e2c78a1e247881e107831e0877f1df87791dd87741db475f1d687581d587531d4474c1d287441d0c73e1cf47381cd47341cc872f1cb872a1ca47281c9c7261c947241c887211bc86f11bc06ef1bb86ed)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x218085821508522124848211c846211483620d483420ac82a20a4828209c8262094824208c8222084820207c81c206c8192060815204c8122044810203c80d201c8031fd87f01fb47ea1f907e01f747d81f5c7d61f547d41f4c7d11f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c4 else 0x24b892d24b092b24a891e247491c246c91a2464918245c9162450913244890d2424908241c8fb23e88f823dc8f223a48e523908e323888dd23688d923608d4234c8d223408ce23348cc232c8bd22ec8b622b48ac22ac8aa22a48a82260893224088e223487521d087321c487021bc862) else (if page < 13 then 0x27909e327889e1277c9de27749db27689d9275c9d427489d027389cc27049b926d49b226c09ad26ac9aa26a09a5268099f267899d267099b26689982658995265099325f897c25d897525a8966258895e256c959256095725589552550951254094f2534941250093d24ec93924e092f else (if page < 14 then 0x29c4a7029bca6e29b0a6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a58293ca48291ca452910a422900a3e28f0a3a28dca3428cca3228c4a3028bca2e28b0a2a28a4a28289ca26288ca202878a1b2848a10283ca0e2834a0c2828a08281ca0428049ed27b09e7 else 0x2c10b032c00aff2bf8afd2be4af82bdcaf62bccaf22bc4aef2b8cae12b7cadb2b54ad32b18ac52b10ac32af8abd2af0abb2adcab52ac4aaf2aacaa92a9caa52a8ca9d2a6ca972a4ca912a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a8329fca7e29f4a7c29eca7929dca7629cca72))) else (if page < 17 then (if page < 16 then 0x2fdcbf32fb4be72f94be12f7cbdd2f6cbd32f1cbc52f0cbbc2ec4baf2eb4bab2decb792dd4b732dc4b6f2db4b672d94b592d4cb512d3cb4d2d1cb392cd4b312cc0b2f2cb4b2c2ca8b292ca0b262c94b232c88b212c80b1e2c74b1b2c68b152c50b132c44b102c3cb0e2c2cb0a2c24b05 else 0x33a8ce93398ce43384cdc336ccda3364cd53350ccf32fccbd32d0ca4328cc97324cc8d3204c7f31f4c7b31e4c7531ccc7131bcc6d31a4c673194c633184c5f316cc59315cc553144c4f312cc49311cc45310cc3f30f4c3930dcc3530ccc263090c223044c0f301cc053004bff2fecbf9) else (if page < 18 then 0x38d8e3438c0e2c38a8e283890e203840e0e3830e0437d0df037a4d7835c0d6f35b4d6935a0d663594d64358cd613580d5e3574d5a3564d58355cd553550d533548d4d3514d44350cd423500d3e34f4d3834a0d263490d1c3414d013400cfa33e4cf733d8cf533c8cf133bccee33b0ceb else (if page < 19 then 0x3cb4f2b3ca8f293ca0f263c94f243c8cf1e3c5cf163c54f143c30f083c10f033c04efd3bf0efa3be4ef53bd0ef23bc4eee3bb4eec3ba4ee83b9cedd3b70edb3b68ed63b54eb53ab4ea93a9cea53a84e9d3a6ce993a4ce8f3a34e8b3a24e873a0ce7f39f4e7b39a4e673954e4138f4e38 else 0x3f00fbf3eccfaf3eb8fa83e9cfa53e90fa03e74f9c3e60f973e58f923e44f903e18f823dfcf7e3df4f7b3de8f783ddcf763dd0f733dc4f703dbcf6e3db0f6b3da4f683d84f5f3d74f5c3d6cf573d58f543d4cf523d44f4d3d24f443d0cf403cfcf3d3ce4f383cd8f353cd0f313cc0f2e))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x410904040fd03d40f103b40e503840d903040a10274099024408d021408101f407501c40690194061017405501440490114035009401100340050003ff8ffd3ff0ffa3fe4ff73fd8ff53fd0ff23fc4fef3fb8fec3facfea3fa4fdf3f6cfd43f4cfd03f30fcb3f24fc83f18fc53f10fc3 else 0x43910e243790dc43690d1433d0cd43210c643150c343050bd42f10ba42e10b642d10b342c10ae42b50ac42a90a942a10a742990a542890a14281092421d086420507f41f907d41e907341c907141b506a41a5068419905f417905d416d05a41610574159052414104f413904b4111043) else (if page < 23 then 0x46d51af46a51a7469519b4665197463518b462518045fd17d45ed17545c517045b916c45a11634589161458115e4561154454d152454514f45251474515143450913b44e113644d513344b5128449911b446510f443910d443110644050ff43f90f643d50f443cd0ee43ad0e943a10e6 else (if page < 24 then 0x4a652974a552934a252884a192854a0d27c49e127449cd27249a92684991263498926049612554949251494124e4931246490d242490524048e923948e1237488d221487d21d48512134845210483d20d482120248011fe47f11f347c11ef47b11e847851dd474d1cf471d1c346e91b9 else 0x4d213474d1933f4cf533b4ce53374cc132e4cb132a4ca13224c8131f4c7931d4c613164c513124c293094c213074c193054bfd2fd4be92f84bd92f44bbd2e94b9d2e64b952e34b752d94b612d64b512d34b492cb4b212c64b112c24afd2b94ad92b44ac92b04abd2a74a912a34a892a1))) else (if page < 27 then (if page < 26 then 0x507141b5069419506141750594155051413503940d503140b50294095021404500d4004ffd3fe4ff53fc4fe93f94fe13f74ee93b64ec53ab4ea13a44e713944e4d38d4e293894e213824e0137f4df537b4ddd3734dc93714dbd36a4d9d3664d953644d8935c4d613564d5134b4d29349 else 0x520d48251fd47e51d547451cd47251b546c51ad46a51994655191461517545b5169459516145751594555151453513d44b5129449512144751194455109441510143f50f943d50f143b50e943950e143750d143350c943150c142f50b942d50b142b50a94275099424508d422508141f) else (if page < 28 then 0x53f94fd53f14fb53e94f953e14f753bd4ee53b54e8539d4e653954e4538d4e253754dc536d4da53594d5531d4c653114c353094c152fd4be52e54b852dd4b652d54b452cd4b252c54b052b54ac52954a2527549c526d49a52614965255494524d492524148e5231488521d4865215484 else (if page < 29 then 0x57355cc57215ab568159e5669597564d591563958c56295875615584560d582560157555bd56e55ad56955a155a5561551553d54a5525547551553e54f153b54e153454b952d54b152b548151f547951d547151a5455514544d511543d50e543550c542d508541d503540950154014ff else 0x5b856df5b656d25b416bb5ae56b85ad96b55acd6b15abd6ac5aa96a65a896a15a7d6965a1d68259f967559c566e59b166b59a966959a16675999661598165e596d654594d651594164f592d648590163f588161d5869615582160757fd5fd57d55f057b55e757995e357895d9574d5d1)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x6055807601580160017fb5fe57f55fb57ec5f957e25f857d25f2d7c95f017b95ed17a85e997a45e8d7a05e657985e597955e517935dc97635d7d7575d557545d4974a5d1973c5cc172f5c9571c5c617155c417095c197045c056fd5be96f75bd16f25bb56eb5ba96e85b996e55b8d6e2 else 0x64d593464b19276499924648d92264619156451912644590d642990964058fe63f58f763c18ef63b58ea63a18e663958e463658d8634d8d2633d8ce63258c663058bf62c98a1628189e6271899624188a621588161b986a618d859615d84d612d846611184160a1827607981d606d81a) else (if page < 33 then 0x6b41acd6afdabd6af1abb6a3da8069fda786995a56692da49691da4068059ff67f19f967dd9f667c59e767719da67299c967219c166f59a6668d99d66619926631989661d986661597c65e597665d59706595964658995e657595c65659586555953654594e65359476519941650193d else (if page < 34 then 0x7109c3f70f1c3870a1c277099c1e7075c1b6ffdbf06f91be26f81bdf6f71bda6f61bc46ed9bb36ec5bb06ebdbad6e69b926e3db8d6e15b5b6d69b576d55b526d45b4d6d2db486d1db3f6cf5b3b6ce9b356cbdb2b6c91b236c69b186c5db126c39b0d6c09b006bb1ae96ba1ae36b61ad5 else 0x7541d4b7521d477519d3b74e9d3574c9d3074bdd2c74add2a7489d217481d1f7479d1c7469d16744dd067415d027405cfc73ddcee73adce87325cc47309cbe72e5cb772c9cb072bdcad72a9ca87255c947239c8b7215c84720dc8171e5c7671d5c7171c1c6d7161c547139c477119c44))) else (if page < 37 then (if page < 36 then 0x7861e17784de107839e077811e037805e0077f9dfd77e5ded77a1de6778dde27779dd8775ddd57751dd37749dcf7735dcc772ddc77719dc176f1dbb76e1db576d1da47681d9f765dd957649d917641d8a7625d887619d857609d8075fdd7e75ddd7675d5d74759dd667581d5f7569d52 else 0x7b99ee57b91edf7b79edd7b71edb7b65ed87b4ded27b3decd7b31eca7b19ec37afdebe7ae5eb87ac9eae7ab1ea47a81e9f7a55e947a4de927a31e8b7a21e877a01e7f79f5e7579cde7279b9e677999e657979e5d7955e4c7901e3e78f5e3c78e9e3478c5e2d78ade267889e1f7871e1b) else (if page < 38 then 0x7dd5f747dbdf6a7d9df647d85f607d79f5d7d49f507d29f497d11f437d05f407cf9f3a7ccdf317cc1f2e7cadf287c99f237c89f217c81f1e7c6df1a7c61f177c55f147c2df0a7c25f087c1df067c15f047c0df027c01eff7bf5efc7bedef87bddef37bbdeee7bb1eeb7ba9ee97ba1ee7 else (if page < 39 then 0x818604f813a048811e03980e202d80860208076019805e00e803600a801a0058009ffe7fe9ff67fd5ff27fc1fef7fa1fe27f81fdf7f65fd77f51fce7f09fc17ef1fbb7ee9fb77ed5fb47ec9faf7eb5fa97ea1fa77e99f9e7e75f997e5df937e45f8d7e2df877e11f7f7df1f7a7de5f76 else 0x84de11d84660e5834a0d183420cf833a0cd832e0c983220c7831a0c583120c283060c082ee0ba82e60b882de0b682d60b382c60b082be0ae82b60ac82ae0aa82a60a8829e0a682960a4828a0a0827a09d827209b826a098825e096822e0868212083820607f81fa07a81e206e))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2558 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 62, refAt (2496+i.val)<8504 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2558) : refAt i<8504 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3450, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2558) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3450, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74496301268150261 92397620941621966 123356470953846026 82827458894014459) (.w4 918055834683134 254816207308000194 112495423355952206 89026642688544102)) (.seq (.w4 146019514406603294 1197280232407582 242005492129537898 359805570333714431) (.w4 62700808129154182 265081221899421422 360217603598395382 359662277210351610))) (.seq (.seq (.w4 267754760927420322 41589635081241738 1900001190674438 109708203036704802) (.w4 127305169383132386 109285921983761342 62418998175665034 82833372883258506)) (.seq (.w4 281130793064796114 127164101299601554 111116183728358594 193866966107760618) (.w4 4159381753112546 90673149689007662 113367609628363470 33147499191799862)))) (.seq (.seq (.seq (.w4 282952756978978310 241864999454319570 265750911519890142 106752827432313242) (.w4 71003967751654282 5843627523114974 141098839088496642 9641594064283646)) (.seq (.w4 359665614576623918 249879537513864266 141935065042983874 329970013061982170) (.w4 359557793871236638 345590937847661981 48493193871958318 360260416059671614))) (.seq (.seq (.w4 66080707067454745 24701334322219270 82405155949448322 14148487722902794) (.w4 124483337140511662 249883742383969670 99051637558411382 55982160679469665)) (.seq (.w4 146015348208632141 109988664595779610 274939769557553126 81840878923745422) (.seq (.w4 142507635581192910 12033723383611418 149536929304608934 35262044647525118) (.w4 193875010581242518 74953675583590314 148981603034138714 4159540772415486)))))) (.seq (.seq (.seq (.seq (.w4 42861744474889150 127166390614167490 359552996323960790 1205775896481705) (.w4 233559778275951150 211151370787458 33143977021079970 359382615040921654)) (.seq (.w4 250027773781544402 97188596722762946 329969996062067406 99047905447054878) (.w4 282953078968222037 334185622159164278 274930969407586494 75226474726363050))) (.seq (.seq (.w4 75932301023710678 66500857763930382 320955198801905942 25126188027023334) (.w4 359517742990951122 42864634887219162 255094486686174750 284933995427339198)) (.seq (.w4 43146844226103259 184271361724581230 123363476223368634 44830033509288218) (.seq (.w4 336715967870079778 192178206477976978 60035342952371546 7529904473834914) (.w4 346858172243443714 289715749792720550 313775356815052334 211125593113646))))) (.seq (.seq (.seq (.w4 38211544518689474 164879012381393570 184302787111754190 96305251744419374) (.w4 183735636544784922 59181700894495782 43136046679262862 172062203147388270)) (.seq (.w4 191619942467048110 25685366889845326 122656468632276462 256362734695419274) (.w4 254953736312923946 33706905635034231 4152338173853730 151785409262948791))) (.seq (.seq (.w4 281130784707776950 155977190892830866 357513166841520790 358111300239952790) (.w4 124630676067001610 159563414562998374 81982363948885273 172056714265433190)) (.seq (.w4 295759859709182510 281130784707641378 159253975308108034 250020274880712998) (.seq (.w4 918605473550555 231588143472247458 5137071120260718 159530575208580450) (.w4 14707597984333870 348395658866393258 249738800112281486 127728112105495486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120966626521975502 254390708989396726 159563414562999766 21607106460583229) (.w4 211778439152226 160370451733618618 128151664701018590 238064559202831918)) (.seq (.w4 32159337521977806 102951790020596234 160378930074557578 2744409058906590) (.w4 4997308485671482 6413131567399058 35677797290804270 24418712291573778))) (.seq (.seq (.w4 164875133737042594 232432581401051754 232716483105987182 255094486715800010) (.w4 358959805574611062 97323407096482050 63122694186796810 62841210642833858)) (.seq (.w4 248755806444133378 254953736293124198 74951103004746466 284931847768704850) (.w4 11580528062041646 12041986903975558 179229193576448190 312798575102863022)))) (.seq (.seq (.seq (.w4 321941718487732814 74947581011493594 184299544265295962 77760711517997194) (.w4 62137527477275318 255236237902815970 249746457951673062 289716815274908610)) (.seq (.w4 352769323179911130 359062142618904526 149535748228712182 124482787674103150) (.w4 143176187006491422 359374205470712750 244253808839430298 251012966375296962))) (.seq (.seq (.w4 916960732156343 124914268359427830 23718121552154678 127719852949839290) (.w4 249879537513995338 145989708430777282 95922036622433854 92397620792068810)) (.seq (.w4 319408100262349094 5566791012781142 122793585626906770 112663978022316027) (.seq (.w4 146025325497354718 126312907380297702 159526374696100054 264797861599452122) (.w4 359665640297276054 241865003751902674 352769464713943774 121959837789366267)))))) (.seq (.seq (.seq (.seq (.w4 232147613545893462 319439942879347358 126316351912355073 36950675263790522) (.w4 90145619122916902 70863492256040694 15551971483524462 232181798353181770)) (.seq (.w4 257904194155120689 126314715580932602 231591901670874554 5141224144568378) (.w4 319408293441379686 360081410215576930 241868139408326774 284652159451310075))) (.seq (.seq (.w4 250873504391168222 311530511463940254 75226474726363050 124487177131068886) (.w4 250028989433970806 17381528642977962 212938070753974 346847542210406054)) (.seq (.w4 141944629716385838 249746299129505750 9500211183062574 277051184154084270) (.seq (.w4 124493284337847846 4159536477051958 320954812254722846 106893556290096034) (.w4 122802819576432382 11752531748890607 311522707506144538 74946984025595526))))) (.seq (.seq (.seq (.w4 145040957655156826 78463501529974894 109989317195794274 142501077203362722) (.w4 25685366889844874 14707434901409262 348124762394001410 289713744171308422)) (.seq (.w4 358536381928777690 127727966172293014 356601395986245458 343612151968368237) (.w4 122798868266161054 161640946122165662 358569341390625242 174444415367578761))) (.seq (.seq (.w4 105908849338296186 302942849062873038 156575100920995426 124623520547153270) (.w4 254105334456720910 58484035183647818 44261950863638702 90286996613309762)) (.seq (.w4 101121798888950746 310540345457969114 57464342198816286 25826748685681566) (.seq (.w4 173608395957538254 177267746593379230 121952768248326094 232855107388247638) (.w4 32619793593080286 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2559,10345564875059286217885287774799229138719121964422863570214926),(397,742796666339456884927222611979),(2515,285873925268516936734944104077328725492079842742616075),(1108,33898802868106906485846409507403554822),(2269,30512214372229160169496299244304033821874140069899),(2533,175868431667683664200999202257893303038700158691172369),(2547,284373236739350282770455755544203020489082486460366855),(1923,6681682504696590541529419636773441206123243514623730225878557894929162247),(231,5767883783286150208258765759625373657698138669078012982474871456652534801698851528711)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152173404761424797 15696084830592982 174452730624934330 25971240044536406) (.w4 127446250513433310 337419122715468302 254953736430620114 106752337939733426)) (.seq (.w4 101121798896290726 125471875476169338 306746854336398239 32584531818252370) (.w4 62701993730706926 101120338556814250 127157671785463818 127729014128317826))) (.seq (.seq (.w4 261425251332198406 38359566493589007 177123530181117226 308007934012362146) (.w4 50602907634310262 166292271200633759 5141563332953154 124625354553629978)) (.seq (.w4 161647637569667998 126322123220156582 152209103629262806 173601266261231082) (.w4 257064687084308590 311386866429140586 46514528063652578 177123538771317662)))) (.seq (.seq (.seq (.w4 129130367269408162 254813011829269042 144334079174057022 53411421140621790) (.w4 161640886199844866 110277199383203310 11614693392453154 173599895908196250)) (.seq (.w4 169523379467257966 176696193679557346 248763305482719586 124625354553624658) (.w4 12034049656168478 348395654573129842 69174633820129418 288874206871882714))) (.seq (.seq (.w4 62700447349279438 61996789972405790 270716257872971506 144331227242110214) (.w4 127726772108207914 242287362479695698 356566211613891646 46515210974436615)) (.seq (.w4 122798404395930102 256362734695419274 5137006516280847 238769410480474194) (.seq (.w4 492772376642986 127159570191287406 254814025495414502 249746453656705766) (.w4 38076601135340478 270751373450089858 306316391144292921 338407111258604706)))))) (.seq (.seq (.seq (.seq (.w4 42854859540332578 5147387423818170 6122709994636402 351863049749518) (.w4 34839814821184754 244255827573145662 4300119341866510 193726314726758874)) (.seq (.w4 73367678481406434 128709168591473522 57211556512990098 257059339765876154) (.w4 160515991112325638 25967486122658906 161779059316818654 122798404395930106))) (.seq (.seq (.w4 308007934011706782 38069621825674358 110278019603598830 31174335220879870) (.w4 27375018962031058 26952060135476798 161074259583762750 160515991233955950)) (.seq (.w4 161777830935331554 321941615516258618 124625354553624658 238768238055068162) (.w4 58476802246903234 351845903303918 39759545481887758 111536806815532142)))) (.seq (.seq (.seq (.w4 63263423333076006 65937886363059958 62843169129170994 314198339039594242) (.w4 254813011859151874 255094478214208230 232998018228362170 125475101095302530)) (.seq (.w4 359345095064362510 122802063661272658 128008530524704314 140536709506441039) (.w4 144468533212685974 640772730199886 44261950870848754 7812208367273331))) (.seq (.seq (.w4 299419442545102746 49050817955432530 343048935692640130 37366178973680754) (.w4 44543425802469798 2182494296278250 270715660760455586 233138755700982842)) (.seq (.w4 249887032113302994 21154070072728514 112384178028744242 333621607305122510) (.seq (.w4 112812055591715446 62135611960660886 44267311040759542 156434359113288498) (.w4 310547565462488126 233562990893138366 127157628761872818 124492051764029254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 249887195440418350 161500668085738434 44831961949575639 38211699356533786) (.w4 176560558752203978 122656468495435174 351845988633994 356287536957171374)) (.seq (.w4 62139481710993450 127726372679525090 254953723534711882 4300123636964282) (.w4 232752882887626754 920164864430705 357965958659900478 311524365475711694))) (.seq (.seq (.w4 152071630259036898 75648695720814406 254386908101807574 161500668085738434) (.w4 122802818614271502 72979914701964659 64953170587093230 257061796478788190)) (.seq (.w4 166141079611967682 25826121796096718 66640697696257086 76352460473696430) (.w4 64248701501245402 62137523107072266 100841500676785910 310547565462489914)))) (.seq (.seq (.seq (.w4 319268904474974702 127726771958779310 255094478214208598 144185688049392574) (.w4 232713266211000814 352480611140280927 156439676284638042 236375816765510466)) (.seq (.w4 126459713756661870 36946986104332590 48207758909579070 38211016239154378) (.w4 50876978014524306 176001508519642150 129130367269409686 76916127939624970))) (.seq (.seq (.w4 308005490163649634 62988867561004150 106471343825553158 62843169122355362) (.w4 314198339039594242 245948207950142466 242287362479689262 249746457952197694)) (.seq (.w4 144185688049392574 232713266211000814 775419052662690 5425520806009474) (.seq (.w4 42398533398107522 6685385296776738 42716145123267394 359688487108958) (.w4 289718992560793262 63124644102735622 288449181405742822 25971235749430518)))))) (.seq (.seq (.seq (.seq (.w4 176001736134034142 74952537428529502 309555908901537882 144190485511736814) (.w4 249887040588291598 255097579187149754 352766303711468606 356604419524468642)) (.seq (.w4 243829620665031749 245807796921633758 333941990288726862 3035419074830633) (.w4 122803648517971218 319970560495783482 14854919815240654 352472939299514))) (.seq (.seq (.w4 313391100190590186 73960528994049073 333902759970932462 123356500998820610) (.w4 38358990967084294 15556322445825270 147992970431375270 319970560441778294)) (.seq (.w4 24565806511758262 335589891750822062 313392938243002938 97744451561528369) (.seq (.w4 81419126005499646 325914820872308974 158259780252147725 78893552151110702) (.w4 188804565570751542 313355846810403530 147990810026385314 319970560495916418))))) (.seq (.seq (.seq (.w4 335589891750822062 313392938243002938 96196553744911033 75930557292415222) (.w4 14428949146831414 188804453946692566 25403883306025226 356422519067443930)) (.seq (.w4 75226474928607502 8946393371314278 351863062070402 235525537571347378) (.w4 327717006556075394 187955042617206094 124487649379947066 356569235152381738))) (.seq (.seq (.w4 341223952852886219 243835469577820642 62983004690390066 245801276949858030) (.w4 78893306221402958 15556713143274550 299146669159023306 245806718872260114)) (.seq (.w4 231171325592666234 188099400843071006 44261950830879822 250026060303243906) (.seq (.w4 80716847487324726 62420689537833654 299987714091196722 188521222287459262) (.w4 100592474149948930 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2003,18380831375298499870949673149865354791873168343614967004250158),(348,149915694021327166648098992),(317,1605842870233862035893243402989193319216676870),(2533,21468314412559041040161035431871741093591327965201),(2315,2631798304844616278914032730505333124094844972),(2226,21468314412559040492506260131060716535475207667729),(2537,8670897566128762626054),(573,17746826258084410228870),(2372,96684692788673545869410407684073040353724995689170767005060685841),(714,18038119075950762222589140657595429169209797480737534798695211047901651730058943103005136731656570157788423110668)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 286338754536608509 158119334936903946 124625333338186046 12314717137347858) (.w4 122794809357566374 233555169918392962 319132234417510830 124489651002086786)) (.seq (.w4 4300123636960814 115619103653859894 126743860285474786 245806933600829886) (.w4 44261950830874730 127724276684364418 188378981763156779 33716251600164078))) (.seq (.seq (.w4 62985783552968878 106611909560305390 126741768636408846 244820328012127162) (.w4 245802535512776370 249884416576789122 127725178679788738 63264461624413602)) (.seq (.w4 92396856263641758 15697055490319226 171076328011792826 125468246133772950) (.w4 252412816476146474 244960653181393934 147852499223124774 44261950830877514)))) (.seq (.seq (.seq (.w4 164035450623171202 299105417073990590 324794564490363966 119002422044986057) (.w4 180781158818974122 14147968193465398 273106205176430794 25131724115877834)) (.seq (.w4 153479056564093650 124625341668468706 324757494718073642 351845882200414) (.w4 238762456853578978 233562703343721262 276485846278150574 319694097765963134))) (.seq (.seq (.w4 174871335203579154 249887040588294054 352762313793282762 354169787357929378) (.w4 285065610192660375 184578227460449318 302661859352323962 105915141465379626)) (.seq (.w4 106752586920692622 101123770239617542 284926844363154806 242287362478643754) (.seq (.w4 325635111180639310 21999530369684845 32026495502188550 8806969245008338) (.w4 6262841854592134 154882085074305210 92114930364254122 71715047065588722)))))) (.seq (.seq (.seq (.seq (.w4 128148675186068338 168819885291938914 71989636977435923 211778639434878) (.w4 252976110163001514 98871846124463286 12174142019834666 214956685200842)) (.seq (.w4 117877737758852890 247212933821827950 257346488424145362 127867178837411126) (.w4 82829279677326610 112943868117853450 64107942543296366 106892027282524214))) (.seq (.seq (.w4 325599196763327446 254953723546373586 123219418578747510 310512021381649794) (.w4 62983107777600630 254808660893828846 115619103653862478 329966740416694002)) (.seq (.w4 333901188035978278 254390786505903522 58169704682953806 46515507532859002) (.seq (.w4 257766600501822814 238342877275819414 285037896045894310 298293684247660198) (.w4 35932348183543894 6548152454414358 193728913208844102 494137323526626))))) (.seq (.seq (.seq (.w4 192882516701814602 289005388256052830 240032513283658738 302978518830226094) (.w4 300835428763893925 258016048973676662 302942595574467022 92403208468500786)) (.seq (.w4 46514751644046122 103523274099987582 249458368707894090 96764138038041526) (.w4 115478581742471686 105913414724421350 25694888927502802 254953736358658166))) (.seq (.seq (.w4 62701753076354010 149823751804750650 124201268621188150 172614974081671674) (.w4 33145106584376446 296472115602984454 330663203487425630 105908849338294690)) (.seq (.w4 90286356610359762 337421214384457462 127727965959692922 254953736430623278) (.seq (.w4 176837437953872034 193732770077934658 43839922252126690 235109999687828162) (.w4 4155477779356830 235144775829881562 309449737348123477 123356501213516585))))))) (.seq (.seq (.seq (.seq (.seq (.w4 24840186028039442 71715193042705714 25684718545996658 233137561715541058) (.w4 330809356096998138 71989637135673114 33143680827065330 327575551501078022)) (.seq (.w4 102394513873109434 106610552316037634 302940461118332022 123221583309904822) (.w4 254953736413580846 38356362227161570 33708104076665251 129130367374138526))) (.seq (.seq (.w4 62559727081299062 192467760550321154 354174584936014886 176844434688646218) (.w4 28474094832521378 240457328386048950 274197359944735666 302976426986373382)) (.seq (.w4 333620825416081757 112803427016313518 100840323872393918 333627387219118906) (.w4 85642195824085374 90707207563708538 71990796642617854 83952757463655034)))) (.seq (.seq (.seq (.w4 86911031982623254 6690513391919522 40743771646266814 70392366957358) (.w4 262123750309036210 4156328118656930 249467198943858994 292354939763627394)) (.seq (.w4 184579936922700378 58336532118605986 31182237835657634 79876391182205190) (.w4 279997437339569238 248762790112201466 106893929965101690 62982059945429814))) (.seq (.seq (.w4 78463501310822118 78886130408294258 112663793359981622 49052166665865934) (.w4 125468246133777314 124486068874583314 255234773307563938 255094478214208586)) (.seq (.w4 176836780959537634 89270743994017578 6690663713802578 278459997997831214) (.seq (.w4 34270821815753682 70392366957358 324470457650446514 95071061906751514) (.w4 358114130758012398 90286356606952354 63404151970663118 329966740236207866)))))) (.seq (.seq (.seq (.seq (.w4 238346128717847826 149822836924423242 124633811438862454 2887414315550822) (.w4 269696203991093694 85506173956589714 76774419544744010 62981930946857346)) (.seq (.w4 90004383403673318 86909236849613878 298577766304352183 89300348101272738) (.w4 83952684270029294 123778825128186866 356423322196319390 249184968219499826))) (.seq (.seq (.w4 8803740471467754 28641124745282694 774071231906482 5840805488558082) (.w4 192459299193159826 154886482873097490 325599982573652050 124487705216221302)) (.seq (.w4 354173395166897962 356565700494957098 359795679027045415 143630477437897246) (.seq (.w4 66079693509829174 71003967751653430 338407888514910174 255229584894109683) (.w4 154924167138450510 73538591213815861 241583679332486078 105877767591500506))))) (.seq (.seq (.seq (.w4 104782322396241602 97321869484427978 82405259132996746 127306406347482378) (.w4 254812977315650834 338407888627244110 9500379640013315 36389988872553390)) (.seq (.w4 5981345402782566 154882084828676262 240457332627679218 274933137337319486) (.w4 112662264322131798 333620730952092186 19633461730021362 15551769738546662))) (.seq (.seq (.w4 2191500955422646 106612265997084659 254812676821818370 1444461089856574) (.w4 14144154100631162 146438368107364910 105908849338294870 154884803637739966)) (.seq (.w4 97181415463126782 143625576941292682 125468237819348338 122795359420360690) (.seq (.w4 254953736430620114 60876829207658558 333340626054489826 241578155851188266) (.w4 91132121588374234 127305640733413442 285318302 0))))))))
def a2 : List (Nat × Nat) := [(2307,23928416398629790330209838393458802693),(2533,2620643849189335997620393082404872623556657169),(2226,15713016034063677786122238086018611503121351933959),(2372,1230589779231360881620149223520),(2164,192330786110563967957062631915994599733549996607528974),(2119,1605807476214836303677516627325863990428573703),(2001,18635751718838249148111280396857068923063868989452),(2106,15895436148843636741122921846776647194557278240785),(1670,192330786110563972775554733449003592336669479559897095),(2198,9614493572583621252996157077143642),(1291,767585090751778723511486636039),(2152,1196781023065279063239420863938567),(2313,175868431667683664200999202257892638874851461170724881),(1100,15053448475642891755544),(1860,5192853998050842566341138196881504),(442,633893310272047240520494301280),(2556,3673304921813340090505130604895843553631626273039641766718099132823784178620242706443),(744,3322638922852582264371476409353273336402036835027912179724),(2176,145079400293900164751319133)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 36390388453409793 70375209239582 15692386723365034 4294656010162482) (.w4 306351390783898682 1197013882175529 33143968436265858 46515645004678355)) (.seq (.w4 2191758458686370 150696145296622558 89441927397968385 121952596422233026) (.w4 319404857491394086 143623347783010842 5844426157916162 15551769735273930))) (.seq (.seq (.w4 43421984211406774 242002700423464290 38069621834062922 348396715430057346) (.w4 150701780492032962 36945431134405673 33708121002411670 62280279343307934)) (.seq (.w4 240179504102581410 193726314513767086 238628041840329694 51159916672031202) (.w4 48203717246125098 122801324987843786 329960942092357002 240316591063502862)))) (.seq (.seq (.seq (.w4 34838440425881722 233138931810510510 66084641312647155 109989785329142022) (.w4 146441739958552870 30157605734646302 274940882038358958 109987289971230562)) (.seq (.w4 320956225208912590 1200097637761074 141511821706993098 257307912145803950) (.w4 66543004289276786 170367533583507669 19633799981008738 170366575828205838))) (.seq (.seq (.w4 5840607915475814 125470372207329426 320959433859736002 90286356617694014) (.w4 63404151970663118 329966740236207866 254812560842756282 75650203421973566)) (.seq (.w4 6686019753445458 265790866405527118 103797147066109474 93382048764331750) (.seq (.w4 319407619155365110 12174795702338586 215489269269534 5985812186333186) (.w4 5138243572269222 141512328417968386 241864759074951058 348401564774629498)))))) (.seq (.seq (.seq (.seq (.w4 268285118408235970 19078246910722438 4297374770595170 126172577850626499) (.w4 280562904059416098 257764599102644454 173038221583524726 9085756629519846)) (.seq (.w4 4299827275043266 233139279650423866 319373427786842174 90996124715681134) (.w4 173185345802799710 185109863867417658 296890613088191786 299568787279253026))) (.seq (.seq (.w4 58196061845265566 211147057333278 5137096571682818 2182592862165734) (.w4 93247508032758210 78744941952567782 169101373160622618 25685366889845898)) (.seq (.w4 255094486843723246 90293168553010862 84374016259983522 304065269943437450) (.w4 106751302679071550 254390708989396726 296928030903833986 1197211443986481)))) (.seq (.seq (.seq (.w4 33143968436257626 106756976548711934 329966740236207862 240457332652052370) (.w4 4300273965014090 34832595120358458 233138931810510510 74945008279686614)) (.seq (.w4 174554269097469938 169667230585522018 333622045198191234 19388897681941410) (.w4 127448543979045265 127298344659129270 36381252816274434 70375200195138))) (.seq (.seq (.w4 268316199796149734 254812504900305042 174585131332213838 75930720655803403) (.w4 78745092276554210 25971244339628570 174585964670681822 254953551645052462)) (.seq (.w4 48203716279508042 127306963519636682 299568787279254454 37084699730189470) (.seq (.w4 5840788302921734 177580308513102566 26951604879688469 173740633414631758) (.w4 169666887040830938 295622923277767290 177404932144169106 274938275140010534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 77760037220846398 90285119661476998 63263423104223498 62841223491815142) (.w4 9079477169620738 152353113898032130 75226474736324622 34843508567902310)) (.seq (.w4 38075402947067966 233141586100289658 238631220057024298 255238316655975078) (.w4 255094478214208586 30469668404896807 326441181942710894 290985608580760494))) (.seq (.seq (.w4 90294057670874446 310547565334300406 254108873400978898 333623471084473838) (.w4 193729703353328914 13828389342747586 16818609067075090 7678961558430270)) (.seq (.w4 10062921566454190 211121265508354 60026379233330850 309419234413190322) (.w4 124486103149905910 240175784740198954 327711001883253422 98875715759446450)))) (.seq (.seq (.seq (.w4 79026296646838259 211778703135850 252976110168244394 66922709715063218) (.w4 62981982458153822 256356588576507630 250872233095924474 254953723546373586)) (.seq (.w4 125471381440500622 82829151136191262 149115116582405490 193732207319654306) (.w4 105880756950604738 101123774534585306 254953736483177314 258430144040997006))) (.seq (.seq (.w4 240169552568583370 326446214681565870 302659634641439326 257764101078453490) (.w4 63264582767677626 256356588576638702 5981349718066018 231172305001316502)) (.seq (.w4 242287362547193218 4300123568282702 172193813915702574 149115116582413578) (.seq (.w4 62286407409442722 149120064188131314 89159975805036531 79026296674256666) (.w4 98871845984741242 103099007622679794 286193567407965027 159385680164888546)))))) (.seq (.seq (.seq (.seq (.w4 98871644185625442 100981190441109350 62981982458153474 105908213524661998) (.w4 42582665891483174 121950118173671770 5989209487769606 315463241350054054)) (.seq (.w4 123225672066865578 235387347222466002 254953723546376750 25684722854203534) (.w4 359801228033590334 233664065581815086 315463086806205382 257762026385770154))) (.seq (.seq (.w4 329960942092357002 25685757753626858 235392144770667838 149118702792809066) (.w4 359836395184657294 66504319551479705 257766321579429110 12174465045439678)) (.seq (.w4 5981345402783394 94651216073261222 49057196028660366 74947576670129622) (.seq (.w4 250026060301149282 276729736959560198 127438210431389218 8805668983735322) (.w4 35537347544941702 70375187349518 5840788308951218 25685757753630518))))) (.seq (.seq (.seq (.w4 127722528557045054 124623177154763306 74947576669737258 193732211805064622) (.w4 252945101500128194 66645057084531774 112521664472098058 64107942516952018)) (.seq (.w4 121106513605625598 93523726879231330 111115431883379754 150670358529114314) (.w4 59743736007164154 70375187349518 5840788308951218 254812414705999670))) (.seq (.seq (.w4 4297868783852606 193732211805065514 88990291252943810 181627340180359514) (.w4 330382076406989686 59743070249354002 79876391014565546 304071888488696918)) (.seq (.w4 179371962675436446 90707357854795518 75931231558108966 97323407129255050) (.seq (.w4 320953339147260702 295341448300659402 255234773307559378 255094478214208586) (.w4 154602439619313786 231312063058085978 78041276083149234 78077207888333562))))))))
def a3 : List (Nat × Nat) := [(2176,15018958383870010577533147730798474423850887859746885400947680766884716555),(308,130217057109514609805590638409385096871111433253904388),(472,5531186471000677822580612972353102653949165626),(1230,3724635543485004903493899235665497248139165707),(258,6774834877303407595528180889542670),(2313,21468314412559041040161035431871660018352674832401),(1070,14093884492693994070047),(216,90060267873969084448832371251108528262),(2556,11802330662679876215912387582526636878589982234373074362556433),(1082,1846853031392607499480651287722223085084572077975584524109021993639948),(554,37321984912347091248592090637851148803505362697302379201281171032430966379189619180162704529963450374)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 311527079835011241 250027430250090930 284928420662023470 127298352218214542) (.w4 36944005424160442 40743771606558610 35537347544941754 70375187349518)) (.seq (.w4 5840788308951218 25685757753630518 193732211641750846 235387347071870050) (.w4 4297868766026282 311524726278524374 238631391660151218 357513055348136898))) (.seq (.seq (.w4 59747661809388438 923372876922882 320962770855465650 75228905617952214) (.w4 238622698724991638 13582294315015106 231310748975572882 279862351997114790)) (.seq (.w4 33989346839044326 257761794436563290 70375187349518 5981542976917690) (.w4 48484221798514854 358112378152092734 97323231043066782 252273857048938230)))) (.seq (.seq (.seq (.w4 159394712614413474 75648695720808746 250020279394831830 325602001277096846) (.w4 352766290837838926 235675732655153058 325642245204023854 313075067907413221)) (.seq (.w4 135998480828802086 302665956925581178 337421360552808018 254953736430620206) (.w4 90290728914722470 122797369255463898 62701993524268526 325638714807880506))) (.seq (.seq (.w4 291116132743847229 9360320731349318 325599982573391530 125469998581489594) (.w4 122803472351956706 327714352069676602 44121209275095990 233137561715937010)) (.seq (.w4 44261950836638118 62701993735693634 319970560568003386 328171989574422062) (.seq (.w4 135575323169728425 15411775152130478 91268697150524074 93383354621559050) (.w4 127447732239279994 254105433021942722 250028572879035466 90286051802160050)))))) (.seq (.seq (.seq (.seq (.w4 310540354048429018 240876010337150326 129136869865069887 295479385486722398) (.w4 263398664229686210 254108645760765394 193732782967954506 44261950839003618)) (.seq (.w4 104923055558698306 127165797668554486 263432744784569222 290977168907510193) (.w4 139127569383231246 127441650469766070 14285295573339906 132093009834868926))) (.seq (.seq (.w4 124625341668462234 106759398762814782 40603038179330566 637426927993254) (.w4 249464806933594122 127157671537744834 319976921305782822 124489659543921762)) (.seq (.w4 354169787394369322 328172393253119894 89159915526758517 134060302500956270) (.w4 19073758755360538 334893235286770222 46523968658935510 138557085975519450)))) (.seq (.seq (.seq (.w4 122656468590202730 62280579997699466 254953736431673906 62137974162398290) (.w4 63263848293926626 344455004944271106 232860802380662442 288874327044987358)) (.seq (.w4 134619468810751518 62559727081300418 252273865638480702 130542715827983742) (.w4 134053039902859483 263435188812713454 19072650618670817 296748849057041894))) (.seq (.seq (.w4 133071403622409366 126174523527178227 273101454901841774 75932000290013514) (.w4 25547945217301642 138567037486564046 9085765267430718 248757524437991494)) (.seq (.w4 124625354553624658 24418089804308698 76916127626363298 118715329265469602) (.seq (.w4 70375511099910 62137531755334350 344465630915266294 61996789971879690) (.w4 329966740296369906 124486416708079302 232998018114592674 254813011807638910))))))) (.seq (.seq (.seq (.seq (.seq (.w4 308113608584797262 65938947361023242 333339487859050546 268179250581015070) (.w4 15836963913795090 71393088624862610 333620365883017934 295760302198427226)) (.seq (.w4 254953749200834142 130991711717104338 112527492778369589 90003520100042578) (.w4 333586977860297986 104220067998141578 129271332524335318 33145368698359374))) (.seq (.seq (.w4 130956664676484030 124486193286286922 1165081828724270 106863969278689822) (.w4 333621443919416462 254953736308330122 37930232762371723 295904527201406594)) (.seq (.w4 40050284428854466 37366294970566194 351863062069294 238762212040443122) (.w4 127729340353942918 249745783621753314 130991561400982462 232432027236762261)))) (.seq (.seq (.seq (.w4 24700784490912210 39909392313156962 62286807693594018 232854072288677406) (.w4 4722331806931422 112529802208323370 90002781354790530 23155244665603098)) (.seq (.w4 14154758478695942 129690903586999918 295770300878094894 1619621467203266) (.w4 633333741191590 44544770126708746 2473396512294122 193869839654257630))) (.seq (.seq (.w4 329966422575746658 232857289216167378 250027774010268126 104367758226325638) (.w4 250029968551513802 44409964215601254 127166789748981774 249886521125837274)) (.seq (.w4 90989506309492270 126315943928858814 313211991417750222 232437782776317282) (.seq (.w4 44411957075319250 90286790398640830 62982996009360286 63403456226461430) (.w4 343049524152436474 244253791812262914 124625354553370154 127730036022382218)))))) (.seq (.seq (.seq (.seq (.w4 233137557405112794 249746453645433930 634539664055230 238765029539259926) (.w4 130960195145376930 328133515224619966 354169787394369322 328171749007763350)) (.seq (.w4 328133631189002149 355577410352555926 302660188784501822 333629080382934750) (.w4 254105445907637182 352520218155498 193732280441701610 90290724618181570))) (.seq (.seq (.w4 62701993576303578 127166618202344250 124486206261371758 33715726399540858) (.w4 121952768262868826 15801780736953942 9781678508146894 124352422323356590)) (.seq (.w4 88034229331135954 31881188029172318 343790350141695166 93383157056348381) (.seq (.w4 294532229320344474 13866763739537201 302805693446423414 131388935962037310) (.w4 128848712064500150 131950275186721098 48488061539913398 337422013253750606))))) (.seq (.seq (.seq (.w4 254101679335869906 42861624198240998 16115449597985190 34130191693709942) (.w4 233561148379168786 249883467404350850 62702173951298238 62139073655802682)) (.seq (.w4 319126135637871410 136735165217443658 31881126731943546 117876908697259774) (.w4 337281537742538950 127300912981413722 276760702749314562 7107529050361610))) (.seq (.seq (.w4 74946722208878246 34132644190160986 14848180915211566 101119896120788726) (.w4 238770625881375970 231309189728634050 327713153955076522 130397180909391314)) (.seq (.w4 250027773905014466 89123057232576646 135884448126011994 135463760340258526) (.seq (.w4 354033477807047374 137853398534259914 122797678524305238 308007934011706782) (.w4 254809326512965354 337314488707652686 0 0))))))))
def a4 : List (Nat × Nat) := [(2533,319902813621745116897020639932103837351953),(2313,18943649122969459237354347417020129287),(918,180359078347944609166471154331716727397553154085175354),(2102,5395462649296739455124284870082571),(2331,2620643849189335997620393082404872623892267072),(242,11802330662679876126667206789834354423666975838939246284234768),(2396,557189024114063166291246330917026990673641223816875866843817536689525129608485794259692290059)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 254390709245249265 263258677471448698 125471557532320286 130397180943869194) (.w4 132934188085481262 301639744135299694 25262450044509498 7111376239428206)) (.seq (.w4 89161053693084058 124486455314549274 7111054961181611 19633320125603826) (.w4 263253558660760494 9081689148425570 74950304026267302 337281194107537498))) (.seq (.seq (.w4 17381825044619714 90286189015925154 112530254131822594 346849453518293970) (.w4 62841185019831974 252280750530823922 254390790567306402 250020292181957350)) (.seq (.w4 132930730544929726 328133656851189370 127727966172286418 37622108885034834) (.w4 37930597834620946 139261237268910266 4718427563433118 66502617678843750)))) (.seq (.seq (.seq (.w4 1759233665604734 134196096485368022 74946747981694322 272680170088342795) (.w4 61854871470277634 212259465528758 295759889762156566 4716133960066794)) (.seq (.w4 34840158594471298 48485222240550982 60307575015778027 37823344017212426) (.w4 126175313778379237 1204388589014502 70383777808738 46514841594299410))) (.seq (.seq (.w4 296331343879278114 37929906550541206 2463183382318966 75226474718629550) (.w4 132928458506309078 106752827428118978 62841202017241606 34842598153717490)) (.seq (.w4 4721820797703554 250027924338449486 137152674699874130 356568440686710630) (.seq (.w4 354209769308104530 41730097688413793 285637519478038022 82552263202509458) (.w4 128145200555559222 129130474746484098 57211363288065943 119137004872075818)))))) (.seq (.seq (.seq (.seq (.w4 351497441406290974 353047491028913226 353628496926082 127724255304549610) (.w4 318851549542813270 44833615528109167 353889519089033194 163332965671438622)) (.seq (.w4 287495333518316930 116744467563482141 237505092421357058 287459698263130390) (.w4 68053943860796106 352904970860037418 121530534312616014 318848805190180666))) (.seq (.seq (.w4 123645384800806806 235531963037588566 233137561715547054 24560476318007302) (.w4 40041166204633674 18507484418867218 163336096626835458 110974849004669446)) (.seq (.w4 62700640815877614 353043870331505466 16576329907506734 126317339755219429) (.w4 290982743681599474 298720423868835646 128144015107629466 249320221017447478)))) (.seq (.seq (.seq (.w4 112803852371565494 127165797668554486 147149739355744050 116744158335012334) (.w4 115340089660642366 57178125681368142 289007952120317370 119560346881299406)) (.seq (.w4 241445372659960294 71567089774038090 127726771902942078 242287362479689146) (.w4 182328978913300002 87477352449418086 15416263413146034 268184395951834038))) (.seq (.seq (.w4 119561313434665226 249467984997844274 90290213573696430 69175862186282022) (.w4 62139125235517402 68477045276347186 182328978913300006 62701753076358850)) (.seq (.w4 147144924867660602 316978554287103030 241162566259378738 125336201965414254) (.seq (.w4 325601743718385986 105908187774000834 124490565641765334 254812977468479966) (.w4 218221026286670 24560476290745574 335589891750822474 106752140202807842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 310540354048428966 284926943186980382 129128399001849942 290978607656143822) (.w4 83959173984233262 180505559137717494 33144698866570302 187677330035379718)) (.seq (.w4 178393650908299674 157837297210164390 75085732955367314 90286356528041430) (.w4 58477665518028534 351863142416806 44551028126196346 193732340467303658))) (.seq (.seq (.w4 124492309610440002 254108649957826466 163330345862110282 273806512353214935) (.w4 38493406071031094 48343337996327362 314767808736330122 273952807754990526)) (.seq (.w4 296748883518756054 125468053111775782 129131857623719670 62285806916011906) (.w4 254953736431668666 348395787814504346 38915021789011986 24418403374530562)))) (.seq (.seq (.seq (.w4 348254921433613266 232858869952482846 66790287100418526 147148742862636790) (.w4 233137557516651986 8092648295537475 187392994644132250 122234247580423378)) (.seq (.w4 129131462487772550 234686932570379475 75933318844973386 25553137864088714) (.w4 187538413638585838 77765247182245462 63263848273086182 62700589340100354))) (.seq (.seq (.w4 124486799073543922 251713814946452862 19075140715912186 306741184910663922) (.w4 25262961404191247 257064502455605783 127446104475769998 262968428752995030)) (.seq (.w4 124488035892790206 255094486796281642 187118267044141982 126178702503613655) (.seq (.w4 33151798255227966 14148002606026246 128989092836220046 187117661375370454) (.w4 251855458687459854 9085765267431166 74806650279755846 339114470878677078)))))) (.seq (.seq (.seq (.seq (.w4 14707812742005974 4433598150018542 111538151118407818 106752724316785798) (.w4 70375250397702 62700447349286574 63129579268548266 252275828438140642)) (.seq (.w4 147146028400452770 284933810626831442 232998018325483054 254953736411092350) (.w4 287316220333560355 168675535755609398 232996794109334310 307726093027351478))) (.seq (.seq (.w4 109147409288990282 181907109987295810 44833666823818314 193167358919646658) (.w4 270435109182182774 241442520924758638 125469994250996358 249037062510681870)) (.seq (.w4 76775798229370810 74101627059506442 63264471045703578 50877166887044862) (.seq (.w4 127305938116739770 101122975706712902 310547565240451074 44263282497231798) (.w4 319976921305779742 124489659543921762 127726776366735266 255234549926006202))))) (.seq (.seq (.seq (.w4 129128945758313526 122797201767992714 19069932065561511 274377953747862942) (.w4 33708103825687246 150241849541332970 232998026717897990 124067760362134867)) (.seq (.w4 273954018693022198 296745726509131682 53410622039721642 19070193833018626) (.w4 46935954514182270 344465630970708926 192745868125999802 232998018212762206))) (.seq (.seq (.w4 33716847594545170 53129306089095675 193167689630156714 55951443070878202) (.w4 21891789801194014 334855565135512990 172760543366808510 273953185686951282)) (.seq (.w4 348395654618226006 288870805384799806 48353989528558935 232575792799876030) (.seq (.w4 73539115421867350 125469994250735026 304072627282184078 101268790026904998) (.w4 74101545413969882 115312538 0 0))))))))
def a5 : List (Nat × Nat) := [(1870,5753804616194746517986802887643138654340210692),(2490,12856975703957290236399338207354418536660677255181970555772939),(268,4178490849883009232335611139317791),(2516,39050636428435683214968339835461894208),(1669,91278068808961764211408907),(1160,175868431667683664201364315346760142143726937486983232),(1769,866184971375002976949638613949581693295654149951180519124967272865823),(1876,57450689539275549805693945805632864885124092714648902010681672116335995641887),(126,275392216451319942872185374158639014964820260801495071),(879,231312718570274240087565321180393101185914998472573065994353618687589236052429124983054719374618935627555901160944463010649535801736119862128437053484138512)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62700447349018045 103092119390979834 264103966684548638 123646578797383118) (.w4 255234549926009306 129128945758444618 122797201767992714 273805365743879907)) (.seq (.w4 25262475826634358 142081605030186986 334998780813575518 232998018264663238) (.w4 42996958713259315 106476021085414671 89019208074201990 274658466447298086))) (.seq (.seq (.w4 333769581531432618 335031507659456770 146164254780491966 33708103821633290) (.w4 150241849541332910 329966422575747014 232857289216171938 351675579598445022)) (.seq (.w4 339116446707287949 62559727045642090 62005594823793666 121952768248322982) (.w4 123641781318913622 254813011807638910 97322074742425694 83115840144483234)))) (.seq (.seq (.seq (.w4 359066312983383482 319969765749884662 149680201130910330 277044976774385106) (.w4 150069721170774950 150247596314134210 274369647050826362 254812977496131298)) (.seq (.w4 124492103193402446 125477458986968335 68471543558383482 310543180172691190) (.w4 127723838534263970 165476038488300002 20908375432561157 237496266147693454))) (.seq (.seq (.w4 232853973395374762 204949606337419742 202597857242060498 195842402135905954) (.w4 196686784110073458 197671925054641742 199220003067729466 199644277117621782)) (.seq (.w4 199918085579279814 198095627805597990 195982950640195054 201471850128418314) (.seq (.w4 204708906851833462 86910829161977550 57495114461153962 33430649085172318) (.w4 206820037899518546 208227460029290242 211042282812544818 213012663486061462)))))) (.seq (.seq (.seq (.seq (.w4 215968249528522682 219064560174307338 222301621193873518 224834981886236862) (.w4 227931296827119886 229479473625897318 256219617889032578 214842890768030094)) (.seq (.w4 217658143098215346 166849934078843430 21040809844639026 23997255786505878) (.w4 44261950848041626 46796557055492622 87331096997561723 237355279528432638))) (.seq (.seq (.w4 206820037899523754 208227460029290242 211042282812544818 213012663486061462) (.w4 215968249528522682 219346035151017994 61156076077258818 221738654060058918)) (.seq (.w4 224412752240777394 226101696592943358 166845720624964902 203441234374628486) (.w4 127446967897236518 82690642649750218 68057426953309678 76774424011152822)))) (.seq (.seq (.seq (.w4 109426783849090258 96759112829963226 16115681531987394 195414455754883770) (.w4 62700447349017294 351863048313054 127300217347577898 101122962821679942)) (.seq (.w4 43988073878068174 194717502808589554 64537615570507370 327717006556075394) (.w4 123645389199842982 228354385466956098 245805133938890110 233139215226181010))) (.seq (.seq (.w4 254812977468479450 242286202838391886 333764002484525530 124489908693831214) (.w4 354170873825929002 90145085654540194 146157786583730782 57501990773263874)) (.seq (.w4 127445026503986114 41730093599365850 58058794648150034 143341903089696770) (.seq (.w4 149927841338691526 33426521567070642 142641286315835906 62138545584802474) (.w4 91130373731322366 249464428990500922 41736282654055338 51862329386934290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 25270674889180786 352593206513642 232998555088913642 333308788567642054) (.w4 62419857163880962 105915686767497274 143345467778079314 237111381458489514)) (.seq (.w4 88172596963119133 296184975691812346 333339487859051190 325600639718459998) (.w4 236933427949148754 288871990578709006 232994809887136694 143341902976323526))) (.seq (.seq (.w4 234961243274386991 235524481223042646 2603779043039706 128285687968924190) (.w4 113789190729828810 90003520121145730 146160312002749698 351354947182857730)) (.seq (.w4 21892970925720158 19077160570388482 46803510788030538 338407665314366158) (.w4 241583284090512646 333764002648630434 233135547372347298 254953354179189214)))) (.seq (.seq (.seq (.w4 163333455479900254 333804903458219858 165475982734722793 238761597873226981) (.w4 249464806877633990 150098389231771999 140079717475097278 271877019961722834)) (.seq (.w4 11618859351999385 12034053872622986 345862826457366534 34977640366670226) (.w4 193866025503234638 9360355127140702 232998018212761042 128846199366294206))) (.seq (.seq (.w4 333309849437143478 106611492903127554 105909403267172934 127438012619886570) (.w4 14144558067161622 24419004599314350 211241532457378 271702537014678918)) (.seq (.w4 48354058479010230 142079079503823806 62700717967483514 284926844131679862) (.seq (.w4 255234545667611106 165444698132257846 241015024678964782 295029252588116678) (.w4 355296451629484606 33435321965937078 124491480366255622 249324073708097070)))))) (.seq (.seq (.seq (.seq (.w4 157276993258170227 325604471075307786 70721041116237350 68471543405807534) (.w4 62700447290690238 101122962998363370 276066348329670018 124492378290333046)) (.seq (.w4 254109324365732322 75369973985778762 273525384492453422 68611568145998450) (.w4 106892027282523990 265752363201792982 62419827108947258 298575052097914846))) (.seq (.seq (.w4 126313246566449574 250452297215056514 9363378864066002 339116445470658478) (.w4 24815216219850606 19643533313638418 96907199059395502 143343642610566910)) (.seq (.w4 236932629180128254 103940551722991742 232994809771006502 142081845548356990) (.seq (.w4 339109053831942062 66359768328772634 32412532381386654 347269956558592534) (.w4 268597850874121730 265783217305751118 62982197242043950 32721914889444378))))) (.seq (.seq (.seq (.w4 4433306053574998 348260831252774918 103938520217364030 157277375298473510) (.w4 240876547229028270 165447103404124018 352762313693143970 232998018114592674)) (.seq (.w4 254813011807638910 354170873825926222 152208497763720103 166283590971491578) (.w4 125469994250736454 18515237046396878 72458314778238 43988082293932042))) (.seq (.seq (.w4 64531224463475946 337428129475794306 255234550053020282 161641409935252554) (.w4 176699659858939286 152172962377043362 173601313300742986 324330910095842282)) (.seq (.w4 285350332212780650 304207910120393362 101268790067798466 68471049484568426) (.seq (.w4 50596757062223614 252271950082672378 103099025938654782 284926839795813918) (.w4 75372039807900126 176981332389859334 122376651384622494 16880542))))))))
def a6 : List (Nat × Nat) := [(2380,2832368885889282676037903737738937329124630535),(2280,42540184482967072760085682351341027473),(440,105325048222918785867403614867779788926462403139377856126443429919),(1949,6110752675748670729906420911673238840797282400),(148,25976706520589077861506386577517812015578386958583695720924470581245498104552576186099829127071776776),(1683,103274274146554657833997112867142683263630574692163590),(1175,42539859949556621265665128083906887757),(2135,2312457168331232686441722699530247),(1931,1010224361651908709425066131480),(1930,120900256527658742906445960),(1117,5363612369407652020213166974255520604648177798),(2382,748655771332562261209980423087019856560262),(1798,50241438341177004184339654694190195315544081612812),(1769,175868431667683664200999202248825695227741742360428591),(128,866187028255699626211593830028713952140104620133602163776250165395502)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 337383497051210241 68020207978487886 66790287237258998 252273857048283034) (.w4 18093582792467334 193588188626881942 75372701290273250 16404774706581510)) (.seq (.w4 57357684124746330 54677478484289262 355578669708542230 319973790311058302) (.w4 41307129344101922 71951480848394 127724203764942050 174419634586977586))) (.seq (.seq (.w4 16406595974309118 126319053391200858 288863980467593566 166282770895016290) (.w4 82263585355666130 270576112896118254 90286356768162422 44263853496010650)) (.seq (.w4 335594453099941410 329968518608659334 18094562080658334 75372525093327346) (.w4 254109311501275682 284933810626829398 232857289427062318 285212505722165726)))) (.seq (.seq (.seq (.w4 189368052312114526 249321470814391714 285212505801989046 249605544164132190) (.w4 97468594335027699 91130270399531058 351464577510483834 41729767219596778)) (.seq (.w4 164177394956043562 336576918467714911 325600068623474134 64536021993586966) (.w4 123645389204426190 126735222811597278 100421959790695686 80715249758708626))) (.seq (.seq (.w4 284933458540696958 14848554512485918 319976921166577674 3909363137580462) (.w4 349951003987740253 32309860009837146 233136874311843930 22166530280069594)) (.seq (.w4 158260583449559050 254639981493028138 62990233120348946 309273579246126830) (.seq (.w4 115619022050003482 336581453766789850 182757565154926038 245808702925382946) (.w4 126741747080305486 100421959790695686 80715249758708626 284933458540696958)))))) (.seq (.seq (.seq (.seq (.w4 14848554512485918 123225912445829130 158260583417057850 3909363282673774) (.w4 97886602074856517 93382109084190438 116041991420582730 171209128360846687)) (.seq (.w4 247215390654399182 81420328819297846 253968599636313846 325600068653227698) (.w4 3873822443770954 100421959790695686 24559321162654610 127157671496581542))) (.seq (.seq (.w4 75368685556147522 357123840028381754 163331514173564238 127726772108207914) (.w4 233137557405116242 23996770738147875 123639947368802114 68187457226873942)) (.seq (.w4 339114372246996710 252273857048282986 24705337262411218 44409964204595666) (.w4 127166789748981774 233139279650432162 249886521110109114 33708120983906115)))) (.seq (.seq (.seq (.w4 75932828161114246 125469148292915894 272687596179231178 48493408483089958) (.w4 121677280494027830 233137557308378502 55804198739312774 24000743291027466)) (.seq (.w4 42151631745784270 493936493793838 232857796222846062 21577743055395294) (.w4 160655671923901334 112524610852430782 163755165351215738 288443378711470310))) (.seq (.seq (.w4 493936493796070 329962922271507566 250031046759880066 249886521110109114) (.w4 79876368478211630 304206153550995962 125468250522980882 48484788462100402)) (.seq (.w4 318567154173415982 163891990016631014 353605222412518058 44409964204726734) (.seq (.w4 76913052734390974 63262718723032938 77760711778567926 127158229900789650) (.w4 288451552170018534 232853947731611090 249887032174647774 254813011807638914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 250031046780328678 70414721057357958 335311328820266982 13863074363277518) (.w4 139724518396071378 37933247898525073 140818510787445786 109574367692392526)) (.seq (.w4 88878483471534850 147708441576278206 139685811957203886 42854859685040094) (.w4 1619621467203094 44543425802469798 193873176653923562 353610320619442106))) (.seq (.seq (.w4 232998018114588114 193732778668135806 254953736431671778 352758658676893606) (.w4 232438907765040963 67631649683610066 502929955947758 121950947104982890)) (.seq (.w4 62278247773709846 329966740235816478 255235061079416838 339250015861152842) (.w4 340518739645140410 233137565993078766 127300220704234434 105068989961674958)))) (.seq (.seq (.seq (.w4 333479400802290578 255233343177041210 75372319037791286 233139279650432426) (.w4 36918799295778234 146265823191434594 96908414687052334 335317242990235570)) (.seq (.w4 121953421102614818 42854859685045710 1619621467203094 44263299445227538) (.w4 193872936135760514 353605239763707858 284933810626822278 232860982884240942))) (.seq (.seq (.w4 249887032174647774 254813011807638914 353643108407256998 232573645205733985) (.w4 160514934547487178 310257856874486402 502929953719534 122373159570048874)) (.seq (.w4 62278247773709846 329966740235816478 232998018110791686 193732778668135806) (.seq (.w4 254813011807640514 347520942675532518 142782599312770358 46973437004162450) (.w4 29914835976785789 62981445591959078 348684851932630602 140527659877869250)))))) (.seq (.seq (.seq (.seq (.w4 343048935692633398 36521754089817202 44402688314114062 238771532119475442) (.w4 37935799038050434 241724090300568966 75375278182439634 254813003329905638)) (.seq (.w4 250031046723181654 193589399774895038 124489423280478686 123641781468342058) (.w4 33145367655720786 128848712039603534 55666532374085898 127437798184649118))) (.seq (.seq (.w4 121957582890926606 354313930748923474 127726883744194922 254953736347390854) (.w4 337422013244578334 62701808879078866 284926925967526714 354346941783676126)) (.seq (.w4 9369142642803849 127446147377729962 274370965689536082 286613430606693698) (.seq (.w4 50877794140226634 35537467844526706 18788456843116554 251857416978104850) (.w4 354312539199578214 82689092102066858 270571650403862818 127298971689094106))))) (.seq (.seq (.seq (.w4 310547565354879802 124489496196490402 175855264947707810 254812977300967558) (.w4 320927471651200078 103100966191074722 100988255472656834 92396065981925430)) (.seq (.w4 270573067729307550 75369467059045070 351317655100398646 82688877350158874) (.w4 68471543558383482 101123044390147382 75369467231413622 288304363505098707))) (.seq (.seq (.w4 103099596968496370 267585949286730490 101125131744249754 191200676460437458) (.w4 64528243689463090 148833667180465614 313457677354600542 78322579224469330)) (.seq (.w4 63263414438004658 68752352834291438 171915972373055382 25263158940081674) (.seq (.w4 33717453971197422 249605544247496838 352472956469670 164740873247336334) (.w4 333201605655105962 127448642763293614 90286356765674434 10848072042394))))))))
def a7 : List (Nat × Nat) := [(2052,23021349484421099037519436655682365437979982446688),(1148,3367818189081970848157236790391744052781465607),(1835,42373909237041041032059834821738856587),(2007,5039294012686241037585571918423834890817628957407772088519736326019655708508608872455),(2486,146051185362284570656870308417221393697360015759503310207119122458),(2376,23386869855401268671971144595797792862892782084230),(2391,42540468506034930980162113697454973062),(170,747768376687351727342301265951),(1021,6774834873071466246097478676242446),(1160,319902813621745116897020504824115351846976),(2517,1440714192221664566245549723429106987743700598822747570207),(2280,4888617849764827163856422370001041),(395,181106453535877620260226562101720604134071105485152303),(2036,555859704908994609194851500826287426052453911647759035452235167823019695491358732),(2048,42373909289040265374724291044750540939),(24,37552457975726260527931647670068383268665799796232493188547317956593279580716262160973828),(2004,694302557506315153020622064470456307128272781298514310908545731911687),(2525,20555619097408373314453509804090544001082374057717696815969248000499849757843152675845950883098053494090533814279)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 310546083807431481 75369467061145042 249324241192033366 33144256432220023) (.w4 191052126444133774 271696837387291502 62418998178809758 116608832484608990)) (.seq (.w4 25273226191768470 254953736431673250 24565720754618370 250312495749989938) (.w4 121953889273846734 187957215916266810 299562975184522798 62418998177500126))) (.seq (.seq (.w4 82269319081953182 191195599850902294 352593195900754 249605574430762894) (.w4 148838589311556526 254953354179184734 71036615070942 3488280214972022)) (.seq (.w4 107321743087437893 337138841879778614 148835260827510622 190634664143559754) (.w4 346425329781244866 352450465727582794 298437106368318322 62418998152334134)))) (.seq (.seq (.seq (.w4 267615153817323422 282083959286466654 175855290776617918 282117093915664211) (.w4 64529837401510678 75369467057348514 127729842744525422 3453980702478922)) (.seq (.w4 124488044678026538 115019412255483734 93241461693816254 127869365009063494) (.w4 90144455194905818 62981956684685038 79026296672290542 106611909556505554))) (.seq (.seq (.w4 256356352424742122 354598919094605110 245947456085762906 254103835333955118) (.w4 187962700564208714 175857309411247454 128708335180359519 129136874352616082)) (.seq (.w4 310540663466429178 100982483041061854 68611430450136830 78891619361425314) (.seq (.w4 48354148580264226 284926844251997118 75369467105975118 33848033994415182) (.w4 71556338615710 123642910898333302 233560985303981130 271703888861566338)))))) (.seq (.seq (.seq (.seq (.w4 102354747600472582 71990479019640558 310540285509307246 93382731638704954) (.w4 318287929709106274 255229735225983694 354486270621588554 100982410161365625)) (.seq (.w4 68330144451200766 354452610802064906 55666532435299722 71036614808962) (.w4 175855389648168566 254807522775732358 320957660057508942 171875764070323422))) (.seq (.seq (.w4 33716977498792562 191197708412585834 62561535277074166 3458138250479338) (.w4 254393823081338154 164735530312604746 186271432574963846 123646579009981906)) (.seq (.w4 186799568574293842 48910218111166026 186978126416118718 254812977463365074) (.w4 104535971473464398 16820850807477253 287887300776234498 246790708621943870)))) (.seq (.seq (.seq (.w4 82975536369831474 111114766336724090 255094473801665926 233560925304591506) (.w4 119142587420216814 116751412516300070 326442028191517770 278032610039896778)) (.seq (.w4 127726771902942078 271694397879291322 270571650564168778 119173293106863930) (.w4 153054877167853361 31877511706645450 11337814035467778 157705235555755198))) (.seq (.seq (.w4 231169079303015738 83671776248404398 100840306700520530 12317629140633530) (.w4 255235211423711862 127299147970973166 101121798890659642 101581768432231034)) (.seq (.w4 260303959892369393 326903208844137530 14144630835062289 33143977029737926) (.seq (.w4 4722336101895634 91840549562451138 326871598036880902 167128320949689574) (.w4 101547305569683742 281273106978899298 270576112914336666 24559320951357658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 90286356617691558 351863048308634 44263299485861622 233563338993371962) (.w4 193729033443148994 249883308523071282 147005286906010562 254812977468473478)) (.seq (.w4 354035929201874066 68050404842873382 60034887796197250 66780168019051190) (.w4 129128559299592198 68190562520737446 62139481669830386 104506387946609666))) (.seq (.seq (.w4 123641781468335570 163195088747439954 352768498218504274 242287362479690974) (.w4 353430207871390866 303503758911144842 116041767926828310 186834519966422074)) (.seq (.w4 33707640043408930 276768605241413126 12324612679999630 73124076257702) (.w4 44263282323423242 233563338993371962 42854851034814894 327718015741267486)))) (.seq (.seq (.seq (.w4 249883308523064786 185285389665115074 303540390663749766 124483337135128977) (.w4 351919296236322950 29634210423214622 33428965283661050 301677873913594530)) (.seq (.w4 121675897536061742 163195788602707542 301636527201259906 14152482262164610) (.w4 48484341768195538 61153924230193315 33435261801927686 245244043615994798))) (.seq (.seq (.w4 17381223720885390 33849000231764662 55812999079855730 249746299132772362) (.w4 296328483409824662 211555086308546 289718790634153638 250025128196771358)) (.seq (.w4 29661905459679618 273103413294601161 272261771611937930 330522895609955030) (.seq (.w4 186978796507697906 14707435068654474 66783629820625154 349662296261331462) (.w4 348124762452199174 77760711563878442 127158229900789650 288451552170018534)))))) (.seq (.seq (.seq (.seq (.w4 74806645984666034 255089886773315670 185281047538899686 327154262600519762) (.w4 127727966172286418 187962545860061010 52012812343087647 298154170998396018)) (.seq (.w4 42864566066947510 353680034964334 43980467275760874 250026060303243906) (.w4 339706592391011262 168541919114629921 241304789867894102 48492880218883982))) (.seq (.seq (.w4 94790527447271726 355999417541266846 274369286431383082 68471543405808550) (.w4 101121236208910346 42861692991642242 319128166986619422 123641682643066534)) (.seq (.w4 255229735320230846 356038441737460790 346012794084206289 149393614892500486) (.seq (.w4 249748850326704102 141936057194191806 21859862089633946 322640762973650946) (.w4 265785986538635982 104219316578230478 105103499999910966 335315413591328653))))) (.seq (.seq (.seq (.w4 62982119897368430 33716994511145898 42864634893766810 255229735202524702) (.w4 124492103360126026 60879522133419910 143204953532866114 338404770398012618)) (.seq (.w4 148975195007427846 250027774010265538 346011431313836126 172062250392028526) (.w4 249743704819307846 353995000446524350 7529904473835178 250030771990495238))) (.seq (.seq (.w4 51404598746087558 46655240014331926 165019616655380942 4715734511587926) (.w4 50744640397870434 168543765950562310 165302049325126434 82688306008101462)) (.seq (.w4 66790287011286510 280562096693513766 106471850687270302 62279484719040402) (.seq (.w4 288451552170018534 255229735202522974 320959605573360714 339678769667313106) (.w4 143200504250795871 9079490309069850 141939673455201194 3631620599915682))))))))
def a8 : List (Nat × Nat) := [(2525,4908900257857026321775564329984140),(793,6110748589203006325787561096197305654605578298),(1335,319902813621745116897020504824115418955840),(594,3367801854200083913145272153813062403792117791),(226,86442881931250919450861594),(2088,1739067961617720915521380800157891704600867564569998218185797424734212),(1159,319902813621745122337629631130394660765760),(2529,12756554350373101221579495883711311674628716558054366789361695),(2292,12606722918280929943659869721767584569501941874699),(746,50427159012528071778711411493694061729428632920160),(2413,856077871007796799137212254488018807156362041160676813514205909344287),(53,2832431498010990193006293270014103067178582047),(1173,856081985924164539047825575403629749331294027734114845539520244736031),(471,856077871007796799137212254488018807399827711105153148807347347775519),(25,32810880400576036254792574528957099287089190364135474984645811261116176415432960284362704766155997188)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 254810022297665637 3627789460642902 339116446707287949 62559894543992682) (.w4 244258713811093222 339678769397563494 123646578797389702 242287362479687774)) (.seq (.w4 326446210577833022 259143267590017818 96057177731703690 126172135727240126) (.w4 326449389698880130 110735585096041774 110695654587049461 339671270322930190))) (.seq (.seq (.w4 238762499762356854 170049449489799662 48487442884659530 68053943860929974) (.w4 123639853093817214 319125976439261278 352520201109926 44543434398958826)) (.seq (.w4 250026060303243906 339709010457598910 330949811034328165 111643391863624110) (.w4 15421218747419230 9367489145937350 341926918573597578 12315279716713114)))) (.seq (.seq (.seq (.w4 633552814538762 193732280441701618 337669215460204198 337564357107321266) (.w4 126312907294837862 96767024312949846 68477045236501998 260262209565558518)) (.seq (.w4 23578324784974154 288867072886246502 125469981354173878 7670758155553730) (.w4 14848554512482934 90286356614548562 633320935196570 44544757300133898))) (.seq (.seq (.w4 238764235047372010 231449927387784566 319128167173522626 249742570993688230) (.w4 4717006047747006 320959622764895318 327886885413522898 1196936574205989)) (.seq (.w4 272372591334721078 146015150641971894 249883261097943366 68020538472075202) (.seq (.w4 62982119897900454 110728992332515390 87332166394257389 90003520121146026) (.w4 146019583033156866 267756926360292830 24419502819181218 123366740087472622)))))) (.seq (.seq (.seq (.seq (.w4 124482890697477194 4722336102026798 46655248381579202 86915808048090187) (.w4 296184975805845458 90003520121145306 146019570219427074 284792269981156238)) (.seq (.w4 351845889016334 233561148378907874 110695951124208050 143204953532859694) (.w4 249883308568290706 254813011660708802 110729550551653438 126173080392632809))) (.seq (.seq (.w4 351781076751551070 352055104148410422 4722335985243526 141093663776119514) (.w4 15419199956553702 71142811347911006 238761434668795114 231168452391672858)) (.seq (.w4 254813011823234514 90463326477294654 142499389249233117 14988557565239282) (.seq (.w4 33144277895938450 116040883192668574 309278741720928310 104219591308811630) (.w4 335308988070693570 193865961084881186 105908844903991818 110694834348826426))))) (.seq (.seq (.seq (.w4 62286408286799202 320962706427683942 254812616690441294 245806718689811542) (.w4 75372555175792174 352758658773881374 100425974692418782 188492687550123426)) (.seq (.w4 188662543886786842 268175505266609227 126744637597352842 188659631888081810) (.w4 127160832596582306 16114895575652894 15802089887563786 9781687334666446))) (.seq (.seq (.w4 141097215658754990 123641682534532906 14849112843421790 238762499762356682) (.w4 249887040764713454 327853719392686646 80716847551811102 141133211747293878)) (.seq (.w4 97182751230725341 125472919123856538 188526823051173082 60872882897748770) (.seq (.w4 317159817957674498 237216139819295766 272830150464576070 320393576222101010) (.w4 31880419354018230 249747368423523262 127160832596581314 14854859545188894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44261950881202874 27515538331205850 238762491172160962 48489070755518958) (.w4 336579275096424714 164040295158060270 258044106987578719 178533340228552974)) (.seq (.w4 182617046620247278 82263469333095714 15415438950208254 236660006154210818) (.w4 121958811270972442 141094157480691138 12324535532586338 43980475848524838))) (.seq (.seq (.w4 231168452344218858 193727616003278018 245947456286303086 75372555256401454) (.w4 141129028464214150 67627625287714717 123640948056728906 7256163730294878)) (.seq (.w4 91129767946158986 307024051698340934 97744666075276154 106610560895223778) (.w4 249883209771720310 244958604271224926 284931482866490150 188660095672848490)))) (.seq (.seq (.seq (.w4 7248462851444174 345025196195126726 123641678214794770 42861688411850846) (.w4 44261950840177062 188660095672847434 104928252462271195 319546634180168666)) (.seq (.w4 158118853812224438 33708121065327322 244955898553373938 147853426936060710) (.w4 188695138279948710 87335572288115945 93241367116189178 341079856555562054))) (.seq (.seq (.w4 319548296351126166 68612487019693954 107314256927722190 123647656817789922) (.w4 167443906524678238 14152301646643649 120685030168169938 87330173759857066)) (.seq (.w4 32023527580830894 25263803206671942 67351045424517886 72553140991494822) (.seq (.w4 294356088347888334 124346083000651034 298437462657376431 32020289070113366) (.w4 180780866552668334 126312907294839878 126735235913941442 123641682534535830)))))) (.seq (.seq (.seq (.seq (.w4 231449854088513630 244820328022481714 100421938210473154 245802535541087922) (.w4 310264139430464906 62982042590060406 320251408289826542 117982974120893446)) (.seq (.w4 306004238414580962 352341874976950878 118439016909972722 70863230272604674) (.w4 276764121303294842 126735235913294870 167412067803145102 188101410635713930))) (.seq (.seq (.w4 22166388508920614 24560244360151498 633320858911782 44263299485859850) (.w4 244679594823713986 233562703343983398 252700068327004586 252420453049113610)) (.seq (.w4 147849037493379966 124482452663243318 127726772108207914 75370661175824930) (.seq (.w4 21156673148752414 176419761013851010 21221345617586042 325034189440226137) (.w4 21185766122651914 299283648548382686 82683951023854194 351845985224994))))) (.seq (.seq (.seq (.w4 106750735725698570 62705837538085382 42861619903535598 319128166962368034) (.w4 329968518608659554 250027773896630178 255232363741644894 174876124118326346)) (.seq (.w4 44826428732968402 125469994205516402 339116446510551758 62700632018847594) (.w4 50741252752872338 122374989247219430 288441488946957706 319273615993674754))) (.seq (.seq (.w4 320957213070659102 255235211396324414 356000813425955310 163331591317162078) (.w4 127727966172286418 24669230547406266 150660200747566510 19077795936142702)) (.seq (.w4 273528524973220390 123639960425793410 193732928997097606 238626104702740178) (.seq (.w4 43840188433013698 163224899912271542 1759568644735329 14401273653298070) (.w4 93664653401850058 324614867499688442 247831946 0))))))))
def a9 : List (Nat × Nat) := [(1208,6110751314453252346009735985255296789021524026),(2413,187853812619318295316600742158544587030539),(2129,1250660798358098698497527244451994763155711870114577244171),(2329,43847747838165700422752186895864118523548253864032),(786,2176336001464856335287929927510995960322597556115693092869),(713,596755108872088865244930179168),(112,3211696618202674545755686036550324012596723726),(2275,1569456540574449501715113765728892593071463881250176032864),(1339,5664737771944597174422460304622926297500844104),(1160,39050636428435683214968323342787477568),(1335,197480636031739284163807658684746902971469567402538469905299529759),(1159,38387637879711640727052314),(2529,14251179885551473148918141983282899697583108751371),(1890,6708808447302785729054004936681495240839543848361292628925870572994300696168323186699)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 245235517999881609 36671197424975886 46514841680806918 170935766373574370) (.w4 296328513405265798 2467886300859286 74806654574854402 339112714237053014)) (.seq (.w4 66220246066072710 62559727045642758 349672359604585438 4722336086431106) (.w4 187256895603414198 284926844378620998 326764545925647918 57359226016826993))) (.seq (.seq (.w4 184578227472237082 235673276146062702 273704996696431270 21850460519470205) (.w4 18937204710770342 288863791515501486 274369161880211902 125469981560869674)) (.seq (.w4 68471543405813258 101123770413418230 329968518608655746 75372117202374098) (.w4 254812977468477602 190776780254944334 308288438281608803 60872191561370602)))) (.seq (.seq (.seq (.w4 775905224756822 172615300659348166 71713359084070774 240316590908835626) (.w4 254953736333494366 103098076497904574 25272698062414395 497849005703870)) (.seq (.w4 60026379426267142 68476396834331574 129128559268267674 308293167029225202) (.w4 240316590950653858 33714391754016862 320957715802162526 57887937624872186))) (.seq (.seq (.w4 42152297249310326 122373060928407210 240316590951960150 333201893404417182) (.w4 181768099117206106 60588367302297242 211129855312498 24981657993412698)) (.seq (.w4 82269087250842294 249606192925838830 240316590908840878 33713743311739990) (.seq (.w4 68611426336310622 106892027282524674 159815585146538966 257761738612482838) (.w4 254953736264158766 188949872969193954 90851530479734226 184581036366694886)))))) (.seq (.seq (.seq (.seq (.w4 262546435479636578 493455255868462 57352298233397250 46795311694676886) (.w4 172619681399638894 125469981354167126 102388616827051562 159809322904128002)) (.seq (.w4 98876883909413854 116602909864170882 273673690569575318 254955755045721438) (.w4 190774237696040010 240034982723654906 150348644907686574 349672359402082294))) (.seq (.seq (.w4 250027430397416834 191905927141429411 64531297679124342 123641678138510794) (.w4 230462187769895470 290978491983107423 337421214324299102 233700438729368186)) (.seq (.w4 15129776206450830 10063402611442730 60446757691523090 43140637999302322) (.w4 284926844313994174 4717006036474402 71499573599286 36103054889783458)))) (.seq (.seq (.seq (.w4 261845350641372098 146440554321741550 2604414524785874 75375102254452722) (.w4 34840308938506374 48485222454339282 233137561790386354 333516462227528642)) (.seq (.w4 15415223919247761 497308108784042 62981170714053314 143630331504822562) (.w4 350506991776632358 333482278415698882 193735823874658482 75372207350815202))) (.seq (.seq (.w4 254813011594910658 124492103360650302 24246622729086762 18929911611197094) (.w4 183879384755021234 183841504517491582 339572151305310946 22456036791746917)) (.seq (.w4 339539290281411454 172195476099637266 90291355971422498 101123770239616922) (.seq (.w4 310547565285283202 150382557003719842 250022448283587934 326731874067480710) (.w4 352762313791050274 234686928039351647 122375633468462458 349664190374284886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 240035068724188546 267723791963069102 343334357752939214 64530326711510902) (.w4 75372121347132878 16823267773225758 270570666855961642 62982777029469978)) (.seq (.w4 71990478831027950 125191852251226674 262968716695381182 254953736264155854) (.w4 94513887520457662 287741606808982194 260301971313855002 230464919417853034))) (.seq (.seq (.w4 31737228287120158 191901176864637190 106897958856891510 81278650545801394) (.w4 68611430450136830 64677133037537186 71992480262850754 240457332571836850)) (.seq (.w4 254953736431667294 230458666053999698 46655768081368875 273528563626871666) (.w4 66790287011684978 62704407313975130 62278247830457750 191339747272367106)))) (.seq (.seq (.seq (.w4 37507002370823546 22026454201860798 30752917183988294 60446757691523090) (.w4 43140637999302322 235387222668412270 240316586655029806 255233256964950110)) (.seq (.w4 326731874126732362 352762313791050274 58728621701798686 32299942973210646) (.w4 102955329216251182 82264178102832674 68617782900887022 159387110439062366))) (.seq (.seq (.w4 288303998433171938 256362885079436026 121952218486736618 192465969421819038) (.w4 255235211408122786 240316586653060562 326727901277915230 190815615503110690)) (.seq (.w4 313075067907413221 37508101923447491 43137511241090718 4577909117623454) (.seq (.w4 349672359427638238 250027262711895426 177405000832979854 75374479467943214) (.w4 238627741091963974 352762313791050274 344882890270154658 163366719822957970)))))) (.seq (.seq (.seq (.seq (.w4 124482783052890513 106612266031817799 103373671898745606 48911261817311614) (.w4 126600760440193982 42861744246430650 100136073732358566 157565481912017603)) (.seq (.w4 127166321860617342 352768253440891422 240881065633192362 284930550854785866) (.w4 44261950863645422 250026060303243906 127727695433505726 185565730711736098))) (.seq (.seq (.w4 41352445715096690 116744901504075545 67069958335039334 62137557534182158) (.w4 78885352998636238 170506905369382014 353747505967860850 328273582503955926)) (.seq (.w4 185565434368041666 123219470080615502 127167086068959990 245805374519321454) (.seq (.w4 242569756570753718 250026060303243906 354173279110110142 261675730572091046) (.w4 52287780143965390 258465370424411838 237220280383775542 126599033964537422))))) (.seq (.seq (.seq (.w4 235242855899925934 319126135628170434 14856500407114422 60166468144530106) (.w4 494194010685450 193732280441701614 127727695493536706 185427321047942078)) (.seq (.w4 110132759672363746 317155870697923530 284926839793719902 14857543899745822) (.w4 238762499762356682 249887040764713454 186129226289845398 344882889978780386))) (.seq (.seq (.w4 122130635734846862 166986969193973701 71434409560572382 107314256959440798) (.w4 185847579531742174 15421219805142602 157555903858810310 235242855899923606)) (.seq (.w4 255798178601174210 353679842279846 44543434398958826 250026060303243906) (.seq (.w4 64813511327554494 185427321047942078 123640943993101026 31877326874518735) (.w4 186135445261453390 331542348944319342 0 0))))))))
def a10 : List (Nat × Nat) := [(2190,104501693238266173144765009437543457490300328106902841816277835780),(1901,2865991522284692782874945707093678037496479773),(2516,4766923392143027736202186699898944),(1160,2176336001465034767110313282034686446412259633887470682174),(2321,708130115585585122664316542990),(2224,21468314412557046650512582758173779103259162050607),(867,2176336001465123970091107404527252589285350227333494603838),(2355,14439309432477234319971872316668941379774520352767038085441064730108485663)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 233561148646425833 185429266855433602 331546236132989666 185984876506972481) (.w4 127300208722645742 328561362754406698 127163671789641634 250026060301146538)) (.seq (.w4 328272169514636438 82585110956543026 99293925239884561 126176834228396338) (.w4 9367991794336074 82546340183609726 98731211577166898 250026060301146538))) (.seq (.seq (.w4 64812673777341590 278034267740735787 170512158032334338 83818020097035826) (.w4 62982283137058718 292948335548892910 98734737688300410 128143461073358266)) (.seq (.w4 68331669182128263 170507296415090926 44826631699997919 124905038507483118) (.w4 332070823203505078 79027469255771258 170511410698849794 352344636492158006)))) (.seq (.seq (.seq (.w4 185849529211626738 249742613832338814 231309116814852230 20618417901077178) (.w4 634557836886026 43980467308266738 17382434874525150 233561148378775558)) (.seq (.w4 276064209356264834 157555903874272850 57108133880208098 350094636376851101) (.w4 79027662489719034 170511410698849794 352344636492158006 231302206032520434))) (.seq (.seq (.w4 9360522611065530 22175094443544958 12317049444702642 233561148378906634) (.w4 331514951591205822 313074316068587314 250026060355935322 300130096522926922)) (.seq (.w4 240594634323463710 242144507600116414 99255460809746258 11335043708030010) (.seq (.w4 294637185367739150 98731211677173334 127165479962352042 100279233602591834) (.w4 313080659718768434 238762499762356574 255517334920174062 240879841509974070)))))) (.seq (.seq (.seq (.seq (.w4 284930550854785866 242144507631966958 82588486957862446 99293551582841613) (.w4 127300419142492494 9367377370485926 82546340183609726 313073603070993614)) (.seq (.w4 238762499762356574 231168383619899446 249887040881497474 245806718902408342) (.w4 242568450790595406 276063934469574158 99546144197642998 109854085871765230))) (.seq (.seq (.w4 242144610528332574 285214176621071886 238902348240061850 300967138175949450) (.w4 262975176052900550 126597268690904930 25688502196444838 60589289667659102)) (.seq (.w4 24991540670309154 273953211457412402 276060481311147206 25688502196437950) (.w4 193732280436720990 82585110960086954 316448665649219209 263680182260538346)))) (.seq (.seq (.seq (.w4 262968716633775870 14707812742006442 233556381248323590 48352031181707754) (.w4 127723069700375258 242144627625238182 65101204351713398 82580734436117370)) (.seq (.w4 66642462869227373 279020594272739510 65241534937500522 125468237679888578) (.w4 82547366625617802 62419556496902926 245947456178167510 240594599892422190))) (.seq (.seq (.w4 4154768940800702 109848665644928818 118968020565562614 128706930925308622) (.w4 275082276823962882 6685363567137750 212289827971086 8656543129994866)) (.seq (.w4 326722081378074790 42995588588185190 126597169792621086 153620730331729314) (.seq (.w4 11090716039650018 356426573409361933 38915150347174990 70379487035638) (.w4 250442698005882766 123219534610504650 188802396803112614 11085068150837518))))))) (.seq (.seq (.seq (.seq (.seq (.w4 291713807265898593 39487437867131973 233422025757098398 167553204725028226) (.w4 356140043270161098 124625341668462994 188802396600214306 127723447542030250)) (.seq (.w4 189363319483862542 58336136939281122 54263486561462142 124489487528165642) (.w4 316491040025677230 54396008020648985 23433502871978558 353615417770570))) (.seq (.seq (.w4 316458814960762882 123221583310035918 261674570843365030 12174417683490034) (.w4 60026379177230350 123216983218135038 325216845682384550 269590645444911933)) (.seq (.w4 23433408158307074 12033800684503054 343047630013793390 252141134233151146) (.w4 230324023114276074 123504509872447114 68612972568977254 294636412315043582)))) (.seq (.seq (.seq (.w4 189230076514471446 103234085329641174 122795994870517282 284928807182731562) (.w4 242568450790595406 123223022115687950 100276489189793446 23406003096586034)) (.seq (.w4 189222324097066602 289858566143939330 307444296808073998 284926925718363906) (.w4 240598138945084238 33709641637763774 249319615319968546 346045942621084598))) (.seq (.seq (.w4 80434521974180113 110410967029982034 242142677702218498 346013939844614902) (.w4 346046724190968750 182749885701366593 262971250754258670 279301236014916130)) (.seq (.w4 235528067305643626 240598138945085346 75365953916050110 233416279206593886) (.seq (.w4 316282958447188462 60869447138214742 263679353331977814 262968716633775870) (.w4 14707812742006442 348254917082939846 127726776462419574 128145256307695270)))))) (.seq (.seq (.seq (.seq (.w4 233560985244730718 103382553933976962 75373319621248818 182723313971303686) (.w4 189229604337027058 318140453468967682 240594599759257646 189365303616412350)) (.seq (.w4 64812673666980578 254640020067782202 62420067629605410 103382553726756606) (.w4 275073721169550158 313077932514025386 189197238538676050 171215836980912970))) (.seq (.seq (.w4 126030998546357454 234124798392468554 41166469147198890 211121298145862) (.w4 239049914692207018 249464815514623430 276060343770750882 235246592333906878)) (.seq (.w4 9366432643220678 103240871406771407 325216540855701026 110127855881229569) (.seq (.w4 99581481877443330 325183349300332270 279301463593786602 245947456281579038) (.w4 240594599892422190 123640896696818366 48345627265403682 158265084799688330))))) (.seq (.seq (.seq (.w4 102812309971770082 278600619536223818 62138081545227526 67485710936508142) (.w4 14426062998406926 78891348832223494 14848554512485442 25543865033364122)) (.seq (.w4 354739712226165454 249464815467437006 123219569003269586 123638912256777894) (.w4 128143783162874658 117347270583846238 39766326952395337 345732109387630090))) (.seq (.seq (.w4 189230076513029654 242569756437842794 48347087718259382 34411061305218310) (.w4 233560985453264902 120685429913788070 125189365590204142 345731237408738890)) (.seq (.w4 240876074699924846 189363766022703862 233423752334088930 127727695441238510) (.seq (.w4 254666381498163947 317717910288796426 314483692427480122 259453139818719014) (.w4 126597268687495074 123638912256776886 241666850 0))))))))
def a11 : List (Nat × Nat) := [(2224,2620643849189092608705149077892344519445708847),(2355,21468314431615185975931508041361122990937300648008),(586,319902813621747598519423125456284717531208),(2072,10465961063548662443630801551736837),(2026,12756511440497956987830942256946716366951961007209455586500639),(2248,10948117589079194404967914355133975570015411424551372605997063),(1954,11802330662679967470535873691032478865212262582580957256474655),(2530,190086833246021816762196925895628341294065312030261295),(1843,258732790149848167130573835133340563885792538178192531218581501500013091464535916550518185998)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 275073721005841613 242143678582431658 234116831239773391 54263559818905270) (.w4 127300208752133826 127163710396632590 110137347638599299 297176662125253378)) (.seq (.w4 81278233932662686 106611909514954494 260443245820060194 235528067305636106) (.w4 242564959092285346 75367985209871886 274832520053458270 303361380591541913))) (.seq (.seq (.w4 60879192500282002 126597255669683458 249323850260092166 212938083211690) (.w4 297209518749984426 56367088527941273 335176879395381678 50602181779719874)) (.seq (.w4 233423752334083754 62138587506907630 99297743453101126 189225287670375238) (.w4 38915094775539298 193733538967388162 158267223542799278 75373319572891530)))) (.seq (.seq (.seq (.w4 285208293374232370 284933810687247294 126600760385805134 276060343877180086) (.w4 285249259008756470 263822272496211021 109853141014090502 66930384579004262)) (.seq (.w4 106892027282524942 126597268557335510 255371185797402030 250026060355935326) (.w4 245946103376452286 103379087798640546 126038406470010682 317301830836227330))) (.seq (.seq (.w4 128849111541158662 58899061954380222 323212208618808118 345022134074677850) (.w4 48913808546663198 242147543992566718 327711002103588690 235246592293280698)) (.seq (.w4 231172090256360642 20618228898005414 7671543882909358 233561148379168786) (.seq (.w4 285212146099361154 313072830035467942 100138075486985063 344992452478307746) (.w4 123646879343909466 189785531737381734 284926839848772410 313081351249533666)))))) (.seq (.seq (.seq (.seq (.w4 42861744360456326 16114895864275822 238762499762357334 249887040764713454) (.w4 246822268143083434 155726806122438629 60733068849650942 249740329074099850)) (.seq (.w4 77496457960382 44261950881203426 48907632266118622 315608607842341270) (.w4 261143256815438710 107034474168126682 109854086053693166 242142871099739554))) (.seq (.seq (.w4 127726896614414978 237220923499846746 15421219984048934 31877464441298190) (.w4 124482594369905614 235242855899925934 24559145134261442 353679855780426)) (.seq (.w4 44543434398958826 250026060303243906 48907306105248702 261705171395978227) (.w4 150800994023440586 75234982955909518 158403099256360406 33708121263771298)))) (.seq (.seq (.seq (.w4 123219534603685330 300124001739678818 240879553863945758 20618791529684898) (.w4 211636702216202 193732280441701606 127727695493536706 118856260015135999)) (.seq (.w4 183456558350934866 25125492287016482 293235243817436078 100135008884434758) (.w4 189789354227207586 98734737815703366 231171063501881478 352219544361390))) (.seq (.seq (.w4 193732280441701610 127727695493536706 345025196180151551 4715734550127602) (.w4 14857543899748894 353035848843722 193732280441701610 39098262201768898)) (.seq (.w4 32304852378653457 81285818929578886 332634958664371062 83108839104519894) (.seq (.w4 39060444930051490 123640943744714846 126604136340987134 231171063580402370) (.w4 245805374519319646 242147544105687734 43980467588373230 250026060303243906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127727695526435774 317718240902028135 317155797747041986 15840211123504154) (.w4 242147544004756414 319123562781671558 352335529443750 193732280441701610)) (.seq (.w4 327011979004681154 350760975784283694 237496751720434206 33707111760593174) (.w4 16114895575646342 233561148378906634 73433579198159806 183455166576008501))) (.seq (.seq (.w4 190488961739595766 127863369051083538 73960589090038610 100284842908518126) (.w4 103373972327701758 319125267990777294 238762499762356854 249887040764713454)) (.seq (.w4 261177492002774694 77342983019104925 115062408001035530 97042030898121930) (.w4 63264471050161174 107034134864922366 88603240533003230 131246033813310878)))) (.seq (.seq (.seq (.w4 13866445810902546 131801686498149258 242568450787577670 42854709318458298) (.w4 48487975544364122 103234308830300111 317155870697918882 42858445721901662)) (.seq (.w4 240881065633194862 284930550854785866 16114895761644258 233561148378906634) (.w4 276064209356264834 60878061600214574 115055420267334003 108863408730606238))) (.seq (.seq (.w4 106893388787156742 190209419308377602 103240867053113626 245946262326677026) (.w4 261598106553359074 311667018463644317 287881236226975046 171634068068172494)) (.seq (.w4 99300006927338554 97323011977447406 107034134864922374 85083794193845206) (.seq (.w4 13863113221283402 33708988554347402 249741686123990482 255375227144437894) (.w4 43980467496754270 100276940188746358 261140555049666354 44543434398966862)))))) (.seq (.seq (.seq (.seq (.w4 44261950838998702 276064209340930690 240599590536946002 231309464713633698) (.w4 127729009753658754 77377935612779198 75929779858245789 88036425085421326)) (.seq (.w4 82269843315559902 283239794048701406 352346457577689874 103238376157287718) (.w4 77423345864226 20618417876567266 233561148378906634 158964472832531390))) (.seq (.seq (.w4 352342114321275618 99300006910825234 307444296808073998 98735772777519842) (.w4 64812673784681858 290835941774362791 334183852719409422 183456777181268258)) (.seq (.w4 332774772759794450 190492040941479710 103238376157282634 158963278785220130) (.seq (.w4 70300353336117398 7677724645072126 70821874697902 44544757242069010) (.w4 290139491484632298 127163375428245998 250029886905980290 284933810776513470))))) (.seq (.seq (.seq (.w4 242142746627218250 240601544746539758 313078967539538622 82580008439422891) (.w4 14431113743503629 108442089598034586 306881754831982122 121247525914091182)) (.seq (.w4 324190752295554186 82825933953895118 106893388828446190 126597169948599418) (.w4 188802396611481170 255798182878449458 242568450895978242 329223493131508406))) (.seq (.seq (.w4 6690255690992182 324199681548026570 344173529928500350 188802396803108366) (.w4 82547366625607798 112069757627339022 23434688156077182 74030226410850)) (.seq (.w4 291681298856745982 7113155352927466 126597268688280498 109848665644142162) (.seq (.w4 15551619340635222 242143536749023634 62420411229313895 182751315932417270) (.w4 243240274 0 0 0))))))))
def a12 : List (Nat × Nat) := [(2254,329433378939764848993096968832646609199200),(2300,12756333619377165793154308965127591025019806971071868281544733),(277,104499885034470392837896834520282519917868074184364720519882465296),(521,51228148800714498313380088590766406716612287729595797568627085200369986614637712921198597),(604,483243168195089642102317461923436725518341),(2026,2832514543027010809811903257999278254164803631),(586,39050636428435986147376997547876401224),(773,3870601673386026841460070216218491277984068391831072570864243101370605951124739670030),(1753,3870616494547154738486738627933612591084269238476925476148726529075992095869876035601),(1855,105325098464251102041999274221326814843535907393045267557550456890)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 246787040595090685 279301343255660634 127163499775598930 245946262326680102) (.w4 240879553792642606 109849331370625782 15551619340635222 242141367861055282)) (.seq (.w4 33143959841442839 90986797129335206 250309266240907150 25127553853365170) (.w4 80262472994286 4152230601762422 126597268574375730 158265067447459494))) (.seq (.seq (.w4 328519002490997034 62420213653250370 75367461451146446 100138075263665970) (.w4 242568450937001206 121952046803786422 246509229306710315 71302055431762)) (.seq (.w4 31314896772203358 92114792878220495 270145628239465019 331508079606694770) (.w4 180923815893467886 120403775413619938 182747927249751378 50596954594902767)))) (.seq (.seq (.seq (.w4 26392185386238618 15696917994214358 300976166419110534 127725182937275318) (.w4 25684718445731494 236549363463032626 5841320878867121 260434883497368574)) (.seq (.w4 322363084916201898 158262460369676154 4161756855733806 73964737885962970) (.w4 246504964350216706 294637198253428086 242568450931760222 240594617125903182))) (.seq (.seq (.w4 236548255407741630 171210004554915053 274230902335671634 98731108441071554) (.w4 255518069130726994 242568450895978242 124350266352278198 24277930808541626)) (.seq (.w4 291686130695208962 9359990196346090 126597268678705594 72692869312479962) (.seq (.w4 63265201229334254 62982068358024162 127164844366040030 284930550856620734) (.w4 242143025574907274 120232218309761718 236513204026022762 294637198253428086)))))) (.seq (.seq (.seq (.seq (.w4 255518069240434258 242146199670300418 284930550854785774 280000916116511299) (.w4 189224703560321998 356418898303329862 40463799576366146 70817727709430)) (.seq (.w4 128002259637702162 274236043729502618 249464815514623938 240594599785467346) (.w4 98737349169715902 153619145419456630 24277931046050530 291686130695208962))) (.seq (.seq (.w4 127728000383917290 136867991260958222 243408730151033570 43839922225388286) (.w4 2753531701166718 243551998477275906 314059572981992310 25688502310478186)) (.seq (.w4 299884772282404658 286195457250239241 109145828771566978 106470252926279282) (.w4 97322453643103526 121387988582336254 120263871141318002 182753149883452662)))) (.seq (.seq (.seq (.w4 286052799846220726 75226474743398666 255516716432428502 235251871063809114) (.w4 245947456281579038 240879553792642606 121952970089373350 242143025594957942)) (.seq (.w4 62418005092567338 279296537183063282 24532238169742406 18940065144963082) (.w4 5283567838895054 182757324636103818 90146061737073502 106611913809921798))) (.seq (.seq (.w4 255516712035360950 103373671885773590 126600773417111954 327711002103585462) (.w4 242143025684613878 346425329739563114 43241708444651054 14849138621877798)) (.seq (.w4 250309266266062858 3730018302630834 136867334247222738 346425329739569890) (.seq (.w4 106432840716193326 355582255927594342 240598138945085378 355612170382940862) (.w4 106470901659933765 280000568182900462 283234919136305550 355213145604682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 250442444611982082 287042485066865610 116752597973008826 284923159022867530) (.w4 123223022115691342 25684718439959286 5843124990578482 127726488697634818)) (.seq (.w4 126745027148095142 287043288136356242 3733346705016914 236519921243193510) (.w4 127723447542022874 276063934363409122 91979822609303850 18931878845286690))) (.seq (.seq (.w4 182748434236511190 235246648235592950 54684611337755026 216683301766022) (.w4 23436461883460190 189225489550482282 344175355588287863 153620545569227654)) (.seq (.w4 120401726714219766 189228732350926418 178631863707441554 180927990623446222) (.w4 93525285995877450 125468241839196766 26395814833884506 127726299628904810)))) (.seq (.seq (.seq (.w4 189229075948047954 56789111208771850 51449471256823182 633342319985758) (.w4 23433549896155826 58759659140386362 189080839284655546 333056934954074474)) (.seq (.w4 182757578038649662 167555343683356914 67767160239367450 39339956982186710) (.w4 260442408279940094 300973031085644270 123646308217461578 255516432982153766))) (.seq (.seq (.w4 240598087298391810 9364817824521038 22027197208895851 167555928020426854) (.w4 276203233036669698 123504754629483938 123534308351482594 126315557488495961)) (.seq (.w4 158265080354120042 332641899331521398 113929090710572250 63269023726635790) (.seq (.w4 107034538591848190 294635828199230430 300131217591442526 245947456281579038) (.w4 126600773377265198 128988921221552822 64812673628704138 354174593417676894)))))) (.seq (.seq (.seq (.seq (.w4 246470004623615786 107040697575738742 307448488875990114 242568450767921090) (.w4 100278473597065910 13862945411206363 352296880637134 124489921513072526)) (.seq (.w4 317398524600458334 171215141150851334 125186612239207918 24426254254408346) (.w4 348265383918240878 233420252170099710 127297361193019334 62424598796510446))) (.seq (.seq (.w4 294635828199230818 279303739983990294 240598138948624722 100279396905458366) (.w4 346425329745332018 115761414120082990 284926766984792158 115619103665527522)) (.seq (.w4 104364619457563366 272017770337209194 126315557488495961 103236722407188086) (.seq (.w4 62987548738135278 294635828199492962 279303739983990294 115761414116286802) (.w4 100277438355803302 284933810587769410 242568450790595406 128993259138262866))))) (.seq (.seq (.seq (.w4 82587275712859530 171350299487832301 137017073983750858 135713342170009134) (.w4 236519328552386838 317303519032184338 14849112843421498 238762499762356682)) (.seq (.w4 81284324336277998 121252868952622830 255517901722814214 245805653602410550) (.w4 300130096519387982 240594634323463710 113965903050250942 17948816522289081))) (.seq (.seq (.w4 93523890094281034 305058532897136890 327008388272557142 218169611456162) (.w4 43980467275760870 276064209340930690 112945087901010930 121252868952884990)) (.seq (.w4 255517901722814214 245805653602410550 300130096519387982 240594634323463710) (.seq (.w4 123536052258413246 33150896504770321 355583102058434066 249883179469316922) (.w4 106610552322850950 107032790594952030 193734007034159286 123539836088163266))))))))
def a13 : List (Nat × Nat) := [(1751,154147487882384119881883870),(2355,188585778605479041345169324342840128205290579167494148),(654,8356897508659123020410025992618012),(1948,1188499817711190523085114155104),(2032,23295381055033101248295563283071869166387765330054),(2526,23295381055033101086018951363746023243319711195232),(822,23386869871739641161606371745090603360213147934816),(70,19640333353767888926846195898463787394095053389831),(1932,348491517534917978833870422781593893519456),(586,2620643849188727495614770159094524379214118959),(877,143361095206389137006490045119246305495461233308424556727743974002404539514881116829970197326726319824924)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 300130096519384501 240594634323463710 123536052258413246 297029344911886277) (.w4 100138114125603962 300130216781877046 242142853885927330 116744596413516407)) (.seq (.w4 25265253672783442 135745389891888318 124492279466623378 300126170702486242) (.w4 94262654680501790 126315557488495961 113935511838984822 71426309122362830))) (.seq (.seq (.w4 63826493331279222 97323256759912466 107314239747589894 294637185409158114) (.w4 128988921111973330 4724260280274314 127165480075330754 255798182836773742)) (.seq (.w4 240598237728153654 242568450937002830 352520192075602 193732280441701610) (.w4 276059102640020418 120686073930681902 93523482065308798 125472257712131158)))) (.seq (.seq (.seq (.w4 353743894024490514 131811535153988854 128995909134520510 231309116600163258) (.w4 44543434400138370 250026060303243906 327042636505619390 255512387169358937)) (.seq (.w4 299420486219768291 106331040163759130 305192922195889106 127304280322540462) (.w4 9367489283162514 124625341668467790 121959034607176690 42854709377179562))) (.seq (.seq (.w4 300129752911783722 255516703624465950 240598237728153654 242568450937002830) (.w4 12315670558746450 238762499762356398 249887040764713454 107632892159658282)) (.seq (.w4 156993679734276545 302413069261771119 169943027670911213 327042589174596502) (.seq (.w4 171631877531175149 126181137976984446 103235738753377302 113929477477043746) (.w4 106612326126787422 334043961496372966 123640943744714846 14848180846136306)))))) (.seq (.seq (.seq (.seq (.w4 44263282265358338 290139491484638302 127157628761872878 250029886905980290) (.w4 285208241818115006 240598087437066946 245946262326683434 126600773377265198)) (.seq (.w4 313925345782900562 185572980547200722 250025123900885790 285247094188082542) (.w4 347417776569259161 249887032146205166 82583380085245294 279301339097271241))) (.seq (.seq (.w4 284931749003466110 242144528946371310 185565434364595187 279294329710517342) (.w4 233420303655436502 4719681808567282 186126644788797530 288443378711471914)) (.seq (.w4 127728825102570646 354173292047831118 323913004275568214 59181279987569818) (.seq (.w4 775200851173250 31877498540720142 193595086111834386 146864545037486378) (.w4 43137532713442242 129134035229938858 23999553563822379 31877468677669066))))) (.seq (.seq (.seq (.w4 25403565488407222 289708349560399570 74665904131352230 124485463203974614) (.w4 249884386586070574 43137068829973442 354173279110108330 31845141436901162)) (.seq (.w4 221777092477186 15554011785797674 127730036118196606 250025828309344962) (.w4 107639802730452118 326725315571028349 355045632843458 238764234970040054))) (.seq (.seq (.w4 342212194667535138 242564959128587730 43143666032120346 82585110956414122) (.w4 166993484677587181 25406318648560746 359234352607727086 244396556350727826)) (.seq (.w4 103373963956526850 242564959092285346 249885090805912090 112522871308358806) (.seq (.w4 6836240490139094 299985841238114630 238768276673339138 211318844622054) (.w4 124068731030667266 75515169421468742 82546340214804862 284926844293029802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163051782754736974 4722336102027342 185427321042568126 242143008490326122) (.w4 36947458412158891 31877318353949054 349662738677566934 348123018637288958)) (.seq (.w4 124486468226326442 291397113753965082 352764194697053550 284928704063407846) (.w4 242143330632671938 238729249528814318 331658016912249378 146864544937352014))) (.seq (.seq (.w4 186126644990122938 352769323073344662 125475684228897310 170505006949402814) (.w4 182052967335928822 193595086113412262 238909125701076502 238762955246082698)) (.seq (.w4 1479090134910650 492604867806622 14989008513859590 9360016049242530) (.w4 331651694572540286 250027773929524750 33715822109982854 352764194697053550)))) (.seq (.seq (.seq (.w4 118293108183206146 185430443501489574 146863467073183650 123648692031265506) (.w4 67733669118938098 123645273324460810 9082375449971490 331651694572536714)) (.seq (.w4 62559727044076966 349666118795860994 289708349560395134 124486249197282982) (.w4 163048278171526954 185430834518496426 354173279074197410 185953159317365442))) (.seq (.seq (.w4 127300208832349702 349670813214253390 44128489228932478 31877489936762002) (.w4 163051782901137674 185429271150268494 9078539991751394 289708126547542434)) (.seq (.w4 74806783533196966 100279212425940438 62138850351844794 186132958630715398) (.seq (.w4 124487967221551182 127726776403175210 313081351357536994 34559572703745195) (.w4 59181954247361214 188800996383589082 129130380154443010 43002490324190142)))))) (.seq (.seq (.seq (.seq (.w4 43839922229974278 25692616776155842 4155623617795318 14531342392954674) (.w4 15561463501489830 6406792074301842 62706245593931458 101126935787412714)) (.seq (.w4 294642455462090110 126600773417110994 136867334158487662 189363602813032998) (.w4 54260075371010786 242142733609412478 25690352581053982 299985824140698718))) (.seq (.seq (.w4 237642896492144510 291684352561585922 71405984613334 14988987039154190) (.w4 158269276430860706 279156091771357266 43003796048251858 284930232921561630)) (.seq (.w4 33711144737118958 242143025574909190 289155832327212019 53417558614547454) (.seq (.w4 337005517266298166 188800815973869410 129130388744377598 189363319379660910) (.w4 304912992606191734 25685358446712054 127728155155562758 136872217642733070))))) (.seq (.seq (.seq (.w4 23266472649363726 304908509573874222 25121643994747650 252142147803742938) (.w4 311522707734469218 126597268784097222 242143678409937466 356278590315338339)) (.seq (.w4 243553475884425966 33711638659402702 314661229229051698 237641010831631069) (.w4 314622523062946590 124625341668462994 62138077256687798 278316176678784534))) (.seq (.seq (.w4 284928953162473218 147992871500716878 242143025602433594 101123413796627183) (.w4 294637168357351106 242569554536106962 61018959316159703 107174557910140254)) (.seq (.w4 92403449061115970 25126754989443534 38773339220017874 127445292747266658) (.seq (.w4 164174143588344194 158262460436518150 65799999852616418 109845770815079114) (.w4 136871070924473422 49781474 0 0))))))))
def a14 : List (Nat × Nat) := [(809,1262776220732490708972008382651),(2168,5687038517143168362381692021356427579484602426),(1115,14464195722904422460222019382602206255376110304115033406308366),(2148,10060706585677752627662508470182000),(2224,319902813621670836867037372936342905290799),(2356,299337643102525533747782211601307782181356536935301254),(1322,2832514543027010854381372298282039428696768559),(1983,2865991522284692800229679498770629423146459153),(45,20554697483265803468584334078225111257572549165064),(764,104501090636489848177080509200786075219494471794955122401283006495),(2520,12907278351808343077964373441151131644220196221008158400962577),(2235,7068180300116862138145694619115889881616484877516452816374259317588877316),(821,1569465521319323198171103814103475178804211817870827536480),(1688,2341843263410028381420350637804044473957070857348676075526),(2231,18038559456802807715168058406349217640283573314452892746073416349418433779133496752861851111256085693165102759942),(379,12700345707760769893607603487068366540002154757082200613477674873994182664)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61017726583252277 189082445590495962 97323011953599130 314058958802585326) (.w4 98595117010721806 245947456178162902 33711638678277678 103375862056555782)) (.seq (.w4 188765787495928210 126737164138119898 15551971495183854 291679189849148886) (.w4 70375192069202 233420252255823530 314625684147476906 136867334227306338))) (.seq (.seq (.w4 126597268687497002 189367300834796226 40852340901223138 264526367902338594) (.w4 334188199372854346 233697968892479306 38641028500103846 41166911539848550)) (.seq (.w4 492583389955014 60026379232673798 188800996383590034 129130380154443010) (.w4 164174143608527694 75367985293624254 81140940955392542 127164814084736914)))) (.seq (.seq (.seq (.w4 284930447777009774 334047861159920839 127164814084736198 242568566901116370) (.w4 75367985403990126 66790287196849351 62559709860398994 242147355133026022)) (.seq (.w4 342451317943114478 233561908642651078 252559330894485994 171208978032958530) (.w4 189227315106350430 284926985921826210 126600773270707022 242144627746738286))) (.seq (.seq (.w4 263709168854175162 62566805146373081 242147355133026050 243556416949033710) (.w4 242147342120847078 77591821627235054 70583666724637038 301820939119954590)) (.seq (.w4 307902333675049230 288163930911868621 15420373823857070 158263195035176390) (.seq (.w4 289852269858065350 109003351637167070 99574734496794802 63263414482306994) (.w4 68752352627066606 109848146103699350 127726776366732534 100282850097306350)))))) (.seq (.seq (.seq (.seq (.w4 252701876485818462 98589748246813102 289850856833845155 96026998082702778) (.w4 189086336867175002 23860117656109534 106049517926157862 97182489406545790)) (.seq (.w4 97321878073575326 118997160729577214 182757148509408562 116328379758224574) (.w4 337137424478047290 171209252795123038 336858315943912794 21886558510188202))) (.seq (.seq (.w4 343902680692883462 193591444164123118 263682136471706634 123640943754544326) (.w4 164176059076381682 284933810626826350 126600760385805134 189403155340011346)) (.seq (.w4 25685757931103881 155449390190896850 107630486725270466 128706089101628685) (.seq (.w4 24700986188433042 14989008514252822 4718603642938438 48907305888061982) (.w4 349662575751367667 137434338652399042 242845931428974270 109426801076407162))))) (.seq (.seq (.seq (.w4 255375970192264138 193592114221745906 291397113753967438 62138850470730466) (.w4 242564959128592390 38216014585103726 237214692654124866 230605502463810178)) (.seq (.w4 127720299372678182 235242855900060386 349669585144024103 324752538247045422) (.w4 164596691138839906 111288313031236542 283798985709650985 349663945561540242))) (.seq (.seq (.w4 42862195366630670 340101720860822515 58336725376539586 238066101097398966) (.w4 4717989386330842 107630486752270878 137017469054420625 189609048388079426)) (.seq (.w4 107600847475123822 42854709318320562 235246107003126718 130253711694397875) (.seq (.w4 111253450666871846 126600760385804830 9078021131108787 356287622632243210) (.w4 109462380619960726 35678102419735561 24418712291573778 38210458084253550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103379096264966874 249887032112257762 33715469655677890 106471149520127178) (.w4 279295442107047006 25684820622680070 107603338364653682 193591817834405794)) (.seq (.w4 339955544644755498 33849842120860954 243553651799297754 25262381365136250) (.w4 288451010769522158 137018817630643842 284926328801529462 249742536635521870))) (.seq (.seq (.w4 193591804995378110 122374993498153002 107632892022818918 286476008727324317) (.w4 25685757925723002 137576686734353066 284926328816341574 4718569408895822)) (.seq (.w4 289714027732475994 75650134579413426 182856466440851030 171349698417591818) (.w4 125468237596001966 356277181610131466 148131221044928518 33714254408125998)))) (.seq (.seq (.seq (.w4 36352885627618670 634407506876922 283094203026702342 243406269949090210) (.w4 33706772461461410 81145360563084039 59182010206062090 312094183080264398)) (.seq (.w4 130256739636019414 48907593837645502 249883308523062206 183452327789632263) (.w4 44830016160998682 50886877991473938 62135611921859258 356287622662914778))) (.seq (.seq (.w4 190493999608963078 243410023896780614 126741528046541554 122793924863790066) (.w4 129128954224905630 242568450790596514 250027774010265102 15692446855365043)) (.seq (.w4 158683113795686590 344885102978731586 326725955572794886 60165549051551350) (.seq (.w4 633333788377510 44544770220818442 254531034330236138 230605425074444782) (.w4 342213654835039098 245947456178162902 249887032220257838 235244028418924634)))))) (.seq (.seq (.seq (.seq (.w4 284501908780126623 211477785550522 15561463238558114 103376218666239494) (.w4 277044982203878262 98166311635192742 158688967965613126 291404599878159826)) (.seq (.w4 52253636241464034 268183171794931266 20619878191799566 322501807858451130) (.w4 85086336528482318 54254587417527534 233558056083987074 342206353390770582))) (.seq (.seq (.w4 158685570543586518 127727965959690782 4722331806928398 48907306073661530) (.w4 9078539883087050 106048852260487610 14851062851903170 356279947511531254)) (.seq (.w4 244113148676611142 289714027825665414 245947456178164126 250027774010265134) (.seq (.w4 12565664710598746 9360402597871634 289713933165730434 103378739896195566) (.w4 137574423501671286 124487151164396102 291404595473096610 72833850468702946))))) (.seq (.seq (.seq (.w4 237355687802643738 345022786782958342 315752013452739274 70724198124952194) (.w4 254531459379955762 230605502491991046 288451925916190438 242564959092285346)) (.seq (.w4 242147741677853626 360192054125331822 141797540306584282 126600760385807118) (.w4 101686839614085662 277042216254251178 15836169367783110 62699004196365110))) (.seq (.seq (.w4 101119896341650010 238768607246755406 62142728844151762 137016747768096262) (.w4 235252347668729462 127726776403168722 291397113753836270 243131426512902882)) (.seq (.w4 33711471129991938 319378182323373422 25684602397065914 130256872790370190) (.seq (.w4 315753396634064262 242142746663519598 4722336102030266 15274860155440658) (.w4 352768068893742250 8975 0 0))))))))
def a15 : List (Nat × Nat) := [(424,1483627808992811043139326209174379355308838116052081655942),(2433,2854824816962968161619617068646484438521266272),(2393,1569465521319378956839747438512790203959117131610797981792),(2059,321263943069141505760214139170889546186890),(1345,2832514543027010809811902335580999879789903919),(790,1557195077660002152621811132822560138034906515256958640159),(2230,12053298229502494306301030885037636598572636175047042313338884),(777,98740317758411513878096205636324928958811685297714001776073555972),(2218,815633014493484706054422442788738316091638236894456689125959393869903),(108,105736424319327986165444600921566716661507429096509812568196767775),(1127,862822794690541034189657948130912163994360071848408821596613622751263),(2559,1262886337287510524644200167822171525722549067372084469774),(2243,1557191337951410765112924658591084783144635544633663291439)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 342177655690831697 164596691138847758 158684574283927682 4722095470092194) (.w4 313076223117033906 32409650671724370 11619868780593342 154042028165628230)) (.seq (.w4 41166963276580358 12034053834473514 127300208575971746 9649672938652554) (.w4 193595086339113962 249886813176536994 43137068829973442 261705171395969955))) (.seq (.seq (.w4 14007982157922506 20618572776801162 351850177168058 238761924277634278) (.w4 124489341676759010 33706772575361982 37479373944980846 31885701927994798)) (.seq (.w4 32722541940903442 250027537799128786 288443378711463278 24243032248754082) (.w4 233695331737470630 230605472325376462 89023997168228851 143064108888688934)))) (.seq (.seq (.seq (.w4 1205294641381934 213857264140330 100138075244922614 148129198030127522) (.w4 9648289942414406 242002412972213226 193590331775458074 235249843823772578)) (.seq (.w4 250024011505277774 33714018223718534 124905037629850826 150800951332634826) (.w4 31877468470188478 211559374455278 356287575698767882 250027774010265042))) (.seq (.seq (.w4 43137532713435270 229338730771488810 301537080548596090 52290997167790470) (.w4 230218371051232370 60729920638622897 227086889078692238 224272049114650910)) (.seq (.w4 221597959523866834 217797939961337982 215123837484996630 211886785056151506) (.seq (.w4 210057133315004278 207805251859978038 206116354753763082 203583015537022678) (.w4 201049650549429890 200344833541740106 299988053231606518 197390364179895842)))))) (.seq (.seq (.seq (.seq (.w4 253685363835475422 69175724775381134 62141594973576286 288450972384567042) (.w4 242145327899420170 223991334402333018 195279237427698622 194012565671713186)) (.seq (.w4 250026055971576710 162625013405650878 9218522501157398 313775203111339034) (.w4 15130428951299770 211125560607734 235947144427668166 223280757787793978))) (.seq (.seq (.w4 232432577105959410 231872058175855214 242142647883733086 48907305852538382) (.w4 54258494927242442 299985841323443338 279294621564866066 238768276673341138)) (.seq (.w4 493837528269866 106468358778847238 288441768057439114 262693653929725602) (.w4 48907593815366174 127726776366735266 250027773895580398 219522687224840326)))) (.seq (.seq (.seq (.w4 56089487883439193 41166065686086794 14707069680812374 126597268762730346) (.w4 235246910120860606 35259592007288002 316557192154125074 33430752143149246)) (.seq (.w4 171773499826963374 103238380326954886 311522574635306530 158963278788235078) (.w4 164603163510644786 255376541602749378 127728073275804626 291404372275960926))) (.seq (.seq (.w4 76913503655500622 252273874228677022 111295558546691454 345591517668245669) (.w4 100140514773369562 250030819013103122 137575917970063494 111289476960031142)) (.seq (.w4 12324389582869797 282817224857951082 25122992531901490 359239725615746542) (.seq (.w4 111260043541160974 15270161600676106 137575917979640470 62139211133688770) (.w4 284930434805080070 347800914569399854 304911597661914174 32304852227400986))))))) (.seq (.seq (.seq (.seq (.seq (.w4 243546573816136582 311526968226024310 242143047199166886 25690382325226434) (.w4 299985824140699294 255375970389262662 360367091941726 356287876201129682)) (.seq (.w4 81138411283226666 158971795922945766 219484650876374854 158685321384233042) (.w4 127726776403165618 249887032167701230 291407734979632066 313081351357142278))) (.seq (.seq (.w4 158832101981323699 127300213188138254 242147544189699746 122375186827643682) (.w4 239366578545167778 42012045160949233 148556191019633378 298856350950693658)) (.seq (.w4 242142647794214610 75365069128539070 235249843693096534 15421218811907598) (.w4 31885225187417674 633771872682202 189649570221981706 54254303949686002)))) (.seq (.seq (.seq (.w4 317160857320626782 235249843802020334 249742536528567118 291397113753967550) (.w4 123647438004755170 48907305862367326 129137411077899466 186129075823119766)) (.seq (.w4 339108891662260883 301256292862330610 86634345042516706 62419006760225282) (.w4 98026665104969762 148133978287971914 317159379767857274 60167082360639042))) (.seq (.seq (.w4 7540126473588206 245947456178169742 250027774010268386 43137532713437278) (.w4 122797201767992918 148446763795420542 160792582908481857 59750268637088634)) (.seq (.w4 164456769539876178 232575792777730546 239332940318707834 124486249196752290) (.seq (.w4 127726776403175210 189371844854749922 15272317771385634 60869192643613866) (.w4 351918610202427658 243550589717645190 303925842609770622 66790368810706342)))))) (.seq (.seq (.seq (.seq (.w4 73959639731735462 98026656437307126 244116520225938502 284926844296832358) (.w4 4718569301941070 242144627865233194 354168949725536962 239364963428796510)) (.seq (.w4 103376927513973157 349672548403842594 250024011651683710 164597030334696226) (.w4 303965180143408422 103373684768187729 59717202828401378 352341544181769722))) (.seq (.seq (.w4 189793778313531814 129130380154443046 148694179692225894 15273077720947346) (.w4 124487988720902234 127726776403175210 186170067206609634 15692240694739101)) (.seq (.w4 101691741094478358 297035787222323866 188802692954131570 231027976753978190) (.seq (.w4 189400909014964650 53270876709127305 51441199360181658 211129888081042) (.w4 251853615937553094 252029568074718194 180920822353300137 126312907294839882))))) (.seq (.seq (.seq (.w4 46659701312296086 124202403567568282 23433554402541590 126602581509084182) (.w4 252138892172137622 105768098805780006 128148872786152314 260295408541795015)) (.seq (.w4 23433515561059246 6544913853906966 15701131276517378 4155619252834574) (.w4 251856790110804374 25688502427393010 96018915086372658 293372871608961566))) (.seq (.seq (.w4 23433060364256174 70559892832270 126593849936117918 242143025574909078) (.w4 24953411238959526 153624179273303754 127019760120306682 185429326986939326)) (.seq (.w4 189123389616098170 189224914013725017 251995161138107646 105768098883371738) (.seq (.w4 127727965991144314 136867334299782538 96483242936048354 118293331542870066) (.w4 125476204860972027 301849955922414454 0 0))))))))
def a16 : List (Nat × Nat) := [(1660,3529453733195726280140662132465695),(1647,149673663232655470661576217819122774946560126933532703),(2253,12153879023990018316702400104427653189131788624121478377259087),(2170,4460478471257173027810188784277172514802770058),(1322,345765935428101905494616984323852121669679),(1345,222155972306038207728122154075637199738844414338737414007865589765),(1285,40924900621076597917787504679531589108227815890975),(1790,122131509690796654661120285934762587832898072703438937321349137520644438851589),(2144,61675366797498297896842699948879238344119602083723506818309667609897850263455483067219973)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 189365642907558273 15554926388778230 182718224435056434 189222564654686986) (.w4 189363074680160922 9367944295416498 121952897217659322 242143025574909078)) (.seq (.w4 252029267427138550 47363742140536065 51440267152786350 286471159695475378) (.w4 25684752691560634 126741523618272502 252133106726804474 273954014616034290))) (.seq (.seq (.w4 242564959082581534 352762691422196282 233560916624611730 121953550136972670) (.w4 313076223166190742 230360779455932242 92397131165670565 167553204820314574)) (.seq (.w4 125468246133776230 38776530367348886 136872866162873590 326445828084701922) (.w4 13866433232052682 124485252719121430 242143678620701846 182748640343916939)))) (.seq (.seq (.seq (.w4 98596053318438346 100841530959536450 242143365099364258 92679232347409274) (.w4 13868417289096418 10213430140276002 278456789416345610 185425362739862146)) (.seq (.w4 14717562285785710 233423752334083026 103375583032711662 96441415314248082) (.w4 13023739157351782 242144507448328570 188802396588376435 252131924517427938))) (.seq (.seq (.w4 97180019572939766 15697059785408882 291678893463241146 70375192069202) (.w4 233560890959931050 193591465636862442 127726776403174918 164174796616175118)) (.seq (.w4 4157436173421962 352769323073343282 305051394480052627 284928806967250006) (.seq (.w4 305087412196940618 80829369361973 54686369275773486 127300208752132998) (.w4 193589425449930254 242143678414652334 329545325554014750 71109657962038)))))) (.seq (.seq (.seq (.seq (.w4 299985824371376294 164174796543690258 242143678533533814 358213761935805974) (.w4 9931500164818890 9227614852810258 274230473006580654 106471343879818238)) (.seq (.w4 126876742038783750 62559740104612958 252281107154804454 245947456242523890) (.w4 128989771626647086 4155477648543854 74947542356004658 53691924230150882))) (.seq (.seq (.w4 167556890068451502 111115668274613742 242144610507230258 182750779281802743) (.w4 23441525658031362 112523231910101722 127156606603560678 251857429868389934)) (.seq (.w4 126883747365584898 75226474739077522 136867334341594582 242564959128594218) (.seq (.w4 164174796616175118 354173279110106506 97322074637964458 83114714875235478) (.w4 230359473732652082 318283407224542465 18647723670054078 125469994318110822))))) (.seq (.seq (.seq (.w4 283663840368464642 118300053352029602 260443215557232530 242564959082581534) (.w4 193592122644958650 242143364943652358 106017702070524750 62983107777601858)) (.seq (.w4 305472803745761006 260472966963727226 318283407224542465 171210983774430398) (.w4 118298004632313722 252557196207916946 246370492359087486 62420742016404774))) (.seq (.seq (.w4 106611497163498326 106049487851688706 98590169261483354 120550152353155946) (.w4 62137815258434394 21892627423633510 230324087641538562 342492381171750270)) (.seq (.w4 136870980647716958 185426157219155338 245947456390761938 126600773377265198) (.seq (.w4 186129264979027794 298863351847752855 239085438678670270 231732639038243865) (.w4 4722335883928338 148021819485259106 23715286958932449 147985625987620462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37226614247458042 286471164005909174 239049803226621606 25685757881558738) (.w4 163048539980637198 129130367460904322 148020797491977150 125894349910509509)) (.seq (.w4 108447144704147902 18510808800891530 112100839283032238 109849000538341378) (.w4 185563729204677406 70723905865587330 233563772797787150 342486574355913138))) (.seq (.seq (.w4 146863729043252734 245946262326678042 249886813176532526 5981511897809030) (.w4 338544507128446982 311663230257663878 142359279001079778 297030298214010410)) (.seq (.w4 109849000642415738 245946262199274270 141796994735345198 42865557231868642) (.w4 145850216355142174 143062437922282938 242143150408540254 9086498581224154)))) (.seq (.seq (.seq (.w4 291541501978411450 50736232078057774 346847546494223030 25685758043956902) (.w4 70723905893369186 62137858219247378 98167385335727862 130256872889584354)) (.seq (.w4 193594858626292506 242142746627219362 4722336102026766 152491918631145423) (.w4 83677157774266610 329681073454252542 111121320279613690 289572074662595634))) (.seq (.seq (.w4 249886813176535886 305303870911744846 109849000642678314 267304993868946254) (.w4 296184172477613902 93382104604412586 72137250808432575 182896537302139418)) (.seq (.w4 297317455640070078 242142647710190526 70722840698749062 305303870906108230) (.seq (.w4 297312778276774554 126741768352629182 231020731323066338 44121209311664562) (.w4 44261950848041382 18508339076464858 238762491172160770 142363007008053742)))))) (.seq (.seq (.seq (.seq (.w4 252701876485818310 72840452817225690 63264144662267638 342492445588654914) (.w4 127723134178889838 242569756570756906 354173279110111322 284364717986915010)) (.seq (.w4 242568450941325586 167691412539482003 242148360204786822 151542408521254874) (.w4 95633977429267161 330385095769262754 127024261236727954 231027976722779070))) (.seq (.seq (.w4 15551971492536211 109849000642379987 309271642295931611 169804613845984326) (.w4 252420074997620626 77760406751747090 151542524512111438 182899122872453121)) (.seq (.w4 171348366954533270 242990697589710634 25403883440901650 62700774014258670) (.seq (.w4 96477801205533498 288451934245035074 242568566901116370 289709427868369030) (.w4 6122533903466498 633591469244426 249886538295477490 313072679725242778))))) (.seq (.seq (.seq (.w4 185429030517280878 127730036347835562 311663646981923975 297030298394634210) (.w4 63685871986216050 97884836616932486 100138075290274534 240738850576079942)) (.seq (.w4 249886916336622362 70021245030957190 242142712176255682 354171569713122862) (.w4 114217887748826922 135321738723265122 133359179128832510 131240802532134442))) (.seq (.seq (.w4 244394069575147770 70724022009275034 252420453049113614 100138075290273510) (.w4 130256726892160518 242568566901122182 18514043007606874 233561148378644482)) (.seq (.w4 70021245030964158 242142712176255682 352769323021178006 91136561701424686) (.seq (.w4 18937362561206878 81983669609238290 135744157318941811 133351310767753470) (.w4 133739220329237618 92394880638714394 95774779373718110 104434802))))))))
def a17 : List (Nat × Nat) := [(1850,191585237989284334748540978566512955234718022676594784),(1317,319902813621670836866114954657968530391087),(1698,10345448382949423883625931075972119872533989770211421619077124),(1051,1575596250218567693053459525033531402908022005838706499615),(497,862823206066680362994499321439186243209974898546687877960826251239455),(2559,154160929844666812090356458369453418888260831552987153),(2071,2525778655130808356180626708085381247402451013120485867531),(1011,105325098396811567748351969310248882138089238617171375357486686212),(2169,10953135088350187814622150644047984),(495,456349775862182291141532065571235003592440431214819473305814826245302394132331721599796772892),(52,60452047049469184109174801),(1206,10060709065789256034514998280978544),(2337,21468314412554055644128199692560212718022187024431),(2104,1109271655860864837712430235805),(796,3738417350184726408031996328980857787086500634051885538800942909679081450754410349220632033624078)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 8342118204640369 112101251596484814 231023741887254042 7290554635852206) (.w4 137434042470829841 14152452221502382 7252002895888822 4722095467073170)) (.seq (.w4 7284473055353258 88035368720469753 93383465071643086 133773575002720938) (.w4 96027041015341142 83670908707342942 131809546403776830 18933273747754098))) (.seq (.seq (.w4 93382130306846482 291259154965663238 134899036619086882 124069607318166662) (.w4 231309112305195758 130254025208437170 86909527724628706 267331342550893494)) (.seq (.w4 242564860194786418 242142823747485830 131801128401407091 36950812901837938) (.w4 7251848494652162 4722095479000722 48487975346051502 131240403049025343)))) (.seq (.seq (.seq (.w4 15836762057940002 135742318992621970 133352852871126926 137293248877757134) (.w4 244393734521423894 83530948582903074 69174728302856354 254531463834700470)) (.seq (.w4 288451934245035014 328977789900754550 22166388500005390 37366552641601994) (.w4 351863048307110 42855916012897506 231309189880027778 147987605884443034))) (.seq (.seq (.w4 127726776403168722 249885090787039982 185430533966463110 70061639313464034) (.w4 53833680618849769 493468168946818 51026313863036946 239191700186006962)) (.seq (.w4 332464432279789870 348114183938442738 44828676277606942 82130673334559074) (.seq (.w4 332212754829477738 243549442735148526 336159189960953378 124488216447887058) (.w4 128989771519698730 123645513762282426 163048097674103586 121673230493222242)))))) (.seq (.seq (.seq (.seq (.w4 305475526804313254 70021382427844978 121957729050239682 105528740405122218) (.w4 72835505214005753 182051884788023966 332777641712618990 20627961505981238)) (.seq (.w4 79016683700574 44263282326175754 238761434649268974 231168452391675678) (.w4 279584342991113142 146861048888238450 121959051784294938 127726776403168722))) (.seq (.seq (.w4 4722331747683854 242144507606148906 354168026285810370 15413858231159735) (.w4 126173956748419294 116041656353623326 12315206861661374 170506694810740498)) (.seq (.w4 125474903536633066 118297145383395954 283379741118500002 289715823038506490) (.seq (.w4 342492625807546862 146868371914827262 245946262326678042 126600773377265198) (.w4 118187366014983102 145878940114428681 266913012828022546 66790368868499714))))) (.seq (.seq (.seq (.w4 62700808177911706 254667476715112174 342209119480778686 245947456178165118) (.w4 250024011611835950 91728718314930310 182899105977406733 171352726366519562)) (.seq (.w4 118299327295462154 252420393002671990 301259045870044902 242146354436055046) (.w4 100275604452481774 44261950845820970 230606000602159746 63264955509870126))) (.seq (.seq (.w4 254667837492634002 245946210745913458 125477908804770530 284926049823956938) (.w4 98484117866355534 156854595905593921 155730822218844766 126314826180825278)) (.seq (.w4 293367726238404090 9362841888563342 152639437728948371 293371922612168478) (.seq (.w4 242568450941325502 14856646251577478 352520193245534 44543434400138474) (.w4 238762491172160014 127726308219099630 46664142280429082 83671999589590490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127724023208939886 42861602512509666 48484556535038374 88034071457071563) (.w4 94936358773361095 88039032120609198 124063942237162078 92256964927200291)) (.seq (.w4 292815097139369050 231025670387340374 43980467275766194 230606000602159746) (.w4 330949260272963118 16122175660427594 86632344506540698 62700481717930334))) (.seq (.seq (.w4 243690047115692990 310263251367041802 70723695406550306 342071113454127022) (.w4 254531463834573838 342492625807547398 124491111266328330 291404372244897698)) (.seq (.w4 231305122391333602 22166903901593642 633552814538762 249886538295477490) (.w4 98447352839739802 70020119644801582 352769323139404970 103240578363004054)))) (.seq (.seq (.seq (.w4 330954956454039678 341791339443195874 73961164409472874 98026656437307126) (.w4 283382382648433734 123645273240440274 44261950845815586 230606000602159746)) (.seq (.w4 118151919737179694 186130987034545078 283420882840920770 342105039629526533) (.w4 68470826362674593 143067428747937526 25272818305145530 91693478257036782))) (.seq (.seq (.w4 123640943782595870 284933810626824134 313081351357143886 292067610702058666) (.w4 86063115277764970 93805322119612862 103375540038862946 120404844997976686)) (.seq (.w4 305339045794751654 128991571085298774 75789295759723990 255371696746204114) (.seq (.w4 242569584781237342 120966738397436750 76915612277343990 252273874228677022) (.w4 345548586474344526 5851530016130242 146864377604810398 249883570585282258)))))) (.seq (.seq (.seq (.seq (.w4 50562256838136346 298866603120984066 349669915752334530 915310422498242) (.w4 274086982305123806 24426116819786166 348114183894925806 75789416101912878)) (.seq (.w4 274229862996182078 349670813419248734 124493271534608434 4722336102030158) (.w4 147987605867929690 163055145713079466 288443378711465762 313079238233231438))) (.seq (.seq (.w4 354173291995008558 109849000814611055 25408779718036254 62139035022721754) (.w4 284927527100686342 185426157357832942 354173279055320234 120229160505642542)) (.seq (.w4 300126630562700138 242568450931760222 62559727094537038 70812507020290) (.seq (.w4 324611233798619546 181069449905504514 153760540184220942 169803664594768446) (.w4 106475299547980110 35262928291073150 9088183028885438 158405624779580054))))) (.seq (.seq (.seq (.w4 189647633270116926 4722336094817838 164318055293293119 164346346141060654) (.w4 137011000886632293 126314784251515454 274230687690859686 62565607030064886)) (.seq (.w4 245946459909332738 75227990944981082 62139035034388562 242564959128592390) (.w4 133771685169893951 82402355643489874 12315206732808718 169803673212748198))) (.seq (.seq (.w4 112387948980535298 9362098947165270 131804839036650722 289719082905830594) (.w4 231168383617931758 164316925597129126 249883274123480530 112521909126234246)) (.seq (.w4 127727966112384742 274086414417631982 348114183894926006 4722336147646162) (.seq (.w4 14394478775174498 9218522383712686 283098429402841794 151261414649303362) (.w4 4722331908902605 319868254455631567 0 0))))))))
def a18 : List (Nat × Nat) := [(958,27040010627870285813014575614559694347234546155528),(2084,22498886007064223648864763558654719172310976511009382167855109),(625,9087153386073743866055631096193088),(1800,55706911560567121531220397543815351943035117127458940121490913923052648797658568028848148),(2430,1569456540757137190047423989799335261865279013995598839887),(497,319902813621670836867812136187438706458671),(2123,1262861640924142148359073872852827063985835171991771004932),(968,2620643849189092608705149262359785256541225007),(2345,2854842513640092897903992251045158332746776710),(1347,67142522725590525209373399807157594873041227911429260309299041590756498466998709813035012),(1167,57903085191972827411668488458843483332767278638768432269307290293424584253471),(1074,149674759648823106087174146104368933467227897884565518),(947,10345730384577699733881987983813392663171801918016908018573329),(2272,411090013235424718911870183194365706649614)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44121956664023681 14707524947345422 135319376380625306 133352775396429586) (.w4 126314745596809418 48484208852536786 137439788969529547 276768605265661474)) (.seq (.w4 352296851407250 42858587482292490 233562703450413698 193591452751960494) (.w4 118294873477817510 284926844342568678 249883274123873838 124630435701260422))) (.seq (.seq (.w4 145844237826066522 82406165594187010 100139904931400322 140952921885315186) (.w4 6089798765320930 38221100802965514 90145803796424702 98026656437307126)) (.seq (.w4 140956366665751914 244116520215187390 242142746627215934 250027774010265102) (.w4 164348489213083782 80439027525291357 120971295185638150 93521974675445006)))) (.seq (.seq (.seq (.w4 255512764929215090 279303619545209946 284928953172958210 128993310679309134) (.w4 74945008325303234 96164119214360834 126315746405714346 330391224953798858)) (.seq (.w4 169804472100000414 12314717323595282 43980475848524198 289715406231373034) (.w4 171354929591687662 4722331597996746 75227990944981082 112522566257018962))) (.seq (.seq (.w4 127727966112384742 111120876879190766 136979799012740146 112526659469513478) (.w4 127727966112384742 117837692438780654 322926361163009250 14707074299795998)) (.seq (.w4 135319694208205210 93382194796498706 349672363673062918 250024011502261630) (.seq (.w4 118293662427578502 127727966112384742 75228192706599662 131275179559030434) (.w4 127301252546891537 14152563887244206 44261950838997342 289715406231372042)))))) (.seq (.seq (.seq (.seq (.w4 131244762590550510 132789842624711746 118295088109257422 284926844342568678) (.w4 249886813176532526 171385363630850182 148128120006973849 130260317240101606)) (.seq (.w4 125472700218809018 352763030847689278 126600760385805134 185427321293973330) (.w4 273249119107123142 211121306011050 180187509233353130 14431148103240294))) (.seq (.seq (.w4 4718504876123546 249884386339659350 24419502839080347 348124762394001410) (.w4 4718504771650754 164353832361984258 83953762303281741 247067373162662662)) (.seq (.w4 116751206485662578 33144698731959298 120972291840217662 9079477170276374) (.w4 193593265338522626 146867199226088914 163045860130361726 182083023475251938)))) (.seq (.seq (.seq (.w4 44551749449089381 233562703338209546 310017128404425134 7107245322994073) (.w4 93661616859579150 92957315117679430 124766100679496646 247067119751466318)) (.seq (.w4 332354609080900478 62701920525290862 25264288428266222 252272225019167446) (.w4 193593265338520630 105629156688208490 121671276090559390 127723069701301362))) (.seq (.seq (.w4 4722335989435918 146864544911789526 74806783346675962 185959425799948382) (.w4 349672174694508306 4722335987209598 242144052204999194 12318380942337811)) (.seq (.w4 44265090446598450 289717579667281062 111120710617340398 100283086340426802) (.seq (.w4 118293292935746074 242143330782349030 185604965263679394 274094940900629989) (.w4 348114931253576682 211121276257426 164316693467824554 299985811477957494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 349670813488840962 250024011615376766 106472718308548698 242143330782349030) (.w4 128148885642616738 126180106116629858 116038069996159326 185985941724924986)) (.seq (.w4 233562703404538498 157560594166124078 37507667111680738 14996984268522890) (.w4 35263375877931010 4722331690271938 16932125815145826 266205176385834462))) (.seq (.seq (.w4 329397794463622390 14707597984334166 356276958214029322 332360020833543810) (.w4 127300208802731174 126316991936405106 25270172615909710 330100056079663830)) (.seq (.w4 193595086394433282 328275854548339990 93100883040603426 288450014394648834) (.w4 163048862200435070 100277760478087246 291399106502004514 249746299033813126)))) (.seq (.seq (.seq (.w4 313076223060808854 245947456390761938 126600773377265198 118573813500847954) (.w4 92403591017204410 156293617338615614 15697394811736918 25826353493901754)) (.seq (.w4 299148095012933102 161359428262631850 43136171410267070 175008233017115994) (.w4 315852100258041578 44825051107229726 50736975042910650 348122919853032482))) (.seq (.seq (.w4 239051744660232678 4300123636965686 72100074521298266 156298268746655002) (.w4 36387721209257882 236369962460316710 72840238327732866 72282163316126)) (.seq (.w4 349669988869539570 249884334870828414 48203906173180866 73819288962401342) (.seq (.w4 144053514761602790 110415962153881134 311066944049582794 33289722590333354) (.w4 62568377163645882 125468259019461230 288443378702162570 43137511242794814)))))) (.seq (.seq (.seq (.seq (.w4 175716112346714994 121952768248188322 127727965964011622 161360862719187694) (.w4 175011166320136190 317296194799770338 89123924780977018 317717291881405122)) (.seq (.w4 127302373347888342 126312911676183422 326731028069941578 62562583149609226) (.w4 44261950838997342 233562703338212894 124492751878560174 144049743630639010))) (.seq (.seq (.w4 175712070623108030 109848665756078958 62420690585160943 299982972288439126) (.w4 175579850147046294 233563321824909954 193726516702683190 245806718797947758)) (.seq (.w4 144052221826767694 100140085235489726 74947482400525782 352760505443093742) (.seq (.w4 250024247759803238 354173279228990318 174171947043956551 12041467250148246) (.w4 243551581887987714 349670761943469602 250025072361149822 156294326007696158))))) (.seq (.seq (.seq (.w4 288443378687877210 175010964586831778 307132857086057186 247072196420379294) (.w4 125472829103868790 118298331120214634 62137613393661054 156298488058159110)) (.seq (.w4 109849163862837330 127727966006872862 161360862719187694 4300123636961278) (.w4 352760505442963178 313081351357141890 298437110654471407 96619247194015494))) (.seq (.seq (.w4 65797595534396062 15551971497677022 165999878258237226 25826121575895754) (.w4 299144818029694446 284933488605863978 144049743674412590 352760505283976126)) (.seq (.w4 242142948424614974 323036850465875794 169242188001778554 281408436953876162) (.seq (.w4 5842150088451742 279293822988386306 126600876411266770 81144054811526346) (.w4 347869783180512210 0 0 0))))))))
def a19 : List (Nat × Nat) := [(1638,1228113596884486778459071717552),(1941,47690922444035841953701807831852122146),(1167,117662314530444423024623294415746980099572959438765585619937894404),(2202,25922481501288684386452425059713916933),(2500,99152949624656102490496201111428663043621659513473367946610057220),(2224,39050636428426615828383173175618830383),(1698,1262884090959638912780570692695071200775506103073509728273),(463,23477990693476817479926717622239371286599547863071),(444,12857061550649357308320131904842326928605771056650569808756832),(827,2832514543027010809811903442466727788964020288),(2125,2620643849188727495621118126533229641311256640),(2471,11135307111283521083106377072126719326329094035364441583777550864528196357817620711749019564669814035220681366191268025122820)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 311523794450587653 161363160444375386 284930671014903930 242144189626126334) (.w4 59885142722714350 233562428460302502 299141334762595998 127724633057592382)) (.seq (.w4 4300119259550566 65239215506919146 116506221651501762 125471364507570797) (.w4 161360712563237114 242144193905626162 106899114147488275 112943739281804086))) (.seq (.seq (.w4 18507510432992386 43981811583352838 233562703338212894 284933488603503026) (.w4 144049743737589294 100140063989504958 189609928958219122 93382211976365798)) (.seq (.w4 330108302568656390 284928953083305714 242568450790595406 75227990723468226) (.w4 126180282071484498 12316435322178854 230601525029047426 238764978121671914)))) (.seq (.seq (.seq (.w4 233562703450415722 124625333154288910 175150860229739750 249883806624189998) (.w4 189686339585114234 108587792101215433 125188360342282678 123079999552950986)) (.seq (.w4 295626385266114594 6272024527053118 70413861856934 14988987039154190) (.w4 7117583309144482 63266816199690378 94648840781634650 9079494409390686))) (.seq (.seq (.w4 349669988855127810 245801822491451442 124623177053051726 156298487798763742) (.w4 291404599799384146 108722958969669890 288443378719853730 175010964586831778)) (.seq (.w4 323031039309454050 25830687242521826 118293177159459434 311523794395268838) (.seq (.w4 299141334762590554 116466059201807422 352762614112913214 174732994288230306) (.w4 250027773911831018 354173279228990318 338264381087977195 127300213028491610)))))) (.seq (.seq (.seq (.seq (.w4 349670796314609314 126602066117203330 175014696913408490 175714694914312994) (.w4 175151538895785354 106583787310222754 263118116905225514 242146191028592694)) (.seq (.w4 103375479870790382 305437719252633414 75372314572169586 81279518125105699) (.w4 82263065857171530 151931283458952258 265501742198752150 156298440523186442))) (.seq (.seq (.w4 33289722590339618 298152371345884090 289715406516978914 48212912932985326) (.w4 122798821020210034 124486249196359062 127726776366735266 144049743674412558)) (.seq (.w4 242144189739899834 32307480744994191 325038587553058306 68613410467284870) (.w4 62418998379350278 106611909517181194 62568261395616090 175149150832757050)))) (.seq (.seq (.seq (.w4 123641747072290258 289712000497683234 233561148378644482 284927441144587774) (.w4 242143773058341822 85081168771911214 322364532202472370 238764209387931634)) (.seq (.w4 336860102791207406 75375368497073694 284930550749663230 175012429081415122) (.w4 96020336658160354 325038535906232750 85077093876171706 233560916572179982))) (.seq (.seq (.w4 175712225278885890 175746224424555374 126596521236695813 175711224652006747) (.w4 156290452008411754 63264539795458034 107033872874145518 124492756271958998)) (.seq (.w4 238764209274166094 127161245141768686 144047119605375018 175151702104022946) (.seq (.w4 242144181042357646 342389890461803202 115799274107509993 48206474869543805) (.w4 113930035808899926 106612326126787422 334048226398897894 98729326183915858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 242568566864681654 12323371539696418 233561148378906634 161360871423944190) (.w4 75368457770438190 289750693908123646 173318687235834089 116047570635788510)) (.seq (.w4 299282145359106938 169241895759717206 70723837151484682 283519499331766574) (.w4 342064361910770702 289716922595485190 175158251873964378 351863068885246))) (.seq (.seq (.w4 233561148378907890 342210253340219826 134336992869557646 161359926531136450) (.w4 352768068880110446 242142746627219362 349636661005064942 38217282607454650)) (.seq (.w4 257766493127648026 238624352252530082 316209341629537218 277748463426800397) (.w4 126600760490919738 308431790520634234 74530329404314378 99995916154898706)))) (.seq (.seq (.seq (.w4 126600760359324438 96619904334727959 88314880713498014 259876894163142962) (.w4 268185748775043550 183039602720573982 99855256045036094 153897158650564070)) (.seq (.w4 235812853676703882 250025815496530598 43137532713435270 493334985376530) (.w4 633552787408562 33996644194911926 175293139564953606 38216011379969550))) (.seq (.seq (.w4 99677561392929506 304347848736967822 124201600284952398 98586844820610870) (.w4 124486103150167794 185712764666978210 126741162962911410 36944756953386034)) (.seq (.w4 33996644194919126 60024545259231790 493725936979470 43136184202626738) (.seq (.w4 175296408024721194 242148402997826810 118573813267539794 178809897645968058) (.w4 28081825715653070 16961270465757386 261706481504947678 125468246133773394)))))) (.seq (.seq (.seq (.seq (.w4 163193696958218502 124484217710903738 240457324144040566 33712295964908482) (.w4 17522008445354770 60446770590057150 189506380507716006 230467212845843518)) (.seq (.w4 35684149547441938 127723134061445126 150661321678324778 48917042579177606) (.w4 137154448559119518 62603806456750786 7115229769957857 153901281805796050))) (.seq (.seq (.w4 74947692825608590 231163233852655706 15137820755302822 33988294580175550) (.w4 211121265508934 150661313144096438 257761738612999370 238342799971782098)) (.seq (.w4 4722336042261118 137154032112571642 62602552430631650 281164225269802501) (.seq (.w4 109848665622519509 70730099387959487 71433785497848606 107315188983204558) (.w4 116604245472125322 114493625675751746 245939617804782386 111115303045896942))))) (.seq (.seq (.seq (.w4 181202370550598451 6122091498381378 114775250873426026 297029112845110466) (.w4 63269088315249370 97463959933624806 278315841491241794 231447324574292810)) (.seq (.w4 111115599371766650 79137511769707786 257623303242845670 99574897701882630) (.w4 106048950971599054 257482243667856626 252697237829386686 342492381173586962))) (.seq (.seq (.w4 100138075290273982 235809525181388042 316175346791815850 148272710208787318) (.w4 103380380587334370 267190635059906751 309700722322248354 80293191748749426)) (.seq (.w4 76774943553030722 81278014865475710 62418998142374666 107031575122870810) (.seq (.w4 33151849782250462 183036905652428982 98738199376764866 245946262326680246) (.w4 355608592721320686 0 0 0))))))))
def a20 : List (Nat × Nat) := [(2184,1483627810819899948245464592926706003561630384879124996101),(342,1138981309371623617125110333580),(822,23386869871739641161606371745090603360213215092832),(2224,4766923392141920877488180319289408),(2246,42706013416844504797673278941295796241),(1973,2854823456830421479656514095031483984776355952),(444,42207755789563220885573378836894646336),(1997,2854824816962968161619617068646484435701645316),(199,49328535102431447428790124839817167545323844862064),(559,12806728254381050433941628572332417317802240136755432982306833),(2526,307624264984233738249379882486468863625740417183386496214344233301747646087560178759962451996)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 242144198428267769 99265966067486158 18934425704269646 98594472701009338) (.w4 62138639893602022 106048951012624110 148274140317948654 96020160497654498)) (.seq (.w4 72130172624898654 282398607516306890 190038953131711918 296042262503170810) (.w4 311668753734376670 72839808579209786 113789869313695914 70723137056476114))) (.seq (.seq (.w4 101122829647808562 242569554705843942 242143373636344498 83566038480263598) (.w4 334746386043177485 71884521955205702 44830011866029961 47359120703558618)) (.seq (.w4 153903704412718394 62701807750451978 311666271142879402 30329506442843414) (.w4 23577349739844690 15692635838026006 25691929800281646 252701863484527478)))) (.seq (.seq (.seq (.w4 73820495672017263 27066204508331162 197949860961125186 200345911565555214) (.w4 202597771510355530 204005189345678970 206397812549031610 207242280430147322)) (.seq (.w4 208790418572908302 93526458561926974 356417906324472290 238627685253058838) (.w4 231309112524741286 205834871186725298 202879306619885258 200627420904101494))) (.seq (.seq (.w4 198375565254006326 128884287057597959 272679839362516290 31356609411357290) (.w4 71011041562790873 31319887507688266 18929907480595910 308713266343255482)) (.seq (.w4 248478476006790742 213997855969843070 216671958446053334 220190490146838566) (.seq (.w4 223146080484923530 225960916153735386 228635010039617834 256078863220283758) (.w4 197809089055103358 213293653117834730 243131435210839486 217656472305862478)))))) (.seq (.seq (.seq (.seq (.w4 254531463834703262 342490637362732038 220328427444314758 8805668691182618) (.w4 42574539826857094 30611535466923638 493665704542898 6262820379492374)) (.seq (.w4 5277834060038330 128142962787681342 124486103150168254 235671403327065646) (.w4 235390065895217710 245805284262746862 238626572859021534 230459546299213322))) (.seq (.seq (.w4 316175347002710438 352764181935230778 313075067770444738 284930550960560866) (.w4 183029776076675703 121245528860327942 82403730291757834 294643958572715502)) (.seq (.w4 271983719888788574 242566844447132722 148272710208790326 328595546327948002) (.w4 279022170522718985 121247379991237714 63263457441023854 106893388786632446)))) (.seq (.seq (.seq (.w4 279302704933309398 175295944351752098 242143687210635382 276727044001962678) (.w4 309415158724363446 254667476681821022 127439752290569066 22026716447441946)) (.seq (.w4 212190746313050 291960097839841282 328553146205668414 126597268682509046) (.w4 137154032003652130 188947708388252054 158549476022620278 114217887748430562))) (.seq (.seq (.w4 183034633493744222 18798554628686334 6122087186236018 167838364933095594) (.w4 86627753122795050 169807367037063446 112528939897784070 244392544851528402)) (.seq (.w4 148274346587397862 109848665746119078 28119702966701142 109147104171727901) (.seq (.w4 99575108158688006 106892027282523990 104360406094646230 111113103998257906) (.w4 127725053949185074 158547835243793934 260294703072647906 287180645355168598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175292426640621898 242143687211424170 126173724795633995 120126990504364510) (.w4 240453845107018334 286190976659721810 42573461750751202 15560402378489862)) (.seq (.w4 120972291754985815 244393734521423894 247247985269874442 12182526598258361) (.w4 291960102129435834 118299490603795639 102253728890037078 124201252521050782))) (.seq (.seq (.w4 183036647807976630 36947479796975958 27655287997014742 35536836455105566) (.w4 5840788302921734 48484848605536362 254531463834698526 15561519383387142)) (.seq (.w4 281130166220689818 127726776403168722 148274140419264014 316172533588237250) (.w4 242144516087942970 62568579239322306 87337075772267127 305332323972358394)))) (.seq (.seq (.seq (.w4 62137523197381758 119982387575197050 111115599398636130 82826784569330275) (.w4 189935026785028702 29203911619973794 301952562602380794 14567204084056874)) (.seq (.w4 33425370687930370 255516716299260958 284926844334055762 240457328442678094) (.w4 137158331050692726 124624955380142966 74947550899933462 327714584054930038))) (.seq (.seq (.w4 100140489191265666 354173279228990730 248616275837622955 112804788725550030) (.w4 62700447381261274 277185479146669806 102811920070417478 109849000761694998)) (.seq (.w4 245946262237809438 175292727486651118 354175443826447518 240592645576533802) (.seq (.w4 13581522000583339 8805668983735322 37084699716813958 493665707426482) (.w4 6262820379492374 291960097839841466 240170003518522430 123225672066865582)))))) (.seq (.seq (.seq (.seq (.w4 235672107701702190 188940222231288366 124627231547533098 74947550899933462) (.w4 242148403043048054 114217887666120530 18791098518410270 6125175267723014)) (.seq (.w4 193584585111574962 922561358142478 94649854463124646 248621837825018518) (.w4 97464144796783322 245806718833067750 124627231522364142 242144631992290354))) (.seq (.seq (.w4 102671268485700427 124203683472543062 235386015556768850 104361686016268846) (.w4 124203037974170866 102389858108777526 171492067740420114 116604838089136538)) (.seq (.w4 102811744127751550 189506084043168586 235809525291486674 124632694587068534) (.seq (.w4 158550287612449046 250024333731104850 42400225535530234 356418816701432138) (.w4 230464687586091734 33989346839043858 24278348476514930 774071251436098))))) (.seq (.seq (.seq (.w4 6544484334632966 38210384860217514 240171579792753370 74947409243611798) (.w4 62565087217125466 235387312716320570 185710398221523498 352764280560622530)) (.seq (.w4 354173279228990326 29767497307429503 15836899536479794 126597165475497138) (.w4 9219274030613683 126072943369719294 49752469523733409 350369823646220958))) (.seq (.seq (.w4 122377046517682586 240034982826937942 123215815109450414 48907306080998786) (.w4 10064506415023306 60024545265648198 633814780412606 126602366703961782)) (.seq (.w4 150661321678324826 42615664254065822 82263881870156621 98734737732209730) (.seq (.w4 23547535199504178 344041979390657050 124344725630160330 100279233745197614) (.w4 123223060719274078 350369823646196079 9959 0))))))))
def a21 : List (Nat × Nat) := [(510,42373909276660864686835178604850290828),(2193,319902315445237578669494877472912992993370),(915,114852675792889672658288700),(82,68307523236064228795986011045350550209240729516258194975064762484800721371141),(597,20097387102108784930409247935518734963436412846085),(301,20097387102108784930409244610382426203998954569733),(1695,4766923392141920877504672993706048),(895,94905289043714863570083869),(302,12907278351808251444157429590061304576334800844617630060109840),(2139,559572516141456102179735573640281188898455371567979823948674031989760424811945998),(2489,15769906484063343101861745430444846053936778348345572167229445)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 30752169907005157 150661313088127558 278555299938114718 317717914464880358) (.w4 190069128484947290 127727965960340038 48913907393301238 242144198273080478)) (.seq (.w4 57919275830447674 240035175999802230 98031431532911278 317717918878729966) (.w4 171491999186625362 23574300292613510 42582279457671946 16264755569041594))) (.seq (.seq (.w4 24700573851648430 634407526007070 60307858448908302 48907593751266986) (.w4 245947456302285758 4721902195510830 100279233745196282 240598126007617630)) (.seq (.w4 301145018632703406 31737237835293717 9222190462209534 183038799539667886) (.w4 62420553091189518 294635828199230818 300132888170273886 121957333792005890)))) (.seq (.seq (.seq (.w4 193727130768843118 284933810734959350 237920587613674318 188947708264518518) (.w4 185710398072097570 237962716947489474 263109505544429725 62427343273792266)) (.seq (.w4 124211332756216842 305471201972127638 284926839875241798 75367985316567886) (.w4 22025724049167518 60446770591105454 230467212845850810 35684149547441938))) (.seq (.seq (.w4 43139937919631366 126594863311683718 150661321678324826 16294137631413498) (.w4 330947814078092369 336441467960887014 252420392775912682 103234308839515494)) (.seq (.w4 125186620986822038 245947456178160286 33708928509481078 294778579950961266) (.seq (.w4 279863528895743002 212195226354630 4716022386329258 39199253875590186) (.w4 257765307741437966 123645273187357558 252420392997388915 49755935775065762)))))) (.seq (.seq (.seq (.seq (.w4 158541452818187658 313775357991649742 37507737055730070 493670037652422) (.w4 150661313144094726 124490174728438986 126597268687495074 188940222136523310)) (.seq (.w4 100279233745200938 313076210278008926 127761716026612450 283659867466958757) (.w4 189506380369830290 120692589472357090 242141986415779558 190033932292528878))) (.seq (.seq (.w4 153870891907883786 273109031119948230 633333741716250 318278815631475322) (.w4 124203039026258698 97046991610651226 62137819554843942 107034109095118598)) (.seq (.w4 235813064231422934 185706837612108466 231309116821279130 23573531469584943) (.seq (.w4 330989487872868974 260016330194487781 493322117128178 32299921465737218) (.w4 116744596595483478 175295880006407250 87337027390511842 181207249597435054))))) (.seq (.seq (.seq (.w4 126312907294839890 275918369370217138 72834225137459070 68189471424056610) (.w4 62700481739949998 278311469251102438 105767407496273674 242564860298595270)) (.seq (.w4 115761422781448326 254531377961834926 189504507922029586 336438199494317306) (.w4 100279323891403626 121959485698022406 75369449983905326 284930550803667582))) (.seq (.seq (.w4 25271933644380898 189506165857391370 121959485697891338 100277760629739054) (.w4 175293066716843450 242142712329999518 245982640663373650 157703985928672641)) (.seq (.w4 327994627707867526 240879326150328402 51158267374968486 43145332609975986) (.seq (.w4 327994401175182274 48632058577879482 250026059059659710 136484343430584802) (.w4 312656175209845709 250021919911776914 233142307602366466 79729738433404582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 312653430894430438 25403883404339006 245239890312629742 255231320026323766) (.w4 123223455920233546 352900903511204710 353430164888037170 125186582214674230)) (.seq (.w4 339394136502275502 112244059104942562 23574240233462710 60306028815655782) (.w4 193732276243826355 15551920044841966 15131120409579910 60446757691655270))) (.seq (.seq (.w4 245664774254823082 66642347047456294 352900903592984694 48625830985272730) (.w4 327155065904243558 255094461034728914 112803134978197282 77057054139943074)) (.seq (.w4 310822623636425422 111542910135114430 254251706709903094 33714901737901654) (.w4 250027786842088982 233138755700987266 39628071128768166 60030450806233578)))) (.seq (.seq (.seq (.w4 7538748021349314 191619907960374638 276064698928272706 352514206413653675) (.w4 172480906825635201 250026059172254490 137891761265646050 176703031476295041)) (.seq (.w4 43141856804311946 176000344584951114 313635475002137991 8656590453541402) (.w4 73751052620922 349241488575898654 192600281504228902 249464815467435366))) (.seq (.seq (.w4 233000676760820674 254390408500550106 107736460847286538 62137974144173998) (.w4 108159729842719726 127166321817494098 4160451292111490 175992996000239086)) (.seq (.w4 343047647230727527 193734445100238518 249746303393137866 191619907960374638) (.seq (.w4 265929366383695170 122656468589024138 127167086160585266 254813003239329366) (.w4 309133181028338650 284930550855049858 50603448845110131 71775381685506)))))) (.seq (.seq (.seq (.seq (.w4 312367639550039214 136446470503596990 240882195300426594 40014615909572262) (.w4 250303188875018258 38356877644072338 233138755781985566 11897172199575098)) (.seq (.w4 51582271879186026 75930651830847726 171913344083891298 331934496741065266) (.w4 50603169657849098 71457572586766 270999974633209862 48062880960808450))) (.seq (.seq (.w4 190916233593559666 4153287395448122 254390408521130674 62701937719843922) (.w4 107454968659774454 309133193945483406 310822623792795054 128145424045382334)) (.seq (.w4 33717289976827294 249324077875535154 319972591843089346 40015294612183514) (.seq (.w4 233414969445253138 43137069006004686 249746303393138026 138138047575166810) (.w4 310822623868823242 122656661999524542 127441680602539959 60166850432540706))))) (.seq (.seq (.seq (.w4 75927885759188738 349247922148540418 134062926672635430 139123248648752854) (.w4 319972592031177674 276063698239166942 343047647230725999 193734445100238518)) (.seq (.w4 250029886941758398 137715856584809402 25685328341176150 357688155642200782) (.w4 77765247181462614 97322324792379110 308007934016556034 254813003239329182))) (.seq (.seq (.w4 309133181028338650 357728206412784258 349248398852949405 177264271964702030) (.w4 46092697995385794 193690706266757602 250020279095338122 319263729084734394)) (.seq (.w4 233139279650390703 156539376463449842 358532636422383394 72685933105990) (.seq (.w4 169519763190652042 250025557739508342 129135070361490818 87048913514959571) (.w4 33566906894586714 43141952525766150 322404474 0))))))))
def a22 : List (Nat × Nat) := [(730,23386724900560635484226535957232038528476815376480),(2242,84411170611099009705262180392986632264),(2351,28912940126900720217730032626118541317),(1747,581899828142324325864048230464),(1121,62267206846512375685185564),(2330,329426731318957066224420827177452960981009),(969,62267206846505778615418896),(2504,1020129090412454574280376795275),(1222,72543150154265010130255916),(979,72543150154249616967467024),(1250,72543150154266109641883694),(1889,190088386348016334349314817502433595492721496565350431),(732,1557183853327472130369819838999708586235444319714558935104),(2324,1557169635656722629456187670448943491975570745461037334559),(356,2819571882016194474822932824973329),(2541,856074579998682156725127944549653692759662506120379919226063546605599),(171,1557204060962570695593967714123253724885248895954765209617),(955,62267206765440985322602512),(1204,28984593564165801871443574304699227758567476295123765338391916419010322850472129148759755229516628008),(2459,3738236044408146032712200802267131884986904278136403337069899631996363205813629490444670450409478)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169385197289678445 175856879900758642 25966240571790034 319267096197795310) (.w4 308013272656717750 256357275767743570 254390786478253866 74101240646671438)) (.seq (.w4 77760750172179418 97322324792379110 107877206916533250 310822623792800338) (.w4 103134089982712510 349248076730400933 260999499668957111 250021464651145182))) (.seq (.seq (.w4 276067499241839546 357723675326751842 57774506358941233 14848116454662226) (.w4 39760657595569102 167276437341674634 249605574251582670 349245989376302018)) (.seq (.w4 254250061854218714 62137974315883582 108159729842719726 127164745422152274) (.w4 58093300520788610 60457220231988337 43141952486971882 186271763344989122)))) (.seq (.seq (.seq (.w4 25406542213744242 54124480048857802 318844510162200366 255094473802589266) (.w4 62701955081768070 238205958187715574 353049715538068414 284930396301364766)) (.seq (.w4 262379847518716022 262129484089722534 262450232499050978 233421373251069757) (.w4 250029685218550630 270296075890170558 323493125280432858 4161739887023278))) (.seq (.seq (.w4 318704206572880830 310822623640758066 111542910135114430 254251706709903094) (.w4 71573801968723 262129484089727946 353366649936615898 159111979372188437)) (.seq (.w4 276064213595919674 249747140758250491 493785955771926 233413302684286978) (.seq (.w4 327713153925192110 8944044240051919 237776006196954242 159111756065342146) (.w4 250452249834231098 250027761125235658 254805349697920718 324093252398684862)))))) (.seq (.seq (.seq (.seq (.w4 139129476253425177 232996824227584970 139162616406809050 59184033059898829) (.w4 23573746418648714 24701265612572122 492591946727430 39900291313763430)) (.seq (.w4 33712540700976662 4724444743664842 131386067031890882 324052312641572702) (.w4 6695906929648738 75846983025790 343055472660645998 250306345505198778))) (.seq (.seq (.w4 232856086739229618 96163612614269410 183735636544784922 31877258016920614) (.w4 351845882209454 233423593457124450 191762449536456066 159249181978202798)) (.seq (.w4 25122417073262894 125477472028656346 40462232245014831 75927877241078006) (.w4 134062926880638050 250305636809903830 232856086739229618 96162968369175010)))) (.seq (.seq (.seq (.w4 135884890503973402 31877258016919306 351845882209454 233423593457124450) (.w4 133919341822416258 138419329272319698 25544625207578442 125477274275745614)) (.seq (.w4 75648695720813562 254390799453987922 77760904822725714 97322324792379110) (.w4 310822623840898050 111542910135114430 245948194896938742 327182622233664570))) (.seq (.seq (.w4 233142432208196993 250020279318128443 324087355480544134 311246867753144673) (.w4 775281615280610 280708043734066710 249746303099934082 175992403424383878)) (.seq (.w4 74952601828271018 323348483408070746 352761660742247506 245946112026938910) (.seq (.w4 312513276304531362 157841257458246374 256362721803832710 307620845913054282) (.w4 257059421294758373 167272069153890094 254390799422400318 90989506302549074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 209212643923265722 211324913136637774 214279343831848838 215827280112588570) (.w4 217234633522353930 218923453319419630 220612273116485334 222301075733812914)) (.seq (.w4 223567670180517506 225256481387386458 226382355525867078 199222193528051242) (.w4 198798211586398542 267056864124541286 75232749655107434 128706119168362598))) (.seq (.seq (.w4 2885284085695754 22870535815370242 282255065293852166 224696512138379662) (.w4 270850668622190054 43700693146342874 45248496236953890 492592129179826)) (.seq (.w4 195133745264924082 194294659144820246 250027761125890270 25685358300173706) (.w4 216812914998840814 319977462522123650 228353689686710750 255094456728230966)))) (.seq (.seq (.seq (.w4 111537846208367110 62139073662356846 97322097130802158 201898383258356738) (.w4 255237436145082022 299568787138088478 242282878354787134 310821889382747606)) (.seq (.w4 196402422997916350 62700589261195110 124489814193540086 40147493816959094) (.w4 233413324472778774 249746303276359646 128004656511623135 126320487992853582))) (.seq (.seq (.w4 500864059507802 8514882194178050 237785596785793586 249464836942407610) (.w4 248761978339791274 186268374453258322 111542240092168158 127166321817488750)) (.seq (.w4 62983116546969170 307585584219753466 284930396301364082 309133181028338650) (.seq (.w4 69605453331110734 245101820010859887 257060267403446490 353467302391521070) (.w4 254390786478249138 186445748180163662 257059468539135769 190634174436417326)))))) (.seq (.seq (.seq (.seq (.w4 123223455920233558 80152432776877355 204849630307388846 257063205276685962) (.w4 204319409216329343 111400686534465841 202597848736667974 224131315921262878)) (.seq (.w4 221316480252057806 217938673154463866 214983095701542938 213434686975186638) (.w4 211745862882891498 248056160647190274 209775580993885974 208508977956984622))) (.seq (.seq (.w4 207805337758930774 207101667496500114 206116543731799946 205131497276645654) (.w4 203583436443162658 202176117392611410 200909535830677634 200065145259628722)) (.seq (.w4 199080025789896918 198516736554113290 197673454112938226 45253122164327678) (.seq (.w4 195976967750484146 343053591612556398 223285980484147218 194435899157191146) (.w4 223989637805316710 250029886947006506 245100153736600510 75648695720812326))))) (.seq (.seq (.seq (.w4 25122417086636482 214135780173873882 4153789756409786 226664620894784978) (.w4 228354385466956098 254249671032380470 66781899114748990 69175879391579270)) (.seq (.w4 77057054139943074 201898383244331726 255237436145082022 101269764985523742) (.w4 124630439825311486 240881696851436070 107736460843360162 89268695379419730))) (.seq (.seq (.w4 135182495850891602 6689181900407734 43287654942179726 14849138616894590) (.w4 39759545199034370 250305636809909782 193732782962842542 327711040751081946)) (.seq (.w4 89159597737021083 135885895475333726 352219797986958 193732276243858538) (.seq (.w4 131945615371082690 248757395588452170 75648695720812326 124628988152979906) (.w4 254953736522506790 286493190 0 0))))))))
def a23 : List (Nat × Nat) := [(1864,15895436148845963255248440450880982620272626638862),(1971,2297254451118213126490206855253029783955685382),(2510,356568745692684142641429086225),(2302,2297254454773853860514786078008815799645765663),(2211,39881018555057958488820127149987201041),(732,23203847606889488255527911170722439779320647450688),(2039,344181788627964477382143909902),(875,975568387264955642633350398091),(2185,558207543377019786516096483682536124850444941172541175657688616561537996799605492714324885551)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 296326718188102181 310822030888602586 62983116363997506 284930550918614010) (.w4 89131402450115302 174447971622783514 43700311105012110 343048841194701222)) (.seq (.w4 249464806877503006 311246867781852098 242424122807753178 290836671990109023) (.w4 126172139872651870 287183243804218202 351845879850158 233423593457124450))) (.seq (.seq (.w4 152074477820253570 174449483542368606 124625341900459502 105912551595511330) (.w4 134483949513940774 296331923856499686 310822623631707730 284933810735228002)) (.seq (.w4 96764803803192394 110974952083884550 62983116368316150 103132900335619066) (.w4 25689086421967785 345440884712607214 4156263506060730 48766147488455130)))) (.seq (.seq (.seq (.w4 343013503414240218 232851383838769426 5137324221310395 127300220399485046) (.w4 280844903114280006 25126136487808390 13303581859316442 5982088466604102)) (.seq (.w4 2182490095419398 247778980459644266 249746299033814074 261283637651904990) (.w4 242427717715562578 112804354886933562 309133181028338574 352758641571339038))) (.seq (.seq (.w4 124623525080630235 262123574214692955 271454541215768098 38360906334412077) (.w4 149685208805876906 122801754459148454 129128954224905630 232998026823015510)) (.seq (.w4 2185767091769518 149676846753286247 5146820407791574 9088122881114278) (.seq (.w4 272118229526581134 348395719066066550 142075523276545570 254953736431669422) (.w4 107454968653220826 277048852067975286 62701753076357918 348438591647058934)))))) (.seq (.seq (.seq (.seq (.w4 24419090260893765 48775909913854122 230879916449661494 249887040619746694) (.w4 242429019177819066 233131776469310522 122803261103643102 339812445932521575)) (.seq (.w4 238480281758015266 250021310150940038 149675811407207354 125468254770761910) (.w4 233131776469313198 296191508284221103 281267102688546110 241724416820452426))) (.seq (.seq (.w4 241755366231448286 141239151391612821 41736041973484418 33992684339928418) (.w4 34270783191057634 215034088326130 146166118847152130 33144698567852202)) (.seq (.w4 250309906128506374 96764417262557598 104077797247224326 86767013165991670) (.seq (.w4 4159209922955982 147286117446916570 309133172437878746 95885019493112910) (.w4 270289166109183306 121959361048553370 59883978794831418 142646470624084006))))) (.seq (.seq (.seq (.w4 82861711049691114 119419411779626301 141232597257096758 254805516905162650) (.w4 90285360170343506 62700975676393306 121956148277087222 254954255887044550)) (.seq (.w4 107454968653227166 35012361033818706 146158615488434153 329540683833737758) (.w4 493335222231282 241867843044836462 193870226195815134 270295770941856226))) (.seq (.seq (.w4 93389058393967938 96767908847751226 112803117782992954 309133181028337874) (.w4 4161821387725530 14682769948741002 9078004259686010 19915426528825262)) (.seq (.w4 347277430003800962 254249670911001570 4155043762342406 147286117550332378) (.seq (.w4 309133172437878746 193865957019163726 35012339538404510 329540683833746717) (.w4 247772929078403314 24287698651907370 5840788302921734 34977833589735570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 254813806258097698 106752140375825130 232850301285762806 142075553317722590) (.w4 107454968653221978 352766303723266642 233141714897010750 5136924772959203)) (.seq (.w4 2188537311077946 119423870176500227 146158731680222438 106752140258247890) (.w4 107736460840863954 344359515021582930 82863106914061421 143343981685443057))) (.seq (.seq (.w4 125186595057766458 82828579630554570 141230346808141370 34975561586118542) (.w4 147289385984000062 254953736431669190 62701993562676306 107454968653220854)) (.seq (.w4 329825689382232658 348399374229897334 245941906996799274 13308563062890402) (.w4 211288791385122 247768956032853434 38075407132590142 249183344785300418)))) (.seq (.seq (.seq (.w4 329826063044911010 352758641493216114 103625581331945954 242288169936031266) (.w4 326732697546365726 71380217561502 119419411750397246 32167597807963686)) (.seq (.w4 265782950772671662 75226474726494126 80152441442470786 110557142000666734) (.w4 143345484943531822 255231234168131742 255094478214208586 112804354733574202))) (.seq (.seq (.w4 107736460840863954 107454968659773402 309133193945483406 142676350626234486) (.w4 93382100328319465 282671522518077334 265782761793060898 343056190136845422)) (.seq (.w4 37233937189244454 19915843124920326 230879916251356034 249887040619746694) (.seq (.w4 25122417045871546 121956638016340698 233138755700991662 106752140375825130) (.w4 309133181028338574 4161821387725530 245941906996799274 19920270170496930)))))) (.seq (.seq (.seq (.seq (.w4 148981057679861394 122656468599771282 141933883828145558 122407746935922034) (.w4 133353140597624969 9087444497671086 264942653307295110 272964728022080882)) (.seq (.w4 148970809916981250 323632982294863978 274376037984050418 106757165488082326) (.w4 265646340749069446 254104737239604930 33714387423403710 244257816067245422))) (.seq (.seq (.w4 25686900308477295 107736460789485038 35396802290623058 91131430118826310) (.w4 308153009372077202 66219249797238758 107736460847287430 259034728444273234)) (.seq (.w4 265225713255258910 95881209735226526 270288861175811402 2044487350718010) (.seq (.w4 96767350732820454 309133181028338822 265225713236639862 93387811568723102) (.w4 143209820035158070 242005492202277382 110558777497587650 124349527636387606))))) (.seq (.seq (.seq (.w4 254953736455916482 104078815154478162 4161189902485238 329825758117701418) (.w4 110558777285512586 112808881782335254 259036781313984246 351748913013660446)) (.seq (.w4 32338769557521302 79449067695181877 15104832195992282 272397840379086046) (.w4 119419412066796462 127438781652471350 352059386476175626 124625333251539202))) (.seq (.seq (.w4 106753183996644814 107736460840864902 259038112657384018 121959099162762014) (.w4 241727370563128890 7111699325979230 8806562336939294 493785985778822)) (.seq (.w4 6544484334632982 124060575145984166 105913049676844582 96764803814858554) (.seq (.w4 107736460840864730 77057054139942874 309133193945483682 323210700900342714) (.w4 233420174758320622 329825758117697962 323242372014709159 0))))))))
def a24 : List (Nat × Nat) := [(732,2509114261404429044414451351446842282718330944),(2414,705087995755519429871338998230916781932555),(246,12153903543918672159807792466413254248490360412349717270618129),(1046,8275757970651956482692740542619665),(1928,196021586407299548560986645387792777068551),(537,42207877506309507081143225003449630882),(2467,330762485520372061988697511251861566226261414166773766),(1664,23928416309488737182803764759958241291),(736,5352826813734381442164894685554217405291585676),(2475,168383807729050277739259375371305891439447542822461457),(2299,505216754430614444089473806609411051821647707221152954832681913317748238935806191187785818116),(347,856074579998682156725127944549653692495991173716457581690281364021265),(1828,5531194637777585337148127574250459415851540544),(2499,745940491412154374753661326113385046704186),(883,57676542266515780512057752364342116295979725390681781631139899295938853871620),(1641,57676348987279491326101802365284143710697404262996107220773136930558571560965),(2296,77078282184794750269227084)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 286200418142326837 326722364949857198 14567535102592194 291967876025483266) (.w4 247775398554437714 254249671012456942 4161189902485238 259034968984850370)) (.seq (.w4 143172338908601118 2048650076686914 5840762779667890 127438274916450306) (.w4 254953736292605294 244257816153234130 127446876587265986 73914561535362))) (.seq (.seq (.w4 33143857076441142 260726073702157830 111401811720210514 124346117220402530) (.w4 74106046695019910 111537635754970074 62137759430280950 259027474307419118)) (.seq (.w4 265650103268743966 329828936197803402 245941906996799274 70735022366626) (.w4 33143960091565978 127441440096986894 265790832041206026 75226474726366450)))) (.seq (.seq (.seq (.w4 80013821334326742 280846084079814886 143204743126649966 25122417190310026) (.w4 121953365251261146 348403746536883566 255236130622211034 106751646455372874)) (.seq (.w4 107736460840864902 77057054139943074 244259345037069006 34734480803046558) (.w4 271281423995965037 125470359353368850 321236746954153590 254812977350118818))) (.seq (.seq (.w4 90290883645610730 242005492231638150 19915417727343390 250024127567566214) (.w4 62701955081768574 131104729549310966 343047634345430115 37933140729201698)) (.seq (.w4 43139444064191774 249745779225857678 233137565810491526 131136134183852994) (.seq (.w4 2606424566337133 257347901409402018 130400397695192690 93382869316313655) (.w4 129408195745091182 281267102728002946 96764803814860586 106751405783713850)))))) (.seq (.seq (.seq (.seq (.w4 62701727264607366 242005492416187382 121953013164215906 343014706175217266) (.w4 128705659638842562 93389058067857422 1200235055087666 129408195713107154)) (.seq (.w4 79449067467114578 241866807734634230 129552828955826910 352758658676627930) (.w4 250027262857118686 271238587113999994 95916191301835922 242428907282828618))) (.seq (.seq (.w4 128149259290090574 119736140069018706 14148084099654505 343048935722655006) (.w4 45389066246491722 1901354118348822 339810702141751302 129408195713115842)) (.seq (.w4 127863661156567122 124484569867427630 112804354733574846 62701937740941522) (.w4 242005492416187382 249745779230579486 19915417935216774 250024127567566214)))) (.seq (.seq (.seq (.w4 329822274771551594 45389504351602747 39618992647906838 70375233750742) (.w4 249739800837293090 493700081813207 127301007476981830 42863127474939414)) (.seq (.w4 34840150004272678 130400913187739014 128707283108798007 45539226896633454) (.w4 272117061198610438 74102275539141686 19915842930544010 4720622408106974))) (.seq (.seq (.w4 232998533624437698 130537974184090074 352759573393510002 90290857864142754) (.w4 107736460817927130 329825689382232658 261948710213585778 39900343136092434)) (.seq (.w4 43144902964477966 124490763228356390 144333915955338294 126173891118471586) (.seq (.w4 344600131861940830 308849013091935858 119701118720872410 106752140229156666) (.w4 110974685770484870 241866807734634230 193872936237603550 329825758117305282))))))) (.seq (.seq (.seq (.seq (.seq (.w4 268323329760069927 140526564667359238 82405602695381138 352758645594594234) (.w4 34836490477312418 244257803275933062 85324618399682562 125611023779171598)) (.seq (.w4 280563990761250334 26110693422206442 37234087519522762 633325164495018) (.w4 74947001398929050 119701140238044630 82405628499664686 242428099968044602))) (.seq (.seq (.w4 106752337945107518 62701937740942470 85641134704757750 97322324792379110) (.w4 242005483826252802 352758645594594234 34836490477312418 244257803275933062)) (.seq (.w4 2220337337929730 321525338495714309 281267102559571494 230881011673013322) (.w4 127298164470883935 127448415273680898 58336825212870530 74947001082521242)))) (.seq (.seq (.seq (.w4 46092990194585046 144892965853007882 193872936135760770 38069621813483998) (.w4 129837954659982274 323352271633190914 103100275703612378 242429019181878738)) (.seq (.w4 62701753059843130 103132900335619062 38500458379809425 10349649298786854) (.w4 356419662803566894 153197573209789502 20203137484259738 75085732929280674))) (.seq (.seq (.w4 40470284998479318 36663311878783222 351845985223358 39759545451216910) (.w4 249605574516999278 193732782962842542 254809021783022042 237785987664776634)) (.seq (.w4 249643893941011390 23577470048871337 290419119626454674 48632058693361850) (.seq (.w4 13969392977904318 256354930735645478 58902579566022210 256494787862922898) (.w4 48625831093276114 59184041696074875 127160261459512250 102952275307957167)))))) (.seq (.seq (.seq (.seq (.w4 54117487899255006 59041182518412750 85783009269619314 91833884851898854) (.w4 60870825756005562 180358302047078030 75928156294681658 257057449859944702)) (.seq (.w4 157844461431495370 272261771613112406 125468250657332826 269030495861808250) (.w4 60166884773667686 22307645712433574 39617618004738054 233423593457255530))) (.seq (.seq (.w4 250020291984823682 48632419524746170 352762313758016446 242427717715565654) (.w4 81424421879225406 106753007806515098 77760750172179298 107454968694901922)) (.seq (.w4 309133193945483406 238206623715757498 240881696873850674 167234622559689550) (.w4 48070629368203550 121677289106122454 256361592422469206 352900663185185866)))) (.seq (.seq (.seq (.w4 51024969867010278 250312092059893774 127163426969556354 78610964988990671) (.w4 178387328521145830 116882688099811622 124206397935653898 288023945108718518)) (.seq (.w4 124625337316737430 8656590377260238 16678073136252122 39476880516382722) (.w4 250312092059894890 193732782962842542 124489423280473378 353047246191795878))) (.seq (.seq (.w4 296333551482768926 254813003275506054 353464708273442387 186697239795408878) (.w4 129130358682100582 254813046202246346 48774583097433166 331407285326779778)) (.seq (.w4 23300835499770337 125897820323218071 289005254849267130 89159760938603466) (.seq (.w4 93661509434149342 182190182999330042 124201114806452426 75091784564155566) (.w4 27514988883414486 22307645718593886 351845868962290 622606))))))))
def a25 : List (Nat × Nat) := [(850,204067274723007696077135951713489315421827410934056061278891016256),(437,3885771356625347783532034159462193965142733151880642442046392957968664373474231435275),(1933,24105640107702325811203990388820792696831920114113611194163216),(1029,108568280655069873426837435787149870814433868674797173150009516507503848964107),(2455,197473403946212632471702816478280927873198040700331637773835550731),(732,306288361987845342335748455973418261086272),(1822,7285716151686743451114742833466428823285511439650658029595399035103694394784162766862),(747,43301245798113399048479547626251030311590406373438),(768,190085919595638687789649761399425065777218223304343599),(916,108567287295627304499579343342936536410200247850992458707889803118027802533919),(165,3367812725954563343941756663994335172331945990),(4,550915188799114412243490805665568874841264804931254441623013009183016333190588033755736662949839016791380394692426982931492458301710732973924053517085228634393792216493918062569897989)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 39759545199297649 231449923123086446 48771451952896430 186273687490592902) (.w4 352908260891889234 238201499999740226 242287362570528562 68476572950534890)) (.seq (.w4 107736460843354630 107454968694901922 309133185323567934 127166321817488242) (.seq (.w4 284930550855049858 172897033341668347 250027786988365334 233138755700987266) (.w4 33716916214668966 191232897193808662 269024968218844281 44403130751190490)))) (.seq (.seq (.w4 351850184114878 39900291313893390 321661441875977750 249746299033813126) (.w4 82269177517511994 129130367269408238 75372748549202482 310822623636169634)) (.seq (.w4 352762313685540518 68476568655437730 309133181028338650 107913615375145806) (.seq (.w4 129130474847539297 255230667158266062 141656055395851338 31877047568605391) (.w4 140807932269897146 43145057580812366 124490763230970814 249742996198595638))))) (.seq (.seq (.seq (.w4 88985785791611014 73117572722657786 123365834103915730 68056044137156078) (.w4 68476564360857474 79449569970948614 123647317516158710 244257884872841946)) (.seq (.w4 318954917858316218 14148565138214406 42855843201221770 775282437858838) (.seq (.w4 1196275095241122 140807932269897146 147712577637124174 193866497980302698) (.w4 249887040588684162 141659388270025658 242424810028732502 106752140202810426)))) (.seq (.seq (.w4 66790287022295974 124491742446290678 242005492365207338 306425183995894558) (.seq (.w4 335449278866597626 149678899582016850 304769455626588334 309133181028338954) (.w4 146547495966677790 43421992797283814 230880912882074986 249887040588682630))) (.seq (.w4 284930160005681326 67628192354867946 350932700406156722 329825689382226438) (.seq (.w4 66790287237259850 255235211407592914 107736460817926042 338968264847106642) (.w4 259031910859482894 129129538345046190 277050119150051110 106757165487431586)))))) (.seq (.seq (.seq (.seq (.w4 320959296219450278 310264140663424898 254808996033791886 254386809163031974) (.w4 107736460805605274 117482918666773074 193866025721603725 284930606698535878)) (.seq (.w4 62701306520607466 232998026873474038 351042124605493190 349839678736369166) (.seq (.w4 146123548156438261 193866961807934674 143348774828975830 329822639869595818) (.w4 37229452037691874 43427885492404230 34840089703285302 250020292125202850)))) (.seq (.seq (.w4 232995247974325182 254249671060429282 59884541235668126 18939914819011182) (.w4 142501162992731490 259031906564512954 105908849167241158 273533635976826250)) (.seq (.w4 125469994276954698 75366988809446002 242005565279642530 107885350396041946) (.seq (.w4 255236130622213586 242427717715565622 68476568655043642 66783196018969094) (.w4 309133181028337874 79484642727369550 44824892235777433 176978811138025158))))) (.seq (.seq (.seq (.w4 175856901376250486 50454400360158087 343049030214681706 233418508342989426) (.w4 250021610680031714 121952776887671738 256362734872497750 310822572073094686)) (.seq (.w4 240880636062408202 106751474656549962 75374359010281206 61576540346949287) (.seq (.w4 19502735991049610 144756068108013590 46802260804436098 273527666043463058) (.w4 232857284837576174 258612756505107394 144469095591912050 339114432242323458)))) (.seq (.seq (.w4 320954142406419614 103093983423046630 66220246101591914 309133181028337562) (.seq (.w4 242428082787392590 352762313698909258 112352396543729570 305900681437977430) (.w4 62982283135224970 320392145778181870 355123219627186870 4161756742746198))) (.seq (.w4 96588217288037762 78611677897362730 25408341631895350 126741222994150090) (.seq (.w4 91133285527919294 28785646209932558 14848554498982474 498158339948810) (.w4 44413580630491146 1352100938986 0 0)))))))
def a26 : List (Nat × Nat) := [(1778,345761115901483574080079751361718619856927),(2485,4746393366722867529377465900572679),(663,1094416070870562079070863204506),(2024,37388716062969402140594277448185086016),(1711,105324445615020710004910107077064087133750722644298087245552681056),(1656,15167304741414387756262700768528149254721528553498631850942481),(314,60082014185737606772440602117615836477092006227876869260947742474979173602918675012097346262937025341182799140776647473303207943)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 27 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc8509044208440fc81b0fef1e5c35786778b1b150e29f45348a5a14b229204ce899412fa24ac48d8919104c207c3eb07960e4a1ae82fd85670a7c14e828785050a0612fc24903ce05ae07e40f78198026c04cc02e801b else (if page < 2 then 0x2890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca051409 else 0x2910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca251449)) else (if page < 4 then 0x2990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca451489 else (if page < 5 then 0x2a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c9 else 0x2a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca851509))) else (if page < 9 then (if page < 7 then 0x2b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa51549 else (if page < 8 then 0x2b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac51589 else 0x2c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c9)) else (if page < 11 then (if page < 10 then 0x2c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb051609 else 0x2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb251649) else (if page < 12 then 0x2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a else 0x2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a else (if page < 15 then 0x2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a else 0x2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a)) else (if page < 18 then (if page < 17 then 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca else 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a) else (if page < 19 then 0x31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a else 0x31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a))) else (if page < 23 then (if page < 21 then 0x32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca else (if page < 22 then 0x32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a else 0x33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a)) else (if page < 25 then (if page < 24 then 0x33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a else 0x34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca) else (if page < 26 then 0x34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a else 0x35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a))))) else (if page < 40 then (if page < 33 then (if page < 30 then (if page < 28 then 0x35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a else (if page < 29 then 0x36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca else 0x36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a)) else (if page < 31 then 0x37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a else (if page < 32 then 0x37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a else 0x38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca))) else (if page < 36 then (if page < 34 then 0x38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b else (if page < 35 then 0x39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b else 0x39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b)) else (if page < 38 then (if page < 37 then 0x3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb else 0x3a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c4e981d2f3a5c74b4e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f1d1d3a38746ce8d1d193a30745ce8a9d143a267448e889d103a1e7438e869d0c) else (if page < 39 then 0x3b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b10761cec31d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d50 else 0x3bb27760eeb9dd63baa774cee91dd13ba0773cee71dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d97)))) else (if page < 47 then (if page < 43 then (if page < 41 then 0x3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f079e0e3c1a7830f059e0a3c127820f039e063c0a780cf011e013c0077fceff1dfd3bf877ecefd1df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de73bcc7794ef21de33bc27780eef9dde3bba7770eed9dda else (if page < 42 then 0x3cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78ccf191e313c6078bcf171e2c3c5678a8f149e283c4e7894f121e233c447884f101e1f else 0x3d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a1e933d247a44f481e8f3d1c7a34f451e893d0e7a18f429e843d067a08f409e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e663cca7990f319e62)) else (if page < 45 then (if page < 44 then 0x3ddc7bb4f761eea3dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6e9edc3db47b64f6c1ed73dac7b54f6a1ed23da27b40f671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea8 else 0x3e6c7cd4f9a1f333e647cc0f979f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8e9f1c3e367c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c20f839f063e0a7c08f809eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef) else (if page < 46 then 0x3ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec67d88fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f37 else 0x3f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f79))) else (if page < 50 then (if page < 48 then 0x3ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb9 else (if page < 49 then 0x407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff9 else 0x40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c4818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a)) else (if page < 52 then (if page < 51 then 0x41a0833506620ca41928321063a0c6418a830d06020bf417c82f505e20bb416c82d505a20b3416482bd05720ac415682a505420a34144828504fa09e4138826904ca098412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b else 0x52c088691c52938544094d50f12a8055dca43d431a5b45278a0f954325955184a30d4c7a5cf4f96873146aa2f0550886d93dea24455e4a2194b724ce548288412b3223a4c0c8c4113629b845e4a1f12c229a0539c9ef94b9290952fea6b153e29ea54768dd5590aa4344ea8a51485aa154b188b1506920d1) else (if page < 53 then 0x4f3c93ad530a983556c8ea54ae24f652e097b90b629b1529eacdd2a9a63d53649e9d3da29e24882a7b94a1aab953de9f41236ab1042caa3dd536299c53609185462292851a88f19535a80f47288d05126aa34540ca8014a8249b5492a2954e32b194b7e99cd50da1a848029129528aaa54be097350b6a422 else 0x44e49ec13f3a920479eabb541521dd4846a159567a8c545da922942e24184f708d45460254e554c928d497a9db560ca3ad440229c4a1697f9580250154a4a02d533a9fa4824899925ba265471a8629265a9c9466ca415476a9fe48dc8a394e027da55f8a7492e3a8cd))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8504 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-8504)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 56, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3448) : wantedMask i=outRhs i := by
  by_cases he0_27 : i<1728
  · by_cases he0_13 : i<832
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
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases he13_20 : i<1280
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
          · have h := outPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases he14_15 : i<960
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
        · by_cases he16_18 : i<1152
          · by_cases he16_17 : i<1088
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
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
      · by_cases he20_23 : i<1472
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
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
  · by_cases he27_40 : i<2560
    · by_cases he27_33 : i<2112
      · by_cases he27_30 : i<1920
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
      · by_cases he33_36 : i<2304
        · by_cases he33_34 : i<2176
          · have h := outPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_38 : i<2432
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
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
    · by_cases he40_47 : i<3008
      · by_cases he40_43 : i<2752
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
        · by_cases he43_45 : i<2880
          · by_cases he43_44 : i<2816
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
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
      · by_cases he47_50 : i<3200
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
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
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
