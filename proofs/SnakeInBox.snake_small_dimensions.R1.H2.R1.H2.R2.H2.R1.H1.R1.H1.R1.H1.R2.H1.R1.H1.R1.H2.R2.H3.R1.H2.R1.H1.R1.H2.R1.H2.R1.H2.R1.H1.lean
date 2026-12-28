import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3fc0ed03980dd03700db03680d903600d703580d503500d203400ce03300c603140c002c80af02b80a702940a1026809502500930248091024008b0228089021c084020006c01940630188061017805d017004b0128048011c045010c03e00f003b00b0024006c01a00640180058014 else 0x6c81b006b81a606941a4068c1a0065819506501930648191063818d063018b0618185060c18205a816405881610578157053814d052814505101430508141050013f04f813d04ec13a04e413804dc13504d013104c012f04b812d04b012a0498123047410d042c10a04241080404100) else (if page < 3 then 0x9c026f09b826d09a826909a0267099826509902630988260097825b09682590960253094825008f423a08e423808dc23208c022e08a8229087c21b08682190860211083420507f81fd07ec1f207c41f007b41ec07ac1ea078c1da07641cb07281c907201c707181c207041bf06f81bd else (if page < 4 then 0xd883610d783510d3833d0cd83340ccc3320cc43280c943240c5c3160c503130c143040c0c3020c043000bf82fd0bf02fa0be42ea0b882e10b802df0b742dc0b6c2d80b5c2d60b542d40b342cc0b2c2ca0b202c70b182c50b102b60ad02b10ac02ad0a902a10a8029f0a7829d0a5c295 else 0x106c416103440c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f30fc83f00f843d90f5c3d00f3c3cd0f303cb0f283c90f203c70f183b90ee03b70ed83b50ed03b30ec83b10ec03aa0e7439c0e683990e543940e283890e203860de03760dd43700db436c0dac36a0da4363))) else (if page < 8 then (if page < 6 then 0x13a44e8139c4e613904e313884d913604c213044bf12f84bd12f04bb12e84b912d84b312c84ac12a04a7126c496125048e122c488120c47e11f047b11e847911e047611d447411ac4681194463116c454114444e113444c112c44a112444810ec43a10e443710d843410c042c10ac41c else (if page < 7 then 0x168c5a0167c59716505901614584160c581160057f15f857c15e057715d85731590561158055f157454e1534546150454014fc53e14f453c14ec53a14e453814dc5231488521147c51e147051b14645181450513144850f143850d143050b1428509142050514084ee13b44ec13ac4ea else 0x19686591960657195865519506531948651193464c1928648190c64018fc63318c863118c062f18b862b18a862918a06271894618183460917f85fb17e45f817dc5f217b45ea17a45de17745d717485d117345c817085c016fc5bb16d85b516d05b316c85b116b45ac16a85a916a05a7)) else (if page < 9 then 0x1d5c7561d547441d0c7401cf47381cd07331cc87311cbc72a1ca47281c8071f1c7471c1c587151c507131c487111c3070a1c247081c1c7021b306c01afc6be1af46b21ac46a61a746951a506921a386891a186831a0467419b466c19a06671994664198c662198465f197865d197065b else (if page < 10 then 0x1fdc7f61fd07f21fc47ef1fb47ec1fac7ea1f987e51f907e21f847dd1f6c7d41f487cf1f387cb1f247c81f1c7c61f147c41f0c7bc1eec7b91ee07b01eb87ad1e787961e547941e4c7901e3c78d1e2c78a1e247871e187851e107821e007731dc076f1db876a1da07671d987651d8c75f else 0x23c48ed23b08eb23908e323888da22ec8b822d88ac22ac8aa22a48a82268899225c89522508932244890223088b22288852210883220888121888572120847211884520dc83620d483420ac82a20a4828209c82620948242088821208081b205c80720188021ff47fc1fec7fa1fe47f8)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x26dc9b626c09a0267c99e267499c266c99a266099726589952650993264498d261c97d25f097b25cc97225c096f25b896d25b096b259c96625949642578950253894d250493e24f493824bc92e24ac91d247091b246891924609172458915244c911243c90c241490223ec8fa23e08f6 else 0x2990a632988a612980a5f2978a5c296ca5a2964a582944a4f2934a4b2928a492918a452900a3d28f0a3a28e4a3728d4a3428cca3228c4a3028bca2e28b0a2928a0a222880a142844a0f2838a0d2830a0a28189ff27d09ed27b09e2277c9dd276c9d927609d627549d427489d0273c9b9) else (if page < 14 then 0x34e0d1333d8cf533c4cf033bccee33a4ce43364cab328cb222c84b202c74b1c2c6cb1a2c4cb0e2c24b032bf4af12b0cabb2a3ca8e2a34a8c2a2ca8a2a24a862a14a842a0ca822a04a8029fca7e29f0a7b29e8a7929e0a7629d0a7329c8a7129c0a6f29b8a6d29b0a6b29a4a68299ca66 else (if page < 15 then 0x3fd4ff43fc4ff03fbcfee3fa4fd03f2cfc93f20fc33ef8fa33e7cf9e3e74f9c3e58f903dc0f6f3db8f6b3da8f693da0f613d6cf563d44ef93be0ef43bccef23bc4eec3b9ceda3734dcc372cdc83718dc53700dbb36d8db136acda13594d64358cd60357cd5e3574d573548d4d351cd42 else 0x50914225085420507d41d507141b50694195061416504d411504140d503140b5029409501540250054004ffd3fd4ff13fb4fd53f44fcd3f24fb13eb4fa93e84f9d3e64285058415d056413d04e413504a41250484115044410d04240fd03e40f503c40ed03840dd019405d0124044ff6))) else (if page < 19 then (if page < 17 then 0x52d94b452cd4b252c54b052b94ad52b14a652954a1527d49e527549c526d49a5265498525d495523d48c521d4865215484520d482520547c51ed47a51e547651b146b51a94665195464518d462518145f517945d514544f513944b510143950e143450cd43250c142f50b542c50ad426 else (if page < 18 then 0x570d5bb56c15af56b55a656915a1567959a5665597562158455f157a55d957555d157355c957155c156f55a555f5575559555d5525535543550553e54f153854d552f54b152a549151f5479516544950d542d50854094ff53dd4f353c14eb537d4dd53614d753514cd52ed4b952e14b7 else 0x5b596d55b4d6cd5b316c95b156c15ad16b15abd6ae5ab56a75a8569e5a716995a1567059996615961657595964b591963f58f563858c562b58a56285891623588161f586960c582d609581960057f15f857dd5f657d55f057b95ec57995e557815d657555d257455d057355cb57215c7)) else (if page < 20 then 0x5e557945e4d7915e4178c5e257865e0d7825e0577e5de97725dc576e5db176a5d957645d8975b5d697525d4174a5d257465cf57355cc57305cbd72d5ca97295c9d71f5c7971c5c6d7175c597115c3d70e5c317045c0d6ff5bed6fa5bd56f15bbd6ed5bb16ea5ba56e75b996e45b7d6dd else (if page < 21 then 0x62dd8b262c58aa628d8a1626d892621987a61dd87161c186e61a1864613d843610584060f183a60dd82f60b182b60a9829609982360898206071818605d815605180f603180b60257fa5fe57f85fd57f35f897d95f5d7d65f517cb5f297c85f097bd5ee57b55eb57a95e8979e5e6d797 else 0x67a99e967619d367419ce67119c267059bf66e99a566919a26669995662d98465f597b65e997365c1958654d952654194d650993a64d593464c992f649991f647991c6469917644d90a642190764058ff63ed8fa63e58f463c98eb63898dd63718d563458cf63318cb63298c763098bb))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x6b3dacd6b31acb6b0dac26afdabe6af5abc6aedab76a9daa46a81a9e6a75a9c6a55a926a39a8d6a1da856a11a8069e9a7869d1a7369c9a7169c1a6c6989a5e6961a576949a506921a4368fda3c68d1a3268bda206871a1a6865a146845a10683da0d6831a096819a0367f99fc67b99eb else 0x6f3dbce6f35bcb6f29bc36ef5bb46eb5ba96e95ba36e71b9b6e5db916e35b8c6e1db856e01b7e6df1b7b6de1b776dd1b716db1b676d55b4f6d2db4a6d05b3c6cd5b346cb9b2d6ca9b276c8db1e6c71b1b6c5db156c4db0b6c25b086c05af66bbdaee6b81ade6b59ad56b51ad36b45ad0) else (if page < 25 then 0x737dcde7375cd67349cc77319cc172f5cbb72e1cb672c9cb072bdcaa7285ca07275c987259c927245c8f7239c8c722dc7f71e5c7671c9c7071bdc6d7185c5e7175c587159c507139c497121c45710dc3a70e1c3170a9c1c706dc157045c107009c016ff5be96f91bde6f71bda6f61bd1 else (if page < 26 then 0x75d5d7375c9d7175c1d6c759dd647585d5f7575d5c756dd5a7561d567551d527545d4e7535d4a7515d437501d3e74f1d3b74e9d3974ddd3674d1d3374c9d3174c1d2e74b5d2c74a1d1f7479d1c745dd167455d137441d0b7429d047409cfc73edcf873cdcf273c1ceb73a9ce6738dce2 else 0x78b5e2a789de267891e237885e167855e137849e107839e0b7829e047805dfd77eddf877dddf477cddf277c5ded7791de37781ddf776ddda775ddd67755dcb7709dbe76f5dbb76e9db876d9db076bddad76adda77699da57681d9e7669d997655d8f7629d867615d837609d7a75e1d77))) else (if page < 30 then (if page < 28 then 0x7bf1ef27bc5eed7badeea7ba1ee77b95ee37b6ded47b49ed17b3decd7b2dec67afdebe7af5ebc7ad1eb27ac1ea87a95ea27a85e9f7a79e9c7a69e947a35e8c7a29e8479f9e7b79e5e7779c9e7079bde687985e5c796de5a7961e55793de4e7935e4a7919e457909e4078fde3878c9e2e else (if page < 29 then 0x7f49fd17f39fc47ef9fbc7ed9fb47ecdfaf7eb1fa77e99f9f7e69f947e49f8f7e2df857e05f7f7df9f7d7dcdf707d99f647d81f5a7d59f557d4df4e7d31f4b7d19f457d11f427d05f3b7ce5f317cadf2a7c9df257c91f217c81f1e7c75f1c7c65f177c45f0e7c35f0c7c11f017c01eff else 0x82960a1827e09b8266098825e096824e08e821a081820207e81f607a81e607781d607381ca07181be06e81ae068819605f815e055815204d813204a812604080fe03a80e203680ca03180ba029809e0258092023806e019804a00d802a0058009ff47fc9feb7f91fe37f79fdc7f6dfd7)) else (if page < 31 then 0x86da1ad86ae1aa869619b866a199864e192863618a860217e85ee17a85d617385ca16f85ba16d85a2160856e158853614c852e14884f613a84e612e84b2118844e112842610383fe0fa83be0ec83ae0e8839a0e383860df83720c983160c4830e0c182fe0bc82ee0b582d20b082ba0a7 else (if page < 32 then 0x8b6e2da8b662d68b462cf8b362ca8ae22b48a7a29c8a6e2948a4a28c8a2e2898a1e28089d626f897625a8966257895a25188f223188c222f887621c8866218885620f882e206880a20187fe1fc87ea1f787be1ed87ae1e8879e1e5875e1d687361cc872e1c987221c7871a1c4870e1c1 else 0x8f0a3c18ece3b28ec63af8eba3a88e9e3a68e963a28e7e39b8e5a3948e363858e063808df63798dd636f8d8234d8d263478d123438d0a33f8cf633c8cee33a8cbe32b8caa3298ca23278c9631b8c563138c463108c3a3088c1e3008bea2f58bb62e68b962e48b8a2e08b7e2de8b762dc)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x94d253394ca53194c252f94ba52c94ae527949251c944a506940e50093f24f893da4f293c24e693924da935e4d5934e4d2933e4ce930e4b7928248391f247791d647391be46e91ae469918a44690f242c9082417904e40f900a3ff8ffa3fd8fe23f78fce3f18fb63e18f7e3d78f4a3c8 else (if page < 35 then 0x991664398ee63198c262e98ae6259892621988260f983660b982a609981e60698165fb97ea5f597ca5e8979e5e597765d5973e5ce97325cb97125c296fa5b396c65ad96ae5aa96a659a966658f963a58c961e578957255b956a559955254d9522545950e53c94ea53994e253794da535 else 0x9ce67379cd67339cc272e9c9e71f9c7271b9c6a7199c5e70f9c1a6ff9bda6e99b926e19b7e6de9b726db9b6a6ce9b326c39b0a6bc9aee6b99ab66ac9a9a6a59a926a29a8669a9a4a6839a0667b99e267799da67599ba66b99a66689996664998e66299766559952652994664f993264b)) else (if page < 37 then 0xa21e881a1e2870a1ba86ba192863a18a857a15684da10a840a0fa836a092822a07e81ea01a7fc9fea7f49f5e7d19f267c79f1a7c39f0a7bf9ee27b79eda7b19eb67a49e4e7819dfe77e9dee76c9daa7699da27679d927619d8275c9d6e7559d4274e9d3674c9d267489d1a7459cee73a else (if page < 38 then 0xa64a980a5fa974a5ca971a5c296fa5ba96da5b296aa5a2965a58e962a58695fa57a95ba56a959a55e956a556954a54e951a53e94ca50a941a4fe93ea4f6933a4c6930a4be92ca49a922a486917a452913a44a90ea42a908a3f68f0a3be8daa35a8cda30e8b8a2d68aea252893a24a88c else 0xaa42a74a9cea71a9aea6aa9a2a62a972a54a946a42a8faa3da8f2a37a8d2a32a8bea2aa87aa1ca86aa18a852a0fa83aa0ca82ea08a81ea01a7fe9fea7e29f4a7b69eba7aa9e7a7829dca76e9daa7669d8a75a9d5a74a9d0a7369cba71e9c4a70e9bba6ea9b9a6e29b6a6c29a1a67a99c))) else (if page < 42 then (if page < 40 then 0xae76b9bae6ab99ae46b82ae06b80adfeb7aadbeb63ad8ab60ad6eb59ad5ab52ad42b4ead36b4cacfeb3eacd2b31acaeb27ac9ab23ac8ab21ac7eb1bac5eb03abcaaf1abaaae9aba2ae4ab7aac9ab1eac6ab16ac3ab02abfaafaabbaae6ab8aad6ab4aacaaafaa9eaa6aa96aa4aa86a98 else (if page < 41 then 0xb2a6c99b25ec8eb232c87b202c7db1cec6eb1a2c61b176c5cb16ac55b152c52b136c4bb10ec42b102c3cb0e2c37b0dac35b0cac30b0aac28b09ac19b03ac07b00ebfbafc2bedaf7abddaf6abd7af5abd5af4abd1af3abcdaf32bc8af1ebc4af0abbeaef2bb7aecebb1aeaaba1ae82b9f else 0xb7e2df5b7b2dd4b73edcbb706dc0b6eadb7b6b6d98b63ad79b5ded56b556d4bb52ad49b522d47b512d40b4f6d36b4d2d30b4a6d28b49ad1fb46ad19b45ed0ab426d03b40ad00b3facfcb3eacf3b3caceeb3b2cebb39ece6b352cd2b342ccfb32acc9b322cc4b30acbbb2e6cb8b2d6cab)) else (if page < 43 then 0xbb16ec4bb0eec1bb02ebfbafaebdbaf2ebbbae6eb6baceeb2bac6eb0babaeadbaa6ea8ba9eea5ba86e9cba52e89ba1ae81b9eae6db9aae69b992e63b97ee5eb96ee56b946e4fb926e43b8e6e38b8dee36b8c6e2fb8bae2cb8a6e27b89ae1fb86ee1ab856e12b83ee0db822e02b7fedfe else (if page < 44 then 0xbdaaf67bd92f61bd82f5fbd76f5cbd6ef5abd62f56bd52f53bd46f4cbd2ef4abd26f48bd1ef42bcfef3dbce6f37bcd6f2dbca2f21bc72f1abc66f18bc5ef16bc56f13bc3ef0dbc16f03bc0af00bbeeefabbe6ef3bbcaeeebbb6ee7bb9aee3bb86edbbb6aed9bb56ed2bb2eecabb26ec6 else 0x2ff1bfbafccbf12f89be1ef85be12f83be0af81bdfef7cbdeef7abde6f78bddef73bdcaf70bdbef6dbdb2f6b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2841 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 25, refAt (2816+i.val)<12274 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2841) : refAt i<12274 := by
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
    · by_cases he33_39 : i<2496
      · by_cases he33_36 : i<2304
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
      · by_cases he39_42 : i<2688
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
        · by_cases he42_43 : i<2752
          · have h := inPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7220, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2841) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7220, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73396560902302817 57919367060457074 61716298824091262 127582104828685411) (.w4 10908072502034722 120122454936194914 340518886551913706 78754824718588602)) (.seq (.w4 95352820306612122 151654550181056574 392739637388054326 129279578684854338) (.w4 127549215004495686 399951600508807010 343755299037319001 399907804514156570))) (.seq (.seq (.w4 32730573524766642 297589421278953738 193023254262254562 298585720597976854) (.w4 12042218793275238 192180826364904026 140538058321505374 95353335726542738)) (.seq (.w4 129276031098621766 116608389302167410 174871661795025950 316730583192243754) (.w4 162910293553122646 58618935695574958 354449149035751238 324615477351092286)))) (.seq (.seq (.seq (.w4 392739637251739862 137573143403103054 396531766050269042 73685741317856006) (.w4 138278811024559602 354451090413522086 120827418113544090 146160346403637910)) (.seq (.w4 283379114095354890 29770448066390650 385665569694223962 385727179859367670) (.w4 73406701427435653 146160346403644202 283379114095354890 127583002473343610))) (.seq (.seq (.w4 207950777263957874 295628146063118178 51169847670017478 70654389978506) (.w4 20767921398029034 354451309722537642 120827418113813114 355295987947474742)) (.seq (.w4 7812139791199327 70375404142862 26952206155580326 127582366730486566) (.seq (.w4 72409504350542278 100701459040897022 140389933489394278 98731808540790070) (.w4 355300437397278534 61855902441049587 125611294606689914 98731074071891802)))))) (.seq (.seq (.seq (.seq (.w4 95359555074992414 135041818548702090 146441044235063094 382605705109646414) (.w4 397947276644527002 293373764961741875 262133143524812330 398639165660925102)) (.seq (.w4 313919183314952370 118998174362308258 63969477111517306 61294090422127414) (.w4 11480922202505282 68900988867776034 136738455349429874 398894214994796406))) (.seq (.seq (.w4 398783558327009870 140536370198423386 392737987910764454 294537027003158318) (.w4 246083520918523733 294496971826995410 138701328250376342 392738778435491046)) (.seq (.w4 283385775575732122 265364418292452662 371477418763557066 212032272852389498) (.w4 32731956617087022 114217416198127618 146300306704895374 146447263111909430)))) (.seq (.seq (.seq (.w4 151656629165433010 138134761853749914 283379105486938842 64257506199276854) (.w4 58619231999166382 57915248194422398 65655840111659098 398685259190437498)) (.seq (.w4 292248431983526813 284220159034199774 125471355790629574 118714740831227134) (.w4 398645771454587922 58618935646423870 120834272805193326 146447263111908398))) (.seq (.seq (.w4 164876881884818330 30049337381292146 137293442419855190 118997757883780910) (.w4 382605704923647570 117035322756344899 398643168687495942 131810237897966422)) (.seq (.w4 146300306485612442 294497663599317050 137999161216667218 136731098130229882) (.seq (.w4 325291686793783154 26817460278989670 353751058003859506 68331716467952882) (.w4 137854480972195370 122093256568800882 365011409920001646 73404188985986902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51169847493593526 70654389978506 20767921398029034 116040973655543058) (.w4 140389924700235610 146019608899685686 294497663599317050 137999161216667218)) (.seq (.w4 136731098130229882 137829352304486258 354451090413398398 198514111397472114) (.w4 141382212547185078 70504248053686 109709152464216330 57915248410304854))) (.seq (.seq (.w4 12040139932117126 294496881632677782 354447431325781842 119423834829852570) (.w4 138143425076072098 300270516083829118 123778687600230742 128994895409261634)) (.seq (.w4 136730754297964378 118997736273551222 294540054955103750 368668153888972905) (.w4 146723317979219922 65656200903594886 75648828889043502 67485397394720538)))) (.seq (.seq (.seq (.w4 382604850346402794 116887116342569882 95492604257045238 148411407653841987) (.w4 138134478356288554 147145276989967442 58339384840098382 58057300196141278)) (.seq (.w4 109714778667553382 95502551480339818 382605679026440210 151648855049186202) (.w4 136729482965617974 283632458232702834 70303029097599178 116884801297785386))) (.seq (.seq (.w4 67485513412184822 179092098478674987 70303196669611314 98025857807881674) (.w4 181625751330426402 77619617586284206 68892853902444510 67485397394720386)) (.seq (.w4 323495010571060958 140538367533851770 198373121373049046 137292432919046778) (.seq (.w4 123778687844421422 307690541513779058 164876289095961086 79870897941974690) (.w4 286508538977882507 138137038213027641 236098919233195054 157986573203351934)))))) (.seq (.seq (.seq (.seq (.w4 69174337500025038 119004685456574082 120833950743461950 382599331309752378) (.w4 355295962054994842 111122302789721974 127302424860494650 242849741075975422)) (.seq (.w4 138698854455513210 120833040231108814 2182077559935042 294496207645904318) (.w4 134762198984495318 397947396767027026 354459392609689462 394182505973753714))) (.seq (.seq (.w4 356286063587305337 355302606346329766 356316687027219066 377529508694138697) (.w4 132648898880012626 30473744630352198 135322812478859182 214417710352630926)) (.seq (.w4 354448762568648562 47405025266304322 33989746528685989 45529962610491394) (.seq (.w4 47367276637396578 354451751774651834 56230985435909510 382605704938589974) (.w4 55668160022086979 44265756166530862 231730981383773390 148834023677824930))))) (.seq (.seq (.seq (.w4 356278667649159306 355298332862258150 1477779277064826 44265498607681546) (.w4 115767744708415986 63412797903673770 76636009960245006 135894030392566966)) (.seq (.w4 148973047451293646 57915248187737918 365004477843442514 135321330692855110) (.w4 298578170321906298 62562522239832206 238905561135780050 2895209648165362))) (.seq (.seq (.w4 47365833711493414 117591722872737566 87056687203161498 330526155425654670) (.w4 112803942427598698 99434301937355650 92536859310622882 59041165273007762)) (.seq (.w4 121819435512170094 41029528512170186 214417710420137762 135321807691262274) (.seq (.w4 126849749515577978 382605705069010598 362331882920517287 251710778247153822) (.w4 346290527946868602 231022904527226914 330567262612950886 0))))))))
def a0 : List (Nat × Nat) := [(2840,23386713761077570502015529356586695524747876319328),(2740,47191123415510196871561220070085746717),(2832,344405636910504255342582244740607195209873),(1290,177736087958768956780602546487540176243981516323863333245107134476),(1122,6110730894519906171909622362006477311027576878),(2035,1020139065231269699714507055244),(2800,900814491796504634),(2531,4056907819256641256572560633069599),(1646,2746381684082598604660236059019148257765947999089743618053),(1961,4056907819256567343485580422144005),(2348,3658114848533648250302931911679499978801616046992365508253895530506729014901738823686)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 392731970690294961 79171380709101130 208366402358808326 55387594688146042) (.w4 1759714679914762 28782042859902586 355302606346329766 242314867351431802)) (.seq (.w4 43006669514018273 170221994440068718 243690605473628622 392590473188022818) (.w4 357263830073672550 73259547205245170 101970158217534182 92538165012794286))) (.seq (.seq (.w4 368241440075089554 79168554824181894 149115915273965318 355298332862252174) (.w4 382601220795993362 357301020483951335 98311022191121753 216245970558322602)) (.seq (.w4 73255707710132006 242283819151068406 121820281607890098 214417710426295882) (.w4 382601220931921778 219768660062020787 38774717914744382 73259547118470702)))) (.seq (.seq (.seq (.w4 92957121796702222 142075690761260962 93099199355749614 247916406740815718) (.w4 330525678974609718 148834440297514126 214417710420137762 355303465347647690)) (.seq (.w4 301672384946676915 185677138877418710 301674678270887606 194434644933545766) (.w4 103374943001974086 61292947907086106 354457352675337194 135323194713385882))) (.seq (.seq (.w4 382605704938589974 301710622925196606 355295798762476713 51729433526512250) (.w4 275530534000722790 26530754111020033 304911584727073850 202879534186170410)) (.seq (.w4 183879724138432934 89163003623712302 40188960451005610 354451236677426554) (.seq (.w4 116044602658204570 58057901265063230 107032928001394286 58619537100573830) (.w4 301673978462930558 134338062319947338 305584680394631802 198653269190317750)))))) (.seq (.seq (.seq (.seq (.w4 63406737847948270 135321511338515478 146440275205361878 128708597110082442) (.w4 43006978760838934 116048901828452250 368524928333483326 364410785889068914)) (.seq (.w4 204562302288725082 284643874556544750 119278562616214726 146447263111778366) (.w4 65656076420983706 128708597110081086 382605704938589974 164601634797160547))) (.seq (.seq (.w4 75505664701569650 116602724980163430 186271668766838566 248198968194172962) (.w4 64248774483053538 58618935628335686 365004460662392438 135321511172443926)) (.seq (.w4 146447263072587070 151656628928979326 355303465346737330 7539210828098498) (.seq (.w4 28782532541750502 55380722766283082 254388016191176970 15130063974865983) (.w4 177684366967115478 284643307552706334 15552624222873462 238768774843531266))))) (.seq (.seq (.seq (.w4 120690159547256962 369373649498082670 109002965095353490 77620390669257330) (.w4 186134599380436610 103937051191875190 61293506286392550 114068088684217138)) (.seq (.w4 136448347308493286 126878374392571846 392732430471335238 119277939923947734) (.w4 354453907932122338 382598962007318910 156436372567992178 19214972903162070))) (.seq (.seq (.w4 35255262707784230 9359341475921934 115620083821911862 164065081422447410) (.w4 354451330844404209 109118269117245298 304913191017843690 355434264282474994)) (.seq (.w4 249883806473978298 164033775506889346 348547322878304698 135329912046944586) (.seq (.w4 116048901993598742 119560183676341566 392739637260526602 94370230568685782) (.w4 396501961196773758 275502904251189282 146447263112040506 392738048127476094))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135323022926359490 346118756373179002 136447840517426526 325881135411826738) (.w4 365013497585665646 131380844152695706 123360336485099474 382605705069006614)) (.seq (.w4 370494021639251807 78183830181841494 77054352600670466 104356854279507982) (.w4 136445134583438078 275920967902894998 354592334816675950 148975173363379098))) (.seq (.seq (.w4 88875807682007182 208372797356574906 354451511328706122 138672557556311922) (.w4 358673176645671830 148975181975715918 128708197651126050 358716349645131542)) (.seq (.w4 359101483596982209 119841279867584586 52991819786292214 23015735564633478) (.w4 132652279019280630 21885398863906014 70375187360686 4433370474417878)))) (.seq (.seq (.seq (.w4 302234999672603482 139404741010725166 20902834894344054 87057060924162122) (.w4 135885809880337942 355303465346738010 119421688341899239 382603879381404890)) (.seq (.w4 2614460429178086 28652085584896207 30192595931172566 290279065038164338) (.w4 354451751774650834 382598961758407082 74932286072690 4573974864265342))) (.seq (.seq (.w4 133632652764422203 292670661546813938 353185912922170 295478492097871874) (.w4 359377409344082074 359095573532706682 357969965699632298 194432849534320714)) (.seq (.w4 58338504373766302 323488645475665522 394146153319048314 123356780184145642) (.seq (.w4 119285864225771286 392732589373198554 142226086714387066 121810012049320754) (.w4 136448347351198515 131384417674144562 119279168297183066 112803469983026538)))))) (.seq (.seq (.seq (.seq (.w4 355760862389669398 298583684736029405 274514731208081410 2051549130457162) (.w4 12184609736033074 119286697580629782 259453714421484906 324330471942989714)) (.seq (.w4 21044221113863894 70504075698574 240879128505555250 120826898303231834) (.w4 392732430471335990 56228636132183262 355303465348695186 52848380775143723))) (.seq (.seq (.w4 781913873122874 11048238584233998 159249611464058630 143631126066696370) (.w4 18789479085182886 56224998117671106 170336065701479570 55247846029067710)) (.seq (.w4 56224998372605954 54119917863011474 144046015528239410 279160094792946466) (.seq (.w4 354451528446056746 120827061615526234 392732430471335238 131384417639665122) (.w4 343863786899056498 195700144251145266 382605704861256158 103939267413871934))))) (.seq (.seq (.seq (.w4 357545279568779563 56225883209146798 2604281348558214 136165257539659707) (.w4 133630268916040926 226807685954994322 354448002236884962 382605704853782602)) (.seq (.w4 20060510447642595 298585475745513474 357015903061737818 159671578965901877) (.w4 492729404687694 149539029553847330 117727280856371330 167382953287287378))) (.seq (.seq (.w4 14707851620189734 129975148568445786 56932469595769846 120124087358007202) (.w4 89160551300402290 2614563616001194 116604825391923794 87048213372143642)) (.seq (.w4 108162431636671734 61012967629720594 58056020044744866 58478193845667458) (.seq (.w4 123356780388231302 103938322490920726 324614665602404414 392731889278324802) (.w4 135329182118383830 331323342 0 0))))))))
def a1 : List (Nat × Nat) := [(2538,314474552489373707497845809157),(1763,4794984205547664039051609508396289730724593710),(1453,4549904674957623542013866501921542993470914584),(536,1007976483437593787923921928319954488095139598851125017547165230987040137186623514),(2545,17677691758513299795439295382473009460120515104811532966666256),(1807,1739605145082035524860009308684608886737551365),(1165,734744123061686515181617031721025020817838383947587973383657657335813),(2348,4888555942485406791921117660971066),(2519,328071086174431230535547508208098096529484),(2548,328069424274338269128663341000437862998092),(2551,1605842872061367928988740453700363668148166673),(2553,27118648954907247371696488083465910394499425818525487786614789),(2099,328071085829615403528708897955005287841823),(2764,1373232749276676498151753824372668432593518850778960470033),(2527,22016143360563943059121365208336095805763515580474)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 355303465552908009 55380486540733378 116605241801251774 151226123102919742) (.w4 109847389981973890 62000797244917918 2051622247803698 354451236362716278)) (.seq (.w4 119279168286949722 146447263087136106 94368014399122330 355303465346730106) (.w4 71681000908739 56235508133856346 356137410651924375 119426640300281702))) (.seq (.seq (.w4 158261021533345434 205975076019965734 58337486447381262 333339109916609754) (.w4 88878122693367190 135885809557245590 119559668303727934 151656628945495050)) (.seq (.w4 87049699294251642 358678506690905978 128710976609658034 355303465346739138) (.w4 393435725752805246 28648082675401562 115764978834542050 192885995697539098)))) (.seq (.seq (.seq (.w4 86062745867462630 357969965708809514 87048191747359314 324621872754920694) (.w4 311812922871450986 12184738577977558 135323242152398258 394147321575446478)) (.seq (.w4 382605704858767082 37508209459238863 9921995294572566 7535694069694514) (.w4 361206996832298850 126885718719136886 149115915273972346 12325347132778242))) (.seq (.seq (.w4 359630293989656158 136165334688667642 129982377305116346 254813256513953538) (.w4 28510184064884522 93109189602256730 200202395118143126 382596629527071322)) (.seq (.w4 59041182493779070 58759698922808382 115898409416371098 117590584734713998) (.seq (.w4 140814911625957706 215409748032721034 35959783482007142 119423350224650786) (.w4 136448179762700618 107034023232603798 59041165274056866 148833993821989090)))))) (.seq (.seq (.seq (.seq (.w4 12315400289191054 131380848744269406 354453723488128434 344280334302259058) (.w4 136445912273200002 251710778259745418 60448806605621358 134345917863756942)) (.seq (.w4 393153938312855902 354732402405877594 274061901095048994 355293539882573550) (.w4 382601221123146538 204432332521908067 280841660178048306 136446715133625174))) (.seq (.seq (.w4 354448234510100338 301362718632513678 59183380272581458 365013913886459522) (.w4 112522878879771258 312791385103343690 280845134886281590 355300471753869814)) (.seq (.w4 78745547816376098 35681229144891287 35819389448693298 239042634709541158) (.w4 285352312165434610 71500518200194 121108283186027278 299851181269388078)))) (.seq (.seq (.seq (.w4 136166631778227530 101263657365736322 114350981017831050 57915278251722370) (.w4 354458503763534198 149115915273972634 78746771614928098 30053812501677634)) (.seq (.w4 382605704858767142 362330444094411651 67349938437561330 231067756969920182) (.w4 231029784913843073 95780543220353062 355295936338005578 56373143610829434))) (.seq (.seq (.w4 12033925304756330 113930181641149519 119425790003056422 103662353646163270) (.w4 1626944404261858 368248750109820546 21181359536679046 121816978562819566)) (.seq (.w4 148981448325795402 355295936338006158 322509065530616442 370184621876783174) (.seq (.w4 93945243706532262 58900380580252250 371056176956769914 368241405714957958) (.w4 392738804230596742 29777654849801526 79029328955222299 107172686255431734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 101411593174453618 279586245657563738 120966111123146618 36106606808469014) (.w4 16395919579487978 230325436198748178 312793300896915434 121811837461276954)) (.seq (.w4 371621888658834218 3167501892922266 382745441626950822 354453723247091606) (.w4 128710976813993750 370256823690275778 12041565783664273 20759688262782386))) (.seq (.seq (.w4 354458190152936062 128708533014302086 382601220992739186 104078999944341347) (.w4 274090834982021166 57357099988755390 142079036449161566 43277110752642202)) (.seq (.w4 634501966791594 4723474150524146 120830699379163146 355296340000057178) (.w4 58620253091375738 153195610207622386 367822049686786302 95782918411201150)))) (.seq (.seq (.seq (.w4 60447934638655526 4716761269341618 69597073846373910 93099199573591854) (.w4 247916406580776806 146441044205840694 354453723260856162 128708533014309786)) (.seq (.w4 354770567510697842 95642816459249173 227372477606890394 279970818246256734) (.w4 302520404641906694 188239919120846754 132647743708242327 308435940444146982))) (.seq (.seq (.w4 365292919320158614 77057354799451758 21192878403429182 251570577829334450) (.w4 118997646073072538 120263824114516778 57361369269600606 77619012202862542)) (.seq (.w4 151790009319753338 328553438335800646 121819972370508698 95634887099657154) (.seq (.w4 327294763997800526 119285838282828698 128704809022596962 394137086694598514) (.w4 147428589211850702 77759813894872086 58196740342875770 103939263032133230)))))) (.seq (.seq (.seq (.seq (.w4 78744508167030898 345873014453346783 354451528629290618 382605704858774426) (.w4 348575244474846526 355436759531723709 265786309547070006 383160180776183398)) (.seq (.w4 115618726784076850 95633006964713606 134337650259463394 120826803913690698) (.w4 146447263087135626 355295798846237594 205551067396156026 361157372217526))) (.seq (.seq (.w4 276628761245715678 138987678088237950 131380766922048298 348540154470534890) (.w4 128704808964006762 355303817519769442 175611744808151674 132647339861415929)) (.seq (.w4 321801839869367990 118434674724900462 300273174778418994 59604364341613438) (.seq (.w4 58055994282936378 58478193844881026 103938305226510058 146447263111778366) (.w4 21185001490688922 123368294979020634 12316280727348914 354732479584079158))))) (.seq (.seq (.seq (.w4 382605704858774466 366557808672285627 132655513293497870 181487654950479206) (.w4 59604364379883342 58624360173603218 22166878172284530 77478360420257494)) (.seq (.w4 300973494727149726 308292398453691262 146300306401333098 392732430471335990) (.w4 90145713533292758 188239919101979454 126876901128473210 123360417966268390))) (.seq (.seq (.w4 354730589895861938 214417491268406582 382598961970359234 389536004178126706) (.w4 249604637895098865 138701354104331574 365006204632771390 76079249057457082)) (.seq (.w4 28502972911914646 355295717112096602 120829677502793310 318985986573143366) (.seq (.w4 354733467592632954 40752189645825715 281272973696107734 16255182052982802) (.w4 33144694629933938 29774343534085026 348575261838082638 0))))))))
def a2 : List (Nat × Nat) := [(2533,12755849327587745171802832506641850540905936622973242013237280),(1523,596747551572925615635075432506),(2141,42540184505255736049364663273019023498),(1248,12756548227125537258207979845265553159019444085775536000434241),(1811,2576175528552672655693066065403921),(2291,70726846483443917439492141),(2520,596749365994735781392539025466),(1978,3310512155492133054662422159905844921985917288795071406208),(2041,15530004968589443275782024807045363741633940791313),(2149,128721027507154858831959795826250405024363613104947205),(2266,4888640130871075502463075457007674),(2167,289610801765642088616164366077012196907832672888291374),(2476,812265076785072896461455248176162459639541903474208138935378320293919)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 12316280754873193 28511017591443018 119287049767163854 340803534622140258) (.w4 95353288453589182 332078282783296410 364021677693668518 12044086878340014)) (.seq (.w4 191624490773971546 75929646696041338 327295056072743918 119278739041101658) (.w4 135884954988777686 266461651522103154 343752314165198850 125049413812552014))) (.seq (.seq (.w4 399487086687227686 28510480761952022 355295936255043418 382604768547376026) (.w4 396504881548700570 146307461908465702 382599331309752378 251825042712374170)) (.seq (.w4 28510184268178914 382598502396012378 98590773807251782 340658816500704718) (.w4 61715792050071082 120827602793073302 354739476203505778 134345960810944462)))) (.seq (.seq (.seq (.w4 338802511512676986 207946461940489198 33154787567667954 21181359553839118) (.w4 146447263347838386 392738778228008406 214417491382053826 135884954988645694)) (.seq (.w4 354740515599099570 168682923134723543 164738884565405370 117025276765612298) (.w4 136456580998041110 20759649619617650 68892952640300890 98596748143070434))) (.seq (.seq (.w4 136446715448435939 382605704795989218 58064201981824318 359490316745385082) (.w4 379643139388538954 95353288711283798 29776795681623830 379686235410075210)) (.seq (.w4 217941778490270233 114360004815818350 117023580498890210 207943803068296014) (.seq (.w4 95354276299080490 131379354095387214 217978861289803338 56371332035186469) (.w4 61301666953629070 128711084197743226 103938322468644722 324615477351092286)))))) (.seq (.seq (.seq (.seq (.w4 151656629165428802 347412180437345835 379649865411002710 135892445392732750) (.w4 214424389085505202 394139053763399242 214459590882692842 54677216453919397)) (.seq (.w4 23049481186772358 136167014017600521 118018316221350542 219764206033504678) (.w4 326722957575128638 60452298317041446 251715107692946494 80293367864560694))) (.seq (.seq (.w4 93241740788304914 139545512655259258 138708170049130362 312791127657744494) (.w4 354449239525238918 355295888982216070 148975173717797186 79176513262522510)) (.seq (.w4 203302969870878734 40887910635472054 139546177404372086 243691876677394726) (.seq (.w4 30329377588714018 367677317717102294 12599821633130094 327570659646053350) (.w4 106473225074052278 224688647891528598 120271026774675238 148975173717797186))))) (.seq (.seq (.seq (.w4 79168378594463886 69174251549960830 75227398113659658 58759698922801458) (.w4 368241427232134470 101974341323008634 25871652537960082 282814583556739921)) (.seq (.w4 114073354620701650 72552591249181946 56225413730110062 191624121371266854) (.w4 107034023242697554 58618969988074054 365013913886459510 371621055652767602))) (.seq (.seq (.w4 58908647248341914 224694446151241774 116894469550969654 133600342913655482) (.w4 132646008421297070 204708803758070450 191619371169295246 394418582886091738)) (.seq (.w4 40885690123355226 121820281404861062 135321811732466938 140669179186587506) (.seq (.w4 42996473084055458 138703823488222714 208366398063054990 132610322887289466) (.w4 136166356984075574 107605142438873686 45813868636740258 217796419349843310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135322812374647926 18792713285216114 138703823488222714 208366398063054990) (.w4 107314298919168634 60452435697011274 79168378574802454 355303465347648682)) (.seq (.w4 273523761759950027 86907965649653462 50882389722861242 22307650012382622) (.w4 191198125000556718 40462047229968406 44544770168268326 45813868768991906))) (.seq (.seq (.w4 40187199544688998 120271026569675570 18792747645210486 72011609211970) (.w4 354451915069921682 217838123664609418 92398836231512729 126877502363080342)) (.seq (.w4 114073448877201454 89020028720841098 382737813711686882 25827195339350714) (.w4 382598961766279646 13904370724841330 105910820607039905 376933411515599050)))) (.seq (.seq (.seq (.w4 84801382811897902 12599696848658278 116742625115181762 135321309183019490) (.w4 139545473999120242 230316901858476298 148981448438124390 382604408004613922)) (.seq (.w4 153194536628951443 87051821126453826 136449150555852310 13866368539493970) (.w4 382736387771664074 392730377242225118 214417693203311554 377152127421452010))) (.seq (.seq (.w4 327570376072043493 136447964968457046 58337486431521546 58759690355936426) (.w4 365013914197493366 36243573666817882 382601221123935666 368387207219807239)) (.seq (.w4 151225087741990622 60871594483588082 138708170124756602 36241962922608750) (.seq (.w4 116886201739053242 355295889025337826 206016174642761870 126875724331426129) (.w4 71006029368206538 78885159731398534 36239952698345090 298585720886468918)))))) (.seq (.seq (.seq (.seq (.w4 382736237717294950 149122877392230110 392738778324734090 135325638561442754) (.w4 259848097645537914 12602630219564090 91413046978085014 40186031283046822)) (.seq (.w4 198652680732869426 326725951278353354 115761014573305638 352346951646127830) (.w4 116040475135642270 119277738056820570 214423551518639838 106751337311047402))) (.seq (.seq (.w4 86352321142654942 151795274702982202 58057368778510550 121819972405896314) (.w4 260157813933976514 40604343822785174 376548164469067722 40180945916864458)) (.seq (.w4 164347917885834034 71852180919751545 326727093709375914 382605705069006630) (.seq (.w4 175466523157277594 254248940650954949 275364387281375178 136163698256709202) (.w4 125056414681595906 28782042583732822 117025427320801226 179656796309229078))))) (.seq (.seq (.seq (.w4 20904870794562730 194432849599991218 77620163029699642 58619266347632606) (.w4 61856185623053946 332924400988785878 151649276129911930 392738778481888574)) (.seq (.w4 120263751137037702 134340476143864290 169494630121417338 129975148586795426) (.w4 12599821470603094 367824312914876486 61161822663551614 355302606301890574))) (.seq (.seq (.w4 188239107350932378 66922799637137530 139271072790546414 138701092018917242) (.w4 9641864424788110 367965728931119114 247947957695747874 356843911150119273)) (.seq (.w4 76354320353922482 354453723464667278 247946987033143154 352619544558114437) (.seq (.w4 72552054651693190 306600009331018879 76352804109227602 95634557489581590) (.w4 332369146 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2360,89728062326688581994933021881872294027),(1548,19435384466843645038490646068322197644340559481306917611601985),(1523,72845160104116896439828538),(605,27321073414498389790467020472592274834243387971476656797917296),(752,5530933298427061552000613338921951003986190448),(1167,1918053305173671606427697827956064458903887889),(2679,4888640130871075295289244851372090),(1761,2687559696079523621994402477962807124876337228),(799,4888573282109728985816705409360010),(2535,99153451903144341492714028919164740367132303706610327958768418888)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 392730377232000925 252106917336131442 121816025207478718 133602790741050162) (.w4 189655892477290074 22025603781693114 633329678091654 55670363393949702)) (.seq (.w4 37085971058329142 231865014353597162 56228726273549178 382598678539472678) (.w4 144049974663817074 173606978306510850 12605757060228994 358533091697826846))) (.seq (.seq (.w4 40182269097217686 126878511633990450 67494301132990158 95634557251684474) (.w4 116040475125417998 120263750883419994 103938275247720930 247913713867492678)) (.seq (.w4 355295889099001606 146449342096288706 76074747068525022 109848631491078047) (.w4 150942650821709606 220332241044312254 275080532894752398 356843911096376954)))) (.seq (.seq (.seq (.w4 12877542533958790 126876634633012342 354458503748978302 355303465346730466) (.w4 151195625384250730 58337795661436926 201049929606434010 210650895242299578)) (.seq (.w4 173356212499193069 197386880949233813 173320641492093494 183878169614028134) (.w4 106892766107210930 65656200919845730 329538948604692114 116885140583290878))) (.seq (.seq (.w4 151649117047687650 106927366272387978 120967318052611209 109848631374587438) (.w4 164319412295503718 126875724085133370 210617660695186398 123364785965041786)) (.seq (.w4 151647815838541514 146581781582384446 135321811971674178 134345961056839514) (.seq (.w4 135360823139314298 113652576490688293 136174843706541582 321943951757869074) (.w4 40190755947482594 120404793309988866 325887513584931842 90003498629796138)))))) (.seq (.seq (.seq (.seq (.w4 392739637455031570 354448234262629766 101968856674928222 273352105908438674) (.w4 298585604801889406 40180950537152530 28499975154765962 351390866032496782)) (.seq (.w4 210193433929123685 32021856684805602 132649238415878722 206259420002716830) (.w4 367827370949678178 126876896665998938 322508456581080834 134338651013186126))) (.seq (.seq (.w4 28502972895668082 371623696754747226 71005329270310830 103659007872927594) (.w4 200202794822600322 382596629527071322 59041182493779070 58759698922808382)) (.seq (.w4 131347980468693126 361071138275796606 123356823327287286 354448234484666666) (.seq (.w4 154646991393067150 148830291557950773 337253273667309414 60448617495726190) (.w4 292806142055064947 146162768829024178 70870746740232254 117588926976820858))))) (.seq (.seq (.seq (.w4 20768621717819174 71707595319618174 67495611102725834 126881204590284646) (.w4 343021221689763698 362618915628056962 355295889043296102 208366402358018858)) (.seq (.w4 174314603295386234 116894469242296590 343022673388709230 71434503919829378) (.w4 362612979986532282 367969491344101222 134340291473117482 354448234484673146))) (.seq (.seq (.w4 125046081016729899 99012901374333942 136448622087834514 13030228825677542) (.w4 61855876357885178 382598961945053054 58339127110608754 151790009384248298)) (.seq (.w4 20770807788015914 168650707497592666 132645995576499226 349805688166484166) (.seq (.w4 393576258465374658 95639621052596814 120263751100862186 57361343406476598) (.w4 63967007680956126 58338057663743910 324190593336419306 103377532936196314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154612116370556530 121819972239822598 393581746359872450 327295872171577066) (.w4 151656629110376058 214417693264384218 132621910719278018 302524631042954310)) (.seq (.w4 78464729953537646 90003941303978118 28502972896447386 327287088664741470) (.w4 58338057667546858 324190593360798698 154604759151349978 354448011182544846))) (.seq (.seq (.w4 135331110339543426 382605705105444374 254669972126477215 70159822052468886) (.w4 104218865440855182 131389528905682726 13593178620504990 112672374714335834)) (.seq (.w4 67485405991471070 392737949503260382 355303465346731398 57361343406476538) (.w4 135323813216587990 77030607114278862 117729655711664318 125051411065383859)))) (.seq (.seq (.seq (.w4 170648360036795130 136448622162676478 366703549947518694 382598961748967794) (.w4 28502972895668082 120826774104901214 58478215370573602 354447997987924102)) (.seq (.w4 133636363490727523 132656960826311038 136447655720594254 67211430033298530) (.w4 131379079075139094 134335811772427186 28502972895668082 103938275188615002))) (.seq (.seq (.w4 382606877401359370 135323813216463770 77759573659817934 365004460663048162) (.w4 231306668660397667 55247506716689258 78728927183914 358394952836391166)) (.seq (.w4 13581814072279850 15410770022148043 26107235734979502 71569060951823430) (.seq (.w4 126876896791306802 365288117538727882 77056117852278022 117728805321115762) (.w4 28502972895661802 120827765986362974 146447263087135626 154604759151356854)))))) (.seq (.seq (.seq (.seq (.w4 77759573659817934 59041182468868502 58478215322342562 13591984521160838) (.w4 382605704926662066 4583191073885958 305897661846979118 28500567881885334)) (.seq (.w4 40216151781607006 360256507434575869 328275678646701853 136454733882919678) (.w4 125049306434840574 206256198762695086 131379671711025014 185844499778447306))) (.seq (.seq (.w4 61013143806086578 365004460663048110 354448234484666090 103939267383723614) (.w4 382606877401359370 135323813216463770 306567587991459790 349805396099794554)) (.seq (.w4 117729655714163634 116894469541668722 358426116956818314 113083394547191581) (.seq (.w4 95211112098237922 133633266891690734 118853708838805222 116882881593158590) (.w4 119276771606859062 61857006004538730 131379078976440190 154612146317109194))))) (.seq (.seq (.seq (.w4 134340476129848258 135329912285112178 126877034407438283 146307461915420618) (.w4 393717592889823290 154604759151356538 201618480324611846 363360098358044619)) (.seq (.w4 249604637895098865 138701354104331574 347273829759552726 32021130915020802) (.w4 220610177183455026 139552225769493298 131381192256327542 57351396346498298))) (.seq (.seq (.w4 324614665577376706 115620474876923970 363317698114945626 354451051777427578) (.w4 85755322064250738 58337520807126374 254668640718752898 90285158283415010)) (.seq (.w4 355303465346731814 113085795370835015 71285335350912154 254670135367239654) (.seq (.w4 136448347266550526 126885851941514050 123357054948681814 76351975133751242) (.w4 333810298 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1799,85574071582269758779511353066082551933715938130653969269020401680),(2535,1064701280236960883702800703647),(1496,180359352245701221406630677468387219114932025104138379),(1231,112187060167443043673812653482843459180788569720752119818405501719095102496832),(759,180359078269904252133886108254579060118763460220158010),(961,596747551572718441805879181370),(2576,2819564449236769587528954766794781),(2396,4746623651378198885657839190286475),(2043,2609467614132918891971786209223183239750361116),(2381,68795905644717849733940206373048557707),(1098,40047172044626948306357678563345834042),(2797,596757828475473058506987896890),(2796,8722032888608910914644247072350350),(285,1605823811596137000452142226654955716019986449),(2559,172884213550857751922496169596856035549201),(1432,596747551572835543643937407034),(1869,12698222892163722497099547492785754387424357875716),(2546,2102857730914093779149078495823118751445248585694438083496939156422253251257076429082673759600685)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120826305920177761 119279653870047298 135319964837941546 134345960804525914) (.w4 135360823139314298 78748124779718793 322503964002027218 354449583083032358)) (.seq (.w4 208372694281557494 58619330805311706 58338556170283234 58901609150613110) (.w4 332398748569372294 41308031232842241 374440065678378090 273954632859062410))) (.seq (.seq (.w4 149115910866929218 71998479530558042 116894469516234262 62278406680807342) (.w4 382606099930482658 365004469253245646 113932488280546567 374438029967822630)) (.seq (.w4 1626459126572310 123368411107622982 98449036526429414 58196740343139134) (.w4 354458503763536090 197810106967206810 208366402358808342 80152681061263994)))) (.seq (.seq (.seq (.w4 221699175669107078 109988793437856978 372745018253314514 119005531594492014) (.w4 72692972503242230 70265874431411914 116885239392707794 116752018086864083)) (.seq (.w4 131380848440446342 95781982043318342 134335992139679434 208366402157095834) (.w4 135892471370290678 287572145926383474 75930278315370858 136456065361054206))) (.seq (.seq (.w4 72692778988020946 332353638506106726 392738778324734094 197813083391208386) (.w4 355295919320403734 297871716620084455 72410084269559266 123360564033292286)) (.seq (.w4 163751793692054038 145744971452452646 324761742380308246 28502973152569478) (.seq (.w4 98730258251716086 207986499616575254 307018893462677505 363490394551026026) (.w4 133604105224659517 171635670040642262 58056002894497762 116894469491336190)))))) (.seq (.seq (.seq (.seq (.w4 95354280624199158 382605704865450742 179090225694282511 146440528554955286) (.w4 32440392761807630 71997574293426990 123357055274520086 305480036722741030)) (.seq (.w4 98733693953050494 28509484068309654 135323242028797238 354451464168869114) (.w4 214460776293672818 298580785765227469 250306478689034902 39900493271338374))) (.seq (.seq (.w4 11610913683082486 53413529933747835 282813720277623854 114070455465224450) (.w4 28781170892017466 46381650660625654 107042200792541018 57915248233483398)) (.seq (.w4 191615866419087982 121819534008060802 59041182493779070 97329935730682074) (.seq (.w4 392739100307949194 212873781555269383 56225844351799194 298727286215640210) (.w4 30480440270989658 153908450225098458 200201553303375550 365004443482655322))))) (.seq (.seq (.seq (.w4 186270251364976842 92539028322977826 135471508753548930 235781252697366390) (.w4 174867036008290198 23720763127960030 55240793477023154 633325140378222)) (.seq (.w4 54537423908175874 136872904746010106 194575494075321638 39903362309230490) (.w4 137149938732566730 134478546399728814 118159964383153930 136837962249601838))) (.seq (.seq (.w4 73862750213306 224688334568623058 56235400704633470 127017818944638778) (.w4 140255724094951174 92539002472042390 103659007869651938 394139053776242306)) (.seq (.w4 59041182493779070 135471508753295494 135360823072335730 283241868312514361) (.seq (.w4 392446492990964938 12176728630958530 123497212637944038 140537224893894406) (.w4 354448779878535058 214425591602416986 96619552444328258 108722697247196802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57915248219067962 59041182493779070 135365955637028998 270997676854942281) (.w4 186838166332837186 12316933362485762 9331532745082462 20768510140022786)) (.seq (.w4 202455062678940286 371618753324853882 123497521867991962 355302606281583450) (.w4 72010729627510 30049032412530158 283379212851817142 384742859002020974))) (.seq (.seq (.w4 634562131203921 119417388860381770 90148063139925378 12318247598623638) (.w4 71366470895198 382736233386942062 251439263367633482 12316280793927094)) (.seq (.w4 101972945471210282 99434301942205574 59041165565036178 382606001434601690) (.w4 354448779745504154 134486698216590682 214422211756887630 106755232684744555)))) (.seq (.seq (.seq (.w4 77477767657622398 79176513425311902 136877208342271023 125187733274823010) (.w4 22876466965972454 16401073769878434 37788030825081470 371626883770686282)) (.seq (.w4 114070455182492182 250446545974005098 11617021332496178 392731523957719106) (.w4 46377286773575046 135462248600241262 140530615021931958 283385775778507386))) (.seq (.seq (.w4 125194326108576587 88886291860230422 87048552832641658 132789954287568930) (.w4 88739067769235314 245098156712858358 382745841264951634 46376719830943786)) (.seq (.w4 87048552574551150 127017427991858954 224268956653263690 283385775778507386) (.seq (.w4 232710693325835658 140389933288460178 131529750816262187 41167959718045622) (.w4 115617064672888382 140530615021931958 245801899950680698 73579170285293294)))))) (.seq (.seq (.seq (.seq (.w4 98307216688621161 186268885538637738 67344732934967098 245801899701635106) (.w4 120263901459582730 138703638919581422 355302606584483738 22876551899357046)) (.seq (.w4 14285428581007878 218635690467591654 2329794533989326 46377286756404470) (.w4 232569075455951982 73572272367534890 58338530389859313 319978372896589998))) (.seq (.seq (.w4 73539213936363190 274090272289659886 57357503679366054 224268956756935466) (.w4 354451296728977254 140538410544474746 214422211551235418 86908016031803250)) (.seq (.w4 9224002869989054 46376719940393490 283379036681866586 2323046987409266) (.seq (.w4 298546564452788058 53838607095766066 30337250239775254 367677317717102298) (.w4 12599825928097394 119419252952865298 299000038911052754 137155539621849726))))) (.seq (.seq (.seq (.w4 140528983074605258 39900493271207826 58196732064639298 76494091324164678) (.w4 75227630044777390 58620327321864498 101974341323008226 367969302357673618)) (.seq (.w4 134483305238178426 28791659213299574 383688179635268546 283234202113998978) (.w4 96203185191721410 36674160964345066 355291860299353526 283379212869242246))) (.seq (.seq (.w4 39902748328396070 96619552278260674 101974341552506498 367969302357673618) (.w4 187684664624523898 127017634154485758 134486655312660854 116893326923734902)) (.seq (.w4 58619330775424874 325845071947442402 78746183454499398 289579144142849746) (.seq (.w4 392738804267686858 365003893715963270 13019968202146602 308710290074015743) (.w4 287543554 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1857,306288361906681040995468193371368032796684),(569,40561599243667599373733900933402635890513880252474),(624,12656114599361085966117203986600323550379190546608049787207738),(1477,4888573282108954096446126062043212),(2582,155656776413638561904248651068727861585931999291613201),(2105,53340425407095098158152311913044230204),(1219,22016477881271987287752873817465933563796705083449),(1523,8892231458018994782266),(1438,38388006895674401757585437),(2733,172884213774011299586388843615479509803036),(1291,2843688057486250787849451964156009475061457035),(522,3488883966157200874988477631143943),(2010,596749365994735781392539197498),(605,4888570806229650347483466348372026),(1535,2537992974660637259258405991116352452476705970589006307357),(2193,694244821240119922231230559186852122976398)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 364301340389876781 117728783835794326 198765940098410630 396821260509840894) (.w4 382736233119810470 337000093072433734 120261599192616762 392739190793634926)) (.seq (.w4 77768601368200826 368241427240650722 57361343406484090 283385775574548850) (.w4 9782765154768895 298586489587311246 123498265238379754 116741817469835262))) (.seq (.seq (.w4 46377291051379322 28503445270367578 355295923312469850 364310131027976054) (.w4 117728783835797486 58619331053686010 58338556170283234 53386601669265014)) (.seq (.w4 384987401591653882 283378650125508066 57351396272833830 231161825004399295) (.w4 70383817523746 49752323533899274 120544319616388798 367828569280288486)))) (.seq (.seq (.seq (.w4 137158966888959794 390206366648052414 140389362294392822 116883701814330662) (.w4 58619330775427290 58338556170283234 354448234493707894 355295665623598686)) (.seq (.w4 32863179925725046 232009569927374854 292956337251485682 2182549928214914) (.w4 216106289940991414 85220683131717214 71004590551009998 69174337458079466))) (.seq (.seq (.w4 371619144090322570 59041152388761218 382606001434601690 46377282478877594) (.w4 134486698216597338 116893326923734902 301531019120844650 191617335356365582)) (.seq (.w4 45390994747495982 55520941414876786 228778333253731198 34552292489496058) (.seq (.w4 382883314294787434 121950749716061234 140248624806046330 39902748041482134) (.w4 149538140548173050 134477386821209958 354447435316661494 79173472288573454)))))) (.seq (.seq (.seq (.seq (.w4 394137236893142454 214422211756887818 396678156663564931 283379037001027226) (.w4 286759956886431602 149396372335431662 258297227704602470 107597630307764014)) (.seq (.w4 176839886283542130 16399561691045882 54402841270485006 382602226082448878) (.w4 39900493271207302 2325731372371194 355299359347902154 28785096520179574))) (.seq (.seq (.w4 181801939237021530 371335865354620721 119422817746879530 121819139029927366) (.w4 149394259344822162 2323047009554278 229237860318652250 352541670838977)) (.seq (.w4 229198346369438994 53130032061289358 2323386224283014 283385775679409590) (.w4 354448242874325458 64639067883376486 130115091727583830 16399561837841346)))) (.seq (.seq (.seq (.w4 35543274812678762 493725858988578 176134609552343042 382600409055956454) (.w4 149396410902712210 2323047009554278 248053592117028698 187925279614379890)) (.seq (.w4 109011056768124898 326446452129603430 371337643379854206 181764203652653402) (.w4 392739637470241466 72553742329515398 283385775679409590 86907888296042843))) (.seq (.seq (.w4 184157801763899350 92959758981072878 225815630188186198 137152163842695514) (.w4 72552041484200578 394139053664308662 89018361970625786 283379036908228362)) (.seq (.w4 231419301091416014 140249195717403214 309028040434454422 140393961854409365) (.seq (.w4 372888056913167934 231453371772633826 132791032322659594 140389924700236410) (.w4 355295923377342890 53378393759752054 53833727938855574 121808461534135690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 53727754132981030 231309408685727213 38915257974200806 53691353963103274) (.w4 140389924621720022 355300437394916462 149397377402473686 329505345930858342)) (.seq (.w4 203438859206329978 121249531769984174 392729827492562614 87048853177437434) (.w4 135463708816903918 92081203208464242 368384346583927138 131522779922760058))) (.seq (.seq (.w4 36671829070912122 71850188034736190 89028145961568682 394147012337798922) (.w4 116893326987955950 62280571462819690 80118950425726874 86204411107025990)) (.seq (.w4 90003941285234298 392731683211906714 61154070210479998 355302606595624374) (.w4 299817720209940342 93100956052294642 104368223180228218 382605704861386862)))) (.seq (.seq (.seq (.w4 18334243734357886 137151867139850706 19214311727639170 255649662742370662) (.w4 385418363109312010 46376719709438322 149396410984760430 57354806466255314)) (.seq (.w4 123499012325969766 283385775778507726 399212178731475523 399245718374393714) (.w4 117731326517515977 49899095436726291 42573092486579622 240035133064807650))) (.seq (.seq (.w4 121809917571436562 39902748129038226 20200388825256058 228628056315855942) (.w4 250901507695513446 136870864696057721 120123769406293170 269583219588271474)) (.seq (.w4 232851761489582738 33856104275843770 38915257720963618 493657106613290) (.seq (.w4 250866215869022210 140389924599172390 115617064419132710 32865835065086102) (.w4 228628056315855822 57354815158813482 354459113433662030 392739302447587190)))))) (.seq (.seq (.seq (.seq (.w4 68159433758024378 326169688611686770 98312817270528270 58337495021324998) (.w4 125192410491717610 392739302339576190 67487192748723590 60458427431192266)) (.seq (.w4 127027766273969978 134486711179354690 239370126229186394 93099972474905909) (.w4 29488586399750418 20770528666914098 20205246413089874 394564525893550086))) (.seq (.seq (.w4 148411815403259486 282954620924268390 394146179114143470 214422211556741018) (.w4 61715710231224171 350932725196491230 219907722383789618 272538148360880662)) (.seq (.w4 298579746363212238 202458627504016966 140538058322282046 39900493271207826) (.seq (.w4 58066199357623658 58478215337936494 2323046987409542 305052510320306010) (.w4 392737949541934962 304909286915606251 203016479286431366 190210067783685226))))) (.seq (.seq (.seq (.w4 11618485789854182 79170002017259182 355299544048928490 39902748041481606) (.w4 77759423273700714 59605768834451862 354448242797643378 116749849402878134)) (.seq (.w4 365004460663048070 135505726504119194 128567700680420369 392737949314000754) (.w4 304918576020688118 132226896978840038 79170002071267474 135463558479159874))) (.seq (.seq (.w4 103939263334000498 107033233229423702 95642262389589634 394141879785301750) (.w4 298575640433037067 311522784816341314 116742964344856370 53099044681089842)) (.seq (.w4 255653588282967430 205691749908029914 183879724107502750 114070455350922290) (.seq (.w4 190914326527150282 121819139143307018 327288716436899110 112804363319838498) (.w4 28782583801775774 214424380386651074 116749849402878134 350965896199604102))))))))
def a6 : List (Nat × Nat) := [(2735,425889761521066488968398626861),(2037,5128757870069809397787),(1291,12856981854891724150453852806434853934582885822484521236684829),(2195,47135725052928219008205205475712464752858143719431),(1701,1272640748392266596998191620103),(381,1739001313560445922043031952389616511210616536387984249726714350059528),(1028,91278437761867532650987534),(1782,4237330805488204613237619102627960890453254176),(2010,72845381591154267102388282),(1202,1064701280236960883702800703633),(442,188590803621359964113352584067288886169091959777919022),(1356,2799282042353865098514431092187165),(2493,19435384461604526943705808372593855390427082413224329814163485)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95643108770523269 202314139525947242 128429136612495106 355302606554992358) (.w4 327288716599438274 58478215529048986 202456676605601926 121819972370242794)) (.seq (.w4 80118950338039706 131240458920200306 224943108884336402 121671349106051186) (.w4 38915000166715730 9782314150199310 159104974256800010 355300364545360202))) (.seq (.seq (.w4 39900493271345786 77769447727369578 365004460663049350 354447435316661494) (.w4 78608082910089919 128005468081949746 355301206226046558 77767450359565702)) (.seq (.w4 28784258867464598 67768663565739866 392739100307687042 285213631138860810) (.w4 190078023279124794 140389933515609394 222546306678981926 300266165161494054)))) (.seq (.seq (.seq (.w4 11615698287788246 123079059004924566 168824034122993218 140537225094565642) (.w4 282964705749437802 2334196640582902 297424208041289562 1196829252193558)) (.seq (.w4 365004443482662746 308605669148010678 139684403287233417 10766458948750606) (.w4 9367347295092738 7536961323077610 120269690902348934 354447435372366230))) (.seq (.seq (.w4 58619232035478906 119005531850606206 127971873928577394 392737949532892178) (.w4 298582885882178579 143484315586858254 396814783935614258 206825853112757190)) (.seq (.w4 86343666841227162 67768663565732310 119004685456574082 13026019641068930) (.seq (.w4 327288716401902386 46376719760698266 297419809884153690 190914403773515966) (.w4 116040977771859522 120826804133504858 57915248497992790 382598425110849670)))))) (.seq (.seq (.seq (.seq (.w4 80121127786581302 124204576621529202 143064362084011434 135464984591929326) (.w4 255654894013322998 350932558662271346 116742624913726842 354448779728070514)) (.seq (.w4 214425591602416986 282964705749437802 58619867645020566 135576096572900990) (.w4 122091508561283930 131239608487716666 103938305313417074 58620430588388438))) (.seq (.seq (.w4 62314441739535998 367120234715483605 382599559007112870 87056979311921002) (.w4 131947891587188927 91835207698024774 296889358813825594 78746617160605990)) (.seq (.w4 132224586478191762 187113147407075362 62278754673954358 382605705069009190) (.seq (.w4 39907725996134298 120833044526076118 57915248497992790 58478215337937478) (.w4 365004452072851274 132504777051637483 118714732317321030 116606612198067678))))) (.seq (.seq (.seq (.w4 10208314885341522 633651589616258 44263299462397962 352203886323630082) (.w4 382596577971733350 283379217163955098 146019609117263142 58478215329942890)) (.seq (.w4 128572837568522374 135565698248025970 133497206635039042 259027663026197762) (.w4 42995485238697914 244679285363769350 354454741307294158 283379217163954810))) (.seq (.seq (.w4 299570883015935602 189261026321567302 215964143417368873 81137432283384034) (.w4 183737998996703547 42402776661954774 158861110206861242 237362112805413157)) (.seq (.w4 43003207727776902 283385749930704898 140537224887476546 170221998627000739) (.seq (.w4 353744173170760206 333766334652293414 158825826884059474 116603545404900186) (.w4 118712945661251254 39903362309236570 120834809987408542 61011812232398450))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126745247316117122 140537224887476546 53129920251335075 74330901653218) (.w4 214702505410101834 1900452193834242 116603073059299622 354448779745365382)) (.seq (.w4 58478215365198958 40747791682709638 135567450794692166 53842777371510150) (.w4 244672752718515818 298575077646866390 140389362259532502 58620430552728870))) (.seq (.seq (.w4 140535524300621438 149533583831635927 8234773286946298 8272667618775022) (.w4 241723188224663845 67631168611618486 140389933515614042 58619025832739950)) (.seq (.w4 128564939345561214 87189409203595122 318419488797822674 249035481991551706) (.w4 124915316436566602 67627934431126798 158830010210386154 39909894867062674)))) (.seq (.seq (.seq (.w4 146019609143485086 57915248229027898 299563611671439494 120830682288950854) (.w4 10207610665635734 324761742653196010 214422198682332058 284048284148378562)) (.seq (.w4 124904884028244130 118433171312017826 116603545355751122 118712945661251254) (.w4 69184151726139226 81136946650351302 67670686578443890 124910686346223497))) (.seq (.seq (.w4 84375682677539234 80719755071786278 355295833145936186 58619025832749690) (.w4 57915248207791742 16264290618157190 140389933391225690 329226336153699622)) (.seq (.w4 149397407450334758 1909068004003970 140249195684107886 124878007027699606) (.seq (.w4 87189337210947934 67633032669626786 135609875197927722 10207610549634642) (.w4 354451287993557314 151654159333795698 324756214839716474 107042845305277802)))))) (.seq (.seq (.seq (.seq (.w4 81137431981524610 62287477648852594 394141879785301750 56232531813761315) (.w4 183879332439362906 396393296180906470 117023584551112142 183877426547992362)) (.seq (.w4 28643933979879618 151655486677912878 120833044526075966 107033494916506710) (.w4 57915248194422430 116039835172276042 382606052704979614 58478215328636282))) (.seq (.seq (.w4 352725262217848966 38077411741509430 127439533044733858 205691694178309050) (.w4 203016479206741150 89160551266330158 95634664650509482 176840499359221962)) (.seq (.w4 18788512692643798 158822258034540882 56225561007299634 265503202541375022) (.seq (.w4 140538058322290870 354448779745365906 327288716702188654 67767735665372058) (.w4 58478215370574818 57915248233481886 63299101395986566 5418601784087641))))) (.seq (.seq (.seq (.w4 5700660735311874 217510709640764942 153907647063592798 382605704930208686) (.w4 140535524022882194 30192281305581994 215094375814522 16262780068233802)) (.seq (.w4 355302606453285158 92543546641026962 299570883016459906 118857715108646810) (.w4 122089777605839410 237361528896037158 28648799951324294 355296636453983322))) (.seq (.seq (.w4 46381650460479378 146027172261734234 92536666026741098 299561519987623754) (.w4 327291572863831962 223002109006254294 58619274933242282 146308295353894526)) (.seq (.w4 282964705747079226 273101111413478491 241864428500485358 140389924597868314) (.seq (.w4 273140569329442678 179512571352521749 273104933999683314 116606603307057490) (.w4 216245386596130166 382605704797817258 58953050 0))))))))
def a7 : List (Nat × Nat) := [(2192,8282992126534060837110221373025207227804097038587599059465835417377538059),(2493,4888555942485406760395921678614557),(442,1477480615455103558325202160129519368850977147532251349020),(590,89727839118657954556170959045625282612),(1305,694259442748083460733689843171261387554942),(58,18909716358632598358959424102478664028649993494532),(1435,128721027351049648091707834547802247232970704659005452),(2018,1269035028864451996908274084453324108779515000805908619278),(72,2687512054221741974658819997823652679966523450),(2506,871548175663803387930875265055),(1128,314474552821496182110719049759),(1940,36224039060675671233429171090441363482),(449,3396874023075089121261520646963184800779565372300852412664942112391646997742600188580186005986004985075881557284210699996347558782647129437884375068)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146301251408824069 120833044526207022 58347674334333834 61011812264642166) (.w4 66781722838108038 95642262389065330 214422198867920618 63296996846676930)) (.seq (.w4 186694182037956517 53837486127124018 272538148360880662 140534132669350350) (.w4 354448779745365906 355295738627818606 34415403546350971 44688750315896854))) (.seq (.seq (.w4 51165041354147058 124482310621955130 30335566659264070 153900358721146454) (.w4 193444551889595310 73257812222215742 63265342945040386 354449264955427018)) (.seq (.w4 140256935558326130 151651187349458838 120833044526076122 92543533991142486) (.w4 108721747770934914 59183414589720178 58196731760019086 158366760695441542)))) (.seq (.seq (.seq (.w4 252980151614117346 120264184619144822 58345676966531286 95634389732492918) (.w4 61011769476585666 365004460663048110 355302498971888250 392737872028700734)) (.seq (.w4 202032621461151594 202075877292975962 180925963459822777 323205379346990138) (.w4 177689005547917050 158826381031314718 299565909757854034 87619272139413110))) (.seq (.seq (.w4 79171642643778862 134197114552258062 140538058322282218 214425591602416986) (.w4 146160346416877782 327288201116197902 69175299731172250 112804363302536902)) (.seq (.w4 58057531863271042 59041182499538542 4118473458002054 1055670913405594) (.seq (.w4 73823893004419078 36662487510884646 123227394415460414 355302606347898386) (.w4 120264463865424794 185846114736605102 58478215322348154 109851138426775686)))))) (.seq (.seq (.seq (.seq (.w4 5700183996829230 126034696647544330 216490119332146 232005884878198466) (.w4 152921462596108290 36668959758295382 122373567737036862 140538058322284034)) (.seq (.w4 327288201116192658 58478215370573986 146301079537657990 46374220402074638) (.w4 114494689506076506 252275699646269770 229616839379978426 325315823500332446))) (.seq (.seq (.w4 41173620456359094 140537224820107062 39902748262207382 327288716702191662) (.w4 58478215351708570 228181402334472326 138417057147192034 324329557114946798)) (.seq (.w4 231308137378418402 176423940171959938 4434311107511726 300273612904136706) (.w4 195695544164227302 132226660735584370 140249196027258738 120824351706383654)))) (.seq (.seq (.seq (.w4 108721494367996066 59183414589720178 129523856292644494 131941530799772566) (.w4 290981549718437890 122652787707814230 112107504907522274 114070455276082826)) (.seq (.w4 72975946420659466 87054234916293886 120264472655364442 146019591748653270) (.w4 77759573597555594 101967752829405062 382600533653259922 365004460663047878))) (.seq (.seq (.w4 324756219134543922 354448779651787674 42292777371992411 120263905441162242) (.w4 129411472933431207 176418343816603558 232005756000470218 72980035017449766)) (.seq (.w4 265364071341952254 2182549979338170 12179593215282682 140249196001827110) (.seq (.w4 151790009282400150 327288201116192822 112803165015967662 108158527234182162) (.w4 382600533653259922 365004460663047878 146166591215962162 282964705747079230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 394146153057420398 392455596989585358 122488776962152678 19917951656598742) (.w4 302099188630752678 211434816340942 298574639543032334 109849030714661590)) (.seq (.w4 247349926199364070 117030228915196322 122373902809372866 392738804179479442) (.w4 283379217163947930 67767211705699690 61021377243712646 73827951694513794))) (.seq (.seq (.w4 117737725927556206 116608394477871499 331513959305650470 20908650349796726) (.w4 190069819874149394 140537224779080074 327288201134411666 382600533661386670)) (.seq (.w4 365004460663047878 146166591215962162 282964705747079230 394146153057420398) (.w4 68756556273784782 12181912496314562 355293690049136690 39909894867069562)))) (.seq (.seq (.seq (.w4 146160346475211714 69181110924157966 58478215328630470 131908112884639878) (.w4 130921421242967870 87189409204642334 32018777180800930 129555362783891078)) (.seq (.w4 354447736221540498 151654159466833778 120833044526344826 57915248497992790) (.w4 365004460663049186 68785823351377206 208934179576152993 83107950159531302))) (.seq (.seq (.w4 298721823883987374 72842445897404002 298574639591919062 254102778626251478) (.w4 187110866936336046 121819139100577334 283379217163947930 311805123186459942)) (.seq (.w4 146019609143480534 392737949314524174 57915248207792194 354448234264602758) (.seq (.w4 287986184820426334 298575593025765390 213147740279604110 20762411058007962) (.w4 267753095269228567 143067579019756470 26962015865865102 39902748111736406)))))) (.seq (.seq (.seq (.seq (.w4 128107319957327158 127866513167944110 60591287666680282 327288716442929174) (.w4 58478215365208986 57351396346505350 129411962410306786 60633516084112062)) (.seq (.w4 278034761723748645 118436972357425438 87189410289487422 127869124437413434) (.w4 118996022522357618 124454029641974350 226246308257661878 283379217164207802))) (.seq (.seq (.w4 382599490211611942 120833044526075966 58066199357623178 58478215365199470) (.w4 95632873563170950 384991348735672910 127826674186790746 33425155915846370)) (.seq (.w4 275778907637481974 72836175110410394 60587547029872934 151648923768662650) (.w4 365004460663049186 247349977652069162 384991348882345878 145743657250925590)))) (.seq (.seq (.seq (.w4 355302606593926158 29488417655853002 128142099552738810 148414658941616134) (.w4 28500756847595414 355295691660919374 15693202775645691 18929194331476678)) (.seq (.w4 270290944289604118 140535494198886862 325350522477023126 318426807379889721) (.w4 368525015343768606 13450615768819526 254105875346427134 68762381670354426))) (.seq (.seq (.w4 214414781175768946 146308295155196574 120833044526075950 66788573622117462) (.w4 58337692579464818 28510051232843382 394137236715546458 220757550296762275)) (.seq (.w4 223712926108815098 135181044124821306 397102563895348878 68754182467030542) (.seq (.w4 121819972371024542 214414781244572966 146160329231896790 327288201116197902) (.w4 77759573556276122 88597515305420486 58337692579989122 64063094))))))))
def a8 : List (Nat × Nat) := [(524,164641815340525220575577102809735005748722880924352540),(2788,33898234826922648930903635152439861265),(442,4888555942485406760395921678663738),(86,2765564659424639339544995662994940696568643609),(488,159214669399112629961577765146175205939312640467815657907262169116)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119004255969421445 62278089126511402 152913622993054658 87189410554516582) (.w4 354451103390436770 382599490211614938 58057386082373694 58620606388700782)) (.seq (.w4 59182409614165630 90145993026373262 122655042647166002 88078468749404018) (.w4 217371402401813605 298574639609874614 40743754205305558 122374989272910898))) (.seq (.seq (.w4 384717840921730102 140249196001821022 120824351419469718 77769447727369098) (.w4 108158544414575750 28510480444622482 261666427607394138 18366248802910338)) (.seq (.w4 268606608516913602 2182549928214914 46377282478869894 268634431123948654) (.w4 190078096281767337 350930827801075154 394147012338591578 120833044525815758)))) (.seq (.seq (.seq (.w4 350972746983613526 168955790731057241 16263484224377762 51730138752031214) (.w4 140249195907456046 53130031902953366 28788618219949446 501369844105282)) (.seq (.w4 298574880092389838 170651568360853262 254104290539278318 53132114911366930) (.w4 140530099747882478 255653210316017558 68796264310965042 90286120391742193))) (.seq (.seq (.w4 56226364038647566 272539836287200279 253969909525452726 46377286773575578) (.w4 291829199049950318 117867897879595774 68753834668918542 354450927125080246)) (.seq (.w4 151790009055652474 116884650949938538 112813215224368354 327296168222459522) (.seq (.w4 216491540958751642 259032946136122206 140392754952994986 30339684754493330) (.w4 6685230553045002 232990918420277446 53411498202301062 53835901191262914)))))) (.seq (.seq (.seq (.seq (.w4 351075130054607382 129834832093577218 20624113039384130 8237186890269154) (.w4 87190406975659058 223000639927029038 126736159177646530 112523627366909858)) (.seq (.w4 121819972371033010 354448779745365906 146160346312674650 327288201116197902) (.w4 64248430867327898 94929297836410798 58478215370573794 61576192464857222))) (.seq (.seq (.w4 157698701892094622 201054284714283106 107033232960458382 64248542647224522) (.w4 116040977633707650 211038589247066499 223002590084933594 382605679079654190)) (.seq (.w4 58619025832741446 58056690050729598 59041182473717358 396433163094796422) (.w4 186692395136128225 14285428496341098 20626359369007106 140396487287046626)))) (.seq (.seq (.seq (.w4 114526349102482726 72552054472643485 135180073511327011 115761397052282146) (.w4 79175589815326342 95633221553948686 311814748204238550 146160346631835862)) (.seq (.w4 327288201116197902 92536666026748826 58619330810677026 126701749246559870) (.w4 117025405808345906 176277516009416998 298581661799612546 78472297654455914))) (.seq (.seq (.w4 76080735072750870 2182549966359038 382605704853655186 46377286773575578) (.w4 324756386539317082 58347674334333834 58478215337936502 365004477843441754)) (.seq (.w4 99012175384318867 187118438728535210 89027222757641630 382605705069007762) (.seq (.w4 103938305330843014 112803470251992150 176320027589281410 232011167655199293) (.w4 331516265807282638 2182550187213394 382605705108721070 283379217163947930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 327286247123649830 58478215370582938 211721818974342 228910021094740918) (.w4 299278907098997030 140249195672962066 123889593563680662 53837584911373498)) (.seq (.w4 80266509615638 122238825954875114 117023605982822986 355295511000187114) (.w4 28782034035085206 112062610906349634 124204314636782642 355297207568236902))) (.seq (.seq (.w4 151645861656200486 324756210544742618 392737949298789738 66781722838109318) (.w4 108158527234182162 89027600437413522 112062610932573990 298539915883252786)) (.seq (.w4 46377287010557866 394734108398133562 56225144257187374 89027222437039502) (.w4 355302606392338334 327288201116199546 58478215370582938 53837785660500102)))) (.seq (.seq (.seq (.w4 233559357336391418 55527371064157186 150946352887696998 298581567527786946) (.w4 118714745281384114 56232574552839086 117590683572702978 226520988327810642)) (.seq (.w4 140389924700228998 39902748041486198 324756210549854422 69184460937694570) (.w4 58057531913865378 59041182499538542 58619026124641442 2185526660761214))) (.seq (.seq (.w4 176277460148103002 282963429925529458 249005937906887618 298579991072279854) (.w4 20911562565291534 2182550095733050 92540570262113706 140249196027258738)) (.seq (.w4 354453907848761238 327288716702198722 61011812441992090 350940066266154626) (.seq (.w4 14285553204496967 139963434333836194 222862814517599798 253968543758885158) (.w4 270994318188679066 2322566080431590 39900493253903146 351078616724375134)))))) (.seq (.seq (.seq (.seq (.w4 131941766997413334 99013201910371058 253824782688525366 13026019733343618) (.w4 46383845175525442 354448234262627438 81563977063302750 159953693998123302)) (.seq (.w4 246924294944785226 147567751248285014 351075735754713326 354455187826477254) (.w4 392732589373197658 108722881700375162 95633002496462074 304067378780243830))) (.seq (.seq (.w4 26118895570233202 293371248007254974 79024509996967674 68471448924917382) (.w4 116743797504415938 355293668767764134 140389924682803834 146303162565199142)) (.seq (.w4 120833044526207030 282964705749437322 69174436233152114 71003924824000674) (.seq (.w4 65655822931266694 350940066265892474 92536649122906922 109856412700748738) (.w4 382599490211614154 397235192580214846 58619537200319902 392737949541926526))))) (.seq (.seq (.seq (.w4 355299535440488271 79070101315067346 308007564769693089 79027662449483170) (.w4 354032902504382518 76774694456207502 62138347811318810 355295816135019934)) (.seq (.w4 140249195784383098 214414781175762838 103938322682286298 77766097713833046) (.w4 75225972139428246 350940066266678930 92536649122906922 272124181268900802))) (.seq (.seq (.w4 270994412772073766 140526453001886818 57351396272833830 143061209583487159) (.w4 33145308497249166 774071258908178 19351999519719442 57354158011649414)) (.seq (.w4 32018214750422231 149543629686505474 43566501288026406 46377286773575578) (.seq (.w4 57351396346496110 369613159291748942 42263327631286374 141653104551337170) (.w4 117025422778764750 328275399355341078 127722025996192818 10805405485238))))))))
def a9 : List (Nat × Nat) := [(1908,4138037454044396566336381653458961),(2493,596747551572925629931142783034),(442,234135538665713758230280447236295247527965),(2821,46588018798500978398926733375657866847541927673920),(58,234135538665713758230464914684179370074157),(1120,4315522267167658692770153089059574950174081070),(1352,74445165671960310015736356831331852433),(1261,281787697923719033700997010207423521464337),(120,84743477659568281517959305456159809662),(2804,33898802776484232780940008674784682001),(657,596747551572835543643937308730),(1803,28581566279748413749514169679155142685),(937,4888555947019395092784844951207982),(557,25922481481478924117707738441706741789),(309,154911502212401302078067100772963667300501992052621324),(1605,49330296861298973883841354035493692266470408552464),(2515,91394913749181255533264329327368343712396608076041461339860886930912845202942446153755974105194708915933577074060816039339728912)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151648314083321677 392737949314519258 112803263781734002 384998538448144002) (.w4 46374220089725878 354062215708224122 149534159302369573 140527385230639110)) (.seq (.w4 125716174190609194 32021766502426362 119004389379479466 134053357611159139) (.w4 125759659828121218 205408775999390078 223000639881809114 116743797504418242))) (.seq (.seq (.w4 382605704827971406 324756214839706918 392737949298789738 71003924808009506) (.w4 116893623131244162 384988032957088554 78464883488171866 42260385800726362)) (.seq (.w4 26952390940630226 183032674985247958 129552420769045922 109855627831479746) (.w4 354028942350551806 131953144381512758 120261599347681138 151790009218172014)))) (.seq (.seq (.seq (.w4 327288201116197902 112803263991327642 350940066266154626 92536649122906922) (.w4 223713019305372610 99012536228319826 255653773057662486 265642080149773358)) (.seq (.w4 120826803845795342 77769447727369098 112803358283204486 59183414590244482) (.w4 118997113714706062 62137351638156074 246899544342204046 140389924682924874))) (.seq (.seq (.w4 135181379262389099 365566036196006762 351076096532090574 120827761909368822) (.w4 58619330783414050 58196731760019070 123050532841655546 382605705069010386)) (.seq (.w4 131107753248069479 392737949541934962 353363080931771178 254112377943559693) (.seq (.w4 28501091628296894 170619825652827430 43563524843965746 58478215370574022) (.w4 355295914688456838 57351744486579254 28511326803004778 277993054570087718)))))) (.seq (.seq (.seq (.seq (.w4 133353299518653254 164740125967978086 140527711522979894 71004023581771378) (.w4 28510480444098178 99009456622996706 355302606586711810 327288716729452534)) (.seq (.w4 230705258348882842 160232042116743222 133349670035850138 124774497494699622) (.w4 116743934917149054 99015010095933262 20770528645811970 61575569914793234))) (.seq (.seq (.w4 57354553232919778 116885308130919210 64249560455784182 58480113737860738) (.w4 355302606568105046 283379217400408986 126146684776683470 131205348652029334)) (.seq (.w4 289991675819919394 151797057390708406 328553438338942886 194440914541849498) (.seq (.w4 92536953887599594 355302606338720562 382598532256965878 392737833292204190) (.w4 127969589034029270 132198469646620054 355303843359823134 123221604666616795))))) (.seq (.seq (.seq (.w4 354454934491311066 278453124883130226 163337909143143998 382598532256965878) (.w4 67352914833247194 323486897320954438 355296421616495514 395548644888449571)) (.seq (.w4 77627507532173858 323486888713063386 392738804173579386 353361281151602054) (.w4 18371638966551137 21499066564804674 229898542040032225 354450987254491582))) (.seq (.seq (.w4 376020016776816498 11902894295813581 307412875955342590 116604619244113182) (.w4 241717583343584746 229902248813601526 109851135337769406 99575219870043530)) (.seq (.w4 92256548305046526 58618961533405586 40746215205045874 77478360381589706) (.seq (.w4 126737950229727390 95632993815693894 121820281608670434 354448779745365906) (.w4 151790009055645018 103939104194760550 54254634844490362 49892403862241822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 17387760674471938 115623193266683914 282963502924893546 92580792833742798) (.w4 122336718040138337 355294613411272934 21466755628214906 76353615764592718)) (.seq (.w4 44261950842929766 282963502966315706 354459392678504182 77628418111998535) (.w4 365849336564485778 95632993852009478 94367657883281266 324615477351352442))) (.seq (.seq (.w4 151656629165428802 56232234415654778 119423406235782602 190632499389993954) (.w4 86211222915451538 78040717611828882 194436517489215654 383169535529126314)) (.seq (.w4 21609885304162886 44261950841356830 103937514997095098 355302606557220202) (.w4 120268832082045562 282957348532716654 350933160043547862 124598645355384730)))) (.seq (.seq (.seq (.w4 86916112977172506 145173337169532394 232573361879190478 348961018624287814) (.w4 131241429532871138 355294708152085466 140530614850228114 293237339566574842)) (.seq (.w4 394146045762932102 58057471774623514 58338057663751290 58620524792325098) (.w4 151656628950475774 354447435398586218 194432582276061134 355299359355768238))) (.seq (.seq (.w4 77627434528615362 151656629110376058 395652292008022234 131946380011050390) (.w4 293236429024987294 214425591678708634 350937562387124438 309130844725612199)) (.seq (.w4 120123344046463798 72552591434786510 355295657088584162 46377282461445018) (.seq (.w4 116886772733120662 240030666262390586 31604214183172390 17387760653501998) (.w4 21603786501721302 120830480335831050 394141879848603302 282955638876743514)))))) (.seq (.seq (.seq (.seq (.w4 288302933550997507 324615477351360314 151656629165428802 17387760653508458) (.w4 21603786501721302 120830480335831050 394141879848603302 210625725819103066)) (.seq (.w4 218917818387737578 352374167110246 76359993999033578 146441043959941754) (.w4 382605679298154150 151651187452619674 353367358496776042 22875272957593061))) (.seq (.seq (.w4 168960751601782378 9359478932314182 16400059889421202 11617021333019582) (.w4 140255749910765362 149394061555601302 354447435316661494 58057471792717966)) (.seq (.w4 53800932895171706 56232943991455746 217097172008141266 176843365305355906) (.seq (.w4 9359478932312490 129408475110244354 392738803915757202 39900493271207826) (.w4 2323046987403414 122097520363153242 21611779690401374 382605704861783326))))) (.seq (.seq (.seq (.w4 39900493271207826 354448242882973910 66783655791889054 392737987910765530) (.w4 54396549198548647 56935411522934810 124915677290893070 80152145067837442)) (.seq (.w4 90286120474973566 16402121600076690 140389924682803058 138701422638597414) (.w4 2323046987403162 116884354626430810 394846502212831102 46376719759640298))) (.seq (.seq (.w4 140530614850234202 118292060473830359 99014902612953038 247350278484593158) (.w4 20337097525242838 21610551045324810 115624494731306866 63967059054235770)) (.seq (.w4 65664064972982734 58339127132882910 324190593360798698 116887112272122074) (.seq (.w4 138707577412454270 394141879785295770 232575323440654070 323635451691210446) (.w4 179513907030988434 152773161702068658 4865428492318 0))))))))
def a10 : List (Nat × Nat) := [(561,794795288064133650181962178572),(920,2230308660044370814122269925803111885994057744),(1754,2576128492271382861468653171695648),(1497,4056942486414071714977280497819706),(1975,2231226006742707498336103587643406),(2493,72845160104105901323722810),(1633,24508551597794503611533995085393616868632960326584557820436508),(152,27771876455204301352952196299994648861178027393053),(2510,4888555947019394975683006087774254),(1444,314474552858389670258138259485),(937,1477500819893289941903203883600988564645760870548989255687),(153,2687558333952972667265217566839147807201771549),(1132,124400198109060572379381114111072820722618767241254860322671543251035360410671385168189679963231132170016988013796986206624844637597184469597872681069785688032986365959)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 190217468111300285 67484285026765002 86345810040786170 63967226518898654) (.w4 324190576154838658 355300738223383530 140248624806046330 151790009055645590)) (.seq (.w4 140537091752923290 394136214568642362 95637667050225730 56232375915618154) (.w4 9078266107822695 121809926161113046 54257864566968218 22906376997372178))) (.seq (.seq (.w4 179091900743355021 109117233770604078 188101075682921450 286754257270574250) (.w4 140530099632542994 353499561529234 43980467304989930 129132385908857267)) (.seq (.w4 351040221747547742 124908483114901922 151656629140000530 59470636332787451) (.w4 349525390005438818 188106367050385610 231446426902397330 247352825217353298)))) (.seq (.seq (.seq (.w4 17381661937304166 44261950844109074 94374392508522290 131945864359119754) (.w4 140255749880088270 39900493404376982 392736596428530334 148693685598104186)) (.seq (.w4 353331177715470182 394136214568642294 131983123417989186 122513721093066177) (.w4 391185245810525670 9359478932312490 11618485916336130 140248624806045554))) (.seq (.seq (.w4 116746305735689510 11656844038701874 217089235839033337 123921096027735534) (.w4 121671289202743194 176702056390264838 190067865724848894 104219591281148234)) (.seq (.w4 355292289906052554 140389924682803834 140530614850225446 2323046987408214) (.seq (.w4 328553438340786010 58339127110600522 151790009384248298 275778696933179723) (.w4 210907107221508318 190069768395361170 280983054915540090 60169891225084890)))))) (.seq (.seq (.seq (.seq (.w4 58056002857012186 355300738223383550 140248624806046330 39900493404376982) (.w4 149537109834535126 116751459790163814 11656844038701874 58337546637486237)) (.seq (.w4 89019942471535746 190069768390117246 94366816223691366 123216025502419850) (.w4 116742624913723046 140389924925679474 282964748431459622 318282118569594070))) (.seq (.seq (.w4 354458074123544378 56225883208978087 124912851130689463 215119233192234142) (.w4 289998380175262854 354450987254490310 126738667737524858 117032895175698290)) (.seq (.w4 502689478280714 392732005235493294 46377286773575046 355295657110218586) (.seq (.w4 129836434125129527 19217726103952590 54395041397277738 354448882743313914) (.w4 129800546449303410 176840792603435866 149403660807505718 355295657060140826))))) (.seq (.seq (.seq (.w4 287885509605393610 58056316432485266 120263901403882618 151649276190861946) (.w4 64989823903532142 68188556610179377 19216866036786374 54401140250840682)) (.seq (.w4 49751863971745246 124943422912538458 38219533348834921 132508157264334606) (.w4 229053919627643310 43137416778420154 228628056290296902 149397381852235046))) (.seq (.seq (.w4 355295657060140826 68894258379694070 121818456222664306 151797366653783386) (.w4 140530662094868694 18930843756431159 87190917937037714 106195284865125654)) (.seq (.w4 64954076960461762 357688469248090102 128567563293361846 39900493271082866) (.seq (.w4 138702539434299606 121818456189767578 106751487660330330 95643108749674098) (.w4 185669915044020690 129867387894433826 129834175189159469 355302606288655646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121817244866776934 328553438338942746 395406115017042842 225674407549412310) (.w4 68896745399586322 70863329295140466 151656629110376058 395439217400287450)) (.seq (.w4 73991599231529 145172435331778950 89027214139657774 67495692554145386) (.w4 355302606243432246 350933159941443478 293230583849226138 63977216626857934))) (.seq (.seq (.w4 86352475761216474 151795274702982202 64994170421062554 132481224456219617) (.w4 121669077034011054 53130031920516366 117871372487564958 118862960339392482)) (.seq (.w4 247350278484593554 126736163462130658 283379213069258310 115617064637236518) (.w4 131952177986998394 120272211968992502 58057471743437434 324190593360798842)))) (.seq (.seq (.seq (.w4 145743519756520094 138701358318298074 282957348296396698 17381700485196698) (.w4 64957697458765834 310091934907967222 122093467005551462 349674270747332142)) (.seq (.w4 355303851945823850 293230583849233018 106751337347222918 95643108749674098) (.w4 151795236130331302 140530614952337258 44261950877011862 214424273070791354))) (.seq (.seq (.w4 348963264929639395 146730894134946790 140388563125216218 140537091752923290) (.w4 214422512196593466 58057472046337414 323486897314669690 282957352601856922)) (.seq (.w4 91554200868783927 106196311529955626 87057812597314498 155447783703350219) (.seq (.w4 323212032305079902 393434889391776930 382604377924898210 97885399269050942) (.w4 328553438340778970 323486897353591802 151795274702982202 104218766705634202)))))) (.seq (.seq (.seq (.seq (.w4 229590035617483946 120691851749300602 354452988863517634 355295524002409082) (.w4 228778353459170474 184299385445747930 228628056290297034 39900493271083930)) (.seq (.w4 140530614952202370 355295523908159354 318389008695362350 177971403919527130) (.w4 122382922323662226 115765433059616626 214703488309098 25129602684490190))) (.seq (.seq (.w4 152072343103144794 122230871742287170 184297478430989958 104219591281159086) (.w4 140245407842897354 149397372969354534 293230845642346650 382598532256965878)) (.seq (.w4 58057471743429182 323486897353598074 67347520441494426 318288672674482602) (.seq (.w4 334607107751257946 272400979988123042 122372464078295458 14149307145627506) (.w4 210898723409038746 75993119533998 87053483390076130 148694901107527574))))) (.seq (.seq (.seq (.w4 293230845642346650 382598532256965878 328553438338942886 355295523889818522) (.w4 186515014284026710 179657273262673950 67345544792311802 110129067133832598)) (.seq (.w4 58619266352482710 323495010495956602 382605705044894966 120272211968994202) (.w4 318286465088688342 354458074123544378 107738620099268262 118853730530561806))) (.seq (.seq (.w4 247771700585236050 112944701531431730 118713868925865542 349110504741865462) (.w4 67344733235784738 46376720038170130 115620478918141786 76352967339216742)) (.seq (.w4 324615477351357094 151656629165428802 240732824599332358 125858367710629226) (.seq (.w4 345443723611412734 126315754904291802 56232106537198162 121819972371025454) (.w4 209686418 0 0 0))))))))
def a11 : List (Nat × Nat) := [(153,21104030001713084650798572028639543303),(162,3958571491005377150590242675502822122454229004),(2443,347129557522868124755244810954296348098702),(1336,2687563780631163446166988781139312541895557150),(2494,2687521583457345168769033335028002517300871192),(937,4888555947019394975683006087774237),(2541,314474552858389653765329510407),(1256,11375264313437771569086330446782926329401695318837769318888298400060792860),(922,120901474224457681749549195),(461,4888640130871628967835681526644794),(900,11953042405647642886830893426567728126742522271430086184263708),(1599,213918728100317567802664482174930575025380922273070918844257759336684299750238696632451575990848250298375)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 354448779878537469 148412215175742574 10914480545140582 37930103879304750) (.w4 225152143579480082 92791844006603781 124343540473988754 178529075255121054)) (.seq (.w4 79166707766726682 345410649196399786 204146453929232694 355295678546250058) (.w4 83706342167358074 83670174187849189 185705647885714222 99012664934338058))) (.seq (.seq (.w4 247356630741224790 225113334296546354 95632993913743042 283379217146783602) (.w4 394136554092430630 138701332545342678 103938662011309978 146019608858266234)) (.seq (.w4 382599331309752378 10915790520527770 352374168290822 64954038329607402) (.w4 82929899146782454 309133640645937626 355293505420729918 46381650443184762)))) (.seq (.seq (.seq (.w4 56271839063123802 107744221802859969 192891999959321854 68893876135464354) (.w4 58056011444717878 86063613466971558 89160551272612698 247349926297275562)) (.seq (.w4 67346150382700094 55662009872878998 353499449721326 324618342182487274) (.w4 64954819901982842 355302572164845222 140389362294401658 394146153057427318))) (.seq (.seq (.w4 148411210049851606 140537091752923266 145181982045607886 93104026977117982) (.w4 299847023684423426 58056166105484250 302659157994447994 392739637454245518)) (.seq (.w4 123077349574905222 21571279227788170 46377286773577362 106996554943497326) (.seq (.w4 293236450616870530 104220742390590362 283095672207876239 120826013790309954) (.w4 28784941781819534 123077852070743002 121819139146587018 323457503697112934)))))) (.seq (.seq (.seq (.seq (.w4 129839569394666582 151656629139999970 289150161933668570 132367733224840766) (.w4 211327915208281486 84514633517306178 89442631778377106 128423600330834298)) (.seq (.w4 36668960032758738 78611123688243262 392739637246233498 39909894867062150) (.w4 126597659429638294 104543612245842826 11895116110040537 241864750457359666))) (.seq (.seq (.w4 158262864142210074 120830020925197890 102671028155256898 97048370289773550) (.w4 58057879843440554 63974433428932242 73257824855983914 123077852070741686)) (.seq (.w4 248053686646678358 355302606557220582 120264468396583834 138705429947289814) (.seq (.w4 353363192401700598 304072313719821605 58337851547387574 134233011782362090) (.w4 127160171442671097 323486897314664166 315572729731158230 240032251144645638))))) (.seq (.seq (.seq (.w4 134197664172811274 208928372741573870 118857436856910698 13760720989655550) (.w4 127865662660873785 141655870636105890 156574362187533634 54819397078162234)) (.seq (.w4 286338647180646334 38915257749799458 54395041397276918 34552640431392250) (.w4 61294816271214450 49048292487531910 116038709987446066 228628056288723878))) (.seq (.seq (.w4 354448234264594010 323486897320953822 206260635434029274 68900692406372218) (.w4 392729806249985650 140530614952202454 295763780078374802 253926892319870638)) (.seq (.w4 140389924792894562 126142501345890150 162063098701619414 58337851478316990) (.seq (.w4 46096159699837930 14004340047151494 140530615025991686 21323475416589122) (.w4 355303465587386202 315612427268030863 240034312729071674 14007849117361162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116042687341996666 354448771051226714 257623873351557954 366136416783109718) (.w4 128003754354477990 61295808412063014 315642440202520658 72130280238818989)) (.seq (.w4 99020116739952286 121953756270364542 61300691789876534 70871352042130142) (.w4 151790009319753338 190491856441221899 80153558061620718 223281002491481342))) (.seq (.seq (.w4 156571007808117018 45395293923770914 496225620526162 54402020764090370) (.w4 213856740370089466 315605095693883862 88314936539417658 324190576154838658)) (.seq (.w4 119004389355365354 140246313889235550 149538140781088662 45107410873024958) (.seq (.w4 228628056323458418 28501087427039078 325184783722284154 121820281290820854) (.w4 18059507833573590 44262638020264478 2332092192332474 21331421092578426))))) (.seq (.seq (.seq (.w4 354448771051226714 133639773705109903 74805941486682874 317302354879776910) (.w4 136448003880455078 128706750552022118 135892398148100482 355293535283773838)) (.seq (.w4 119285838276143738 398785485432391374 295763861601488474 331797284506013510) (.w4 295771997355052702 115626689385138254 328553438303684302 60175148308563934))) (.seq (.seq (.w4 392732593679697538 398642776610672854 325219993980833310 19070399971393985) (.w4 315639798905373074 146300164701494637 128144148252137466 366130966224773898)) (.seq (.w4 311808537903564942 65243502087049430 283909681258761782 156993439237473830) (.seq (.w4 157028756861554814 63410362504913045 116040449478953110 65099176933560366) (.w4 128284757015203046 87329971728093550 354448015466761786 128003221767391038)))))) (.seq (.seq (.seq (.seq (.w4 127827185092732786 65137115711480586 164743162366857849 77338855536926594) (.w4 326443578560153838 392739637275857798 46235806145123558 63969477111517314)) (.seq (.w4 354448229860969270 317578048817272102 116186885206550386 55381199420887102) (.w4 29631617201414022 128144148252134974 141371078974089074 26247702896908226))) (.seq (.seq (.w4 73679874299469702 21325361211575550 392732589373197630 65241517577153146) (.w4 56657655964565570 228773449580582851 151654159222772966 46234135739313050)) (.seq (.w4 75930789433114690 190494721317604918 148552956731269954 283909681058746214) (.seq (.w4 194010426843267426 21332572276985394 63967179313320062 283974796183405350) (.w4 12455428780922117 223284451355460518 65091850874459530 118855547077205894))))) (.seq (.seq (.seq (.w4 41871131709348198 190492096850630522 188239919321779802 392732589373194846) (.w4 46234135491062394 149538119148839746 2324120751378278 132892652536136486)) (.seq (.w4 78322854079963914 166434168237402278 398642953779087870 2323446373490902) (.w4 60167911304012826 70863612529282178 58055994265110346 355301816255456254))) (.seq (.seq (.w4 21327474115423130 14005250690978006 148698848371213602 18333341838020454) (.w4 296156784469541670 127160162852997878 296049916386648287 17381661984498714)) (.seq (.w4 146301079510122506 120833040318667450 46241956588097602 115627832146470770) (.seq (.w4 74841787590312542 339533354923530105 74806134863236758 382605705069003150) (.w4 181627528015220030 69701022 0 0))))))))
def a12 : List (Nat × Nat) := [(2480,39050535018860220968775870539396898844),(589,33899370852338371133626892300659671098),(204,314474552489364700298591051783),(2083,42374254129622142403609305617502707789),(2510,72845160104091606665658426),(1519,344186021233599388611936624700),(2242,1918092774770100891776273736440224923523317768),(1115,21103786506321093255569537416189779975),(462,18270688559419365125584817436128245588610613608456),(1883,222111819038869),(2310,6085148765112853518941446750945309),(2103,18910452381235774033387795140896254298199890837532),(99,2676371210857978445146015755692868430746566702),(531,97711447693042184421468849195303005252998888120610151678056445594127294398476)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2331314760388025 115627522883397466 328553438313645758 323486897320953822) (.w4 151795274702980782 181588828340562842 126175000272764990 77618560996150814)) (.seq (.w4 58619017252505566 323495010495956602 382605705069012090 74841791696415642) (.w4 251997175499525525 351987618480670 74805662514480362 21325257912297330))) (.seq (.seq (.w4 317584959391990158 276445895481692006 129408139913397834 36812561983151398) (.w4 21327529841202534 286586420641730406 104788449957217302 58908510933158054)) (.seq (.w4 70722759058851442 75930621664757726 123641626846235382 67352597009203334) (.w4 354457056086265078 119005531866998642 74837586923557078 79589427026928169)))) (.seq (.seq (.seq (.w4 58337460652155882 70300538015385574 98730094831011838 354451292524709758) (.w4 151648283798481818 75931639633088730 382605704861260782 167692379191159355)) (.seq (.w4 45673655247640238 307029927247555126 382605704857060134 12043872149376214) (.w4 132651673526642783 32159377340433110 32194067791812638 167275432129531749))) (.seq (.seq (.w4 121671714092024722 110553023093608230 98026330154407802 12036695346843426) (.w4 315714476498685174 364021140858014630 167268251095605518 58338843681691294)) (.seq (.w4 119003573306852978 311808537903563358 123356776128909526 167305252314097522) (.seq (.w4 292522876194852709 120968026652214182 110837607623232686 364056857690180822) (.w4 292669562007126141 10775425751945338 379920856473607174 292667839856318602)))))) (.seq (.seq (.seq (.seq (.w4 58057355810901358 115765425390430314 87474742382104358 21325257928412206) (.w4 251570577860398398 120825189003624790 146159891106564730 109744684508718090)) (.seq (.w4 57210659102072117 120833040206466094 363598863997145154 131382209989257786) (.w4 151645071121780502 21333714948401010 118153911449659226 212025108876824178))) (.seq (.seq (.w4 189333521885108054 132786823143030790 365566006182094878 70301422908542438) (.w4 65797299165663558 77902376714962570 327431751801964706 109988797771097066)) (.seq (.w4 371621214277930066 372745018253316730 137150411246602750 335458113727662315) (.seq (.w4 63968270171312386 326444892894203094 251720338852350662 75930621946431098) (.w4 283384624517154686 196122905262005230 70722952365412678 80300707947907691))))) (.seq (.seq (.seq (.w4 86202362416016282 93803307765270994 354451240657289282 372745018269439646) (.w4 251570319942683134 355301481066736250 113516059796283254 62983429872331015)) (.seq (.w4 80155941889313578 113088557232236806 58900444983003766 280140987852064746) (.w4 119004887499999466 98307835083426638 372745018263413822 58057295653317530))) (.seq (.seq (.w4 128847230109944426 382737916951470914 127016449032918250 354447792036063090) (.w4 19076632271424235 240732824599331310 355295665652567402 283375360172559574)) (.seq (.w4 337245207909958946 382747584780116322 355292216998039118 122097254146613110) (.seq (.w4 187536888720065922 378513477079864990 4433387762026934 119986721202704182) (.w4 36810195676501350 98308904669741118 93382482575562298 90012999078447506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 317578375284066174 355296078141785378 251570577900110430 98351995869932158) (.w4 119417127014043245 52432198438299198 148834058176365718 235983007423991946)) (.seq (.w4 113093943163555617 58900445051554422 280140141743646038 58057063716952626) (.w4 372746100545750650 55522998676815874 371617911426057622 254523754252930530))) (.seq (.seq (.w4 117023571618893162 362479904859301338 75928525773407014 139264291268664302) (.w4 208366402157088670 94514159165808311 238025162432906930 49048648972305826)) (.seq (.w4 52011025356490250 255791808867926022 301822077502824122 28500748348497986) (.w4 326444764177040986 69316183356282598 58339011168503434 312799360993267274)))) (.seq (.seq (.seq (.w4 251570577589872962 140812150049017994 116748105428701030 276621773244139386) (.w4 341651070223460990 355292216877714154 398783832091372154 343191206501877690)) (.seq (.w4 276627215023941942 208366397871820646 188388808418731502 392739637455028622) (.w4 196505146869219934 368672182352285730 72693826962788894 65664064972982042))) (.seq (.seq (.w4 151795253227882462 166292626759979222 338548471517484002 100981310499267750) (.w4 338405062478726938 151652321262904298 95493927141576922 338830559601330194)) (.seq (.w4 151649112713929738 115022788024929014 98033558558020618 206542595841918806) (.seq (.w4 369793748936102430 163750230317925962 63968270197787850 58339814295668594) (.w4 323495444369180274 95492604354569338 151793058556087522 134625099325180662)))))) (.seq (.seq (.seq (.seq (.w4 283379036785943198 56654322314219242 778181543003522 5139115509874690) (.w4 192743853751468158 123076056924756690 251572493245032718 131101258970899266)) (.seq (.w4 355292216827383538 354448015476206202 56647752042578319 59466851537880378) (.w4 107737057820480258 29489582953270846 179092149958282546 118998616920756258))) (.seq (.seq (.w4 63967059023826194 100982135118825574 58339127132883566 324190593360798698) (.w4 117167547589923030 146723279075480258 20341130611467226 65094097030152202)) (.seq (.w4 113511619880357434 392737987910765958 240741272920198186 70942425154002) (.seq (.w4 283379461977217558 125889754557120910 140530614951552882 354448015153505090) (.w4 5281453938939110 125893254667763966 166145031267979299 223986377864056866))))) (.seq (.seq (.seq (.w4 382598579493866538 9362584285809974 58056642810152654 2325083058939002) (.w4 129415419876541222 325174467432883110 234961238974205434 138701323860250518)) (.seq (.w4 21322157098995610 322968194344101722 322926112012042889 325179122968500922) (.w4 125889754227213414 18795754288121122 140530615031889922 354447791792000918))) (.seq (.seq (.w4 291934591428140918 330104256577741082 163753048059352814 322924226560067602) (.w4 117730540760402586 63967059211518350 58057295659731046 74944875126400122)) (.seq (.w4 151797366598731386 167129964979523798 5281712639772898 8940655519404014) (.seq (.w4 70301946765967622 374014078021998110 117586672108774310 2323034030679066) (.w4 246827507864504190 0 0 0))))))))
def a13 : List (Nat × Nat) := [(2260,163145603128491633528406358975944922286920776615829534),(228,27119041243831963120438694421905620365649464785289351836983313),(666,5999206746766644313542651019508705651162464286),(2625,10345153024496379202445830295871647),(671,91389171333864345088189170991666135179),(2405,190087290065662704834502293157396578056618729102467102),(1034,179610698165797910500610180620518939105104245686009886),(1181,39050636458147151959157975659993768078),(2627,21924955618893829491319618088622485599814563668026),(99,4868273532881054001098384539598894),(2281,7200569880221353907574781979779086),(1032,25944163168711008948391769247838023463531383603212),(2294,1471370839374093819191675229984177923886786407072614850618),(1753,1301347928240986763362657543659246012829267685744317008245061178473653327518292008223304259448732729091793487099605532686)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70863960650095461 324190584745035594 317575553736319978 18788740533522554) (.w4 140530615031889922 354447791792000918 151790009349382006 22873786012239566)) (.seq (.w4 98596147681496218 120830480415132574 278171273040929459 58064554146205042) (.w4 67486638738444902 148693685579358898 146439227222855526 240732824599331394))) (.seq (.seq (.w4 110411979773545834 58900445216967822 125300039151192042 117025422746517654) (.w4 87331668380157902 146439227233348650 67495039613078138 104641675093019390)) (.seq (.w4 57210486081687370 168964891952222022 321092650576053350 120833040319324382) (.w4 392739637424885826 239187890798658850 234961238974202122 21326013846589286)))) (.seq (.seq (.seq (.w4 355300437599781262 29917051341344982 315466801963140682 282117935573568154) (.w4 392739637424884982 317577683783978294 138703965222143342 14004030909648794)) (.seq (.w4 322968194312251226 369510001582346037 371206324843121774 93100724125764750) (.w4 71285717602731666 90286116059940838 16403264234000186 28359813239739074))) (.seq (.seq (.w4 46235858021187650 70942345072762 140389933288462870 128847230356226654) (.w4 240696988729550706 283375583716516774 242178321741451386 312554118304961725)) (.seq (.w4 105345461153507638 58900444997158382 71426021271077986 185144347148355562) (.seq (.w4 137158266705873658 72691610786011874 322927915965023946 239190531907847674) (.w4 283376343995977574 382605704869777302 117737725904235418 133604916805566862)))))) (.seq (.seq (.seq (.seq (.w4 341362826112860870 100985983528667570 136307601214476502 94367679432533479) (.w4 58057171337552854 32584884026942950 57211543828243810 28358954293857678)) (.seq (.w4 21325360998853154 61295804114078994 339251643455834778 315861690821053758) (.w4 95501967337130022 116041651908971830 80854186561302 29907977087944218))) (.seq (.seq (.w4 257233809904443434 94227199602927877 336294025963579606 98870230972041194) (.w4 67485492069206534 206677161434615370 47218078255622206 37937310844525082)) (.seq (.w4 149115601859969042 136136765752807562 187536867310642846 113092087583287558) (.seq (.w4 335450679072197726 69464252037269138 98026330333054898 392739302384537378) (.w4 60453110086569830 382605704857061414 71434502999082698 287608385517062074))))) (.seq (.seq (.seq (.w4 382605704857061242 121674896761855983 187536077193416078 111405050195941022) (.w4 59182955061513094 69315332646176394 136307248998329414 234539026509143846)) (.seq (.w4 128705341489487514 140816286090993646 148975181985943398 322926314175665954) (.w4 21333714948401010 257594643951593306 5281437736044130 152492798820424838))) (.seq (.seq (.w4 70303329923173630 112662195667806510 58619017239529438 323495010495956602) (.w4 138701358542693498 67485513445871830 190068733360409334 355295523853511290)) (.seq (.w4 365815493350729562 112064083806720202 112662504931396386 60870744043620998) (.seq (.w4 117166838933687198 240732833189528530 325179123062735314 122371317018330214) (.w4 9366342315609302 51158650409779606 123500159014209246 190073367630776838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234961238960839674 355300437289537430 382599150747985754 104641473257178543) (.w4 323488830120331386 39478495520170502 58337486420378410 314198605335563718)) (.seq (.w4 98728909368923278 124205461442201310 251994241849169178 234961238960834042) (.w4 317581532094208654 140530666616587554 21333714948401010 239228400647481178))) (.seq (.seq (.w4 16400274637793897 179375046379900266 109565610206110030 4578132469294602) (.w4 380765281457611238 12745326473186890 115619718623339030 355295554221965918)) (.seq (.w4 184832842878888570 380633885380119266 199612563998179934 28222026214607586) (.w4 48911214622999338 289709556744912898 185146468923018966 100981151563196654)))) (.seq (.seq (.seq (.w4 323486888713062310 151648283707516026 71990238322036954 311639604825099850) (.w4 136307343487600250 140952239222360878 33567383624557978 47077602834317314)) (.seq (.w4 119275672195768362 146018831465122550 146447263087136826 67346815983233606) (.w4 392738778143728118 239187508568985814 320996881725204338 121810042430499409))) (.seq (.seq (.w4 380768962273681914 392738778250544862 305894986190884274 382605704865457646) (.w4 380800886767426190 140950061453088929 11048917363261454 74902220646990)) (.seq (.w4 304771263856057530 12041638748956782 305896493970293582 135885809864084798) (.seq (.w4 382605705039649422 14006973161603678 206541363321545691 145040055939306014) (.w4 166145082643777206 163750071369664594 63967497076542262 328561538601911930)))))) (.seq (.seq (.seq (.seq (.w4 123077847769748758 98727350232882170 234965864777844446 138700898735034114) (.w4 140394292846861026 322926266702958490 354448015123483922 119005531866998642)) (.seq (.w4 128990982717079951 136031430539415358 30055933403831278 26818296819843398) (.w4 170616711599824710 78324391791633070 104922548587275038 277890386563375930))) (.seq (.seq (.w4 28508264186708902 138701358440845102 53805828914876314 232716839531905026) (.w4 140389924682793814 104922548790008559 117875049002378038 46377192454430838)) (.seq (.w4 283379105495060326 292421201350954778 90145370021106417 138143377555000230) (.seq (.w4 120824854149800938 123779009922932870 138700984633335926 136731102200663962) (.w4 292421338793844598 285353854333816661 17101252168063074 162486599299432454))))) (.seq (.seq (.seq (.w4 133068091969575062 117871625893254290 39478804814833826 58345535191451422) (.w4 73405954231572198 392731502545012406 394136206045285590 149397381652752218)) (.seq (.w4 136731097895341926 131808335225495414 134758200350812794 58345559887554418) (.w4 70308719928218190 90010370571177282 151790009138612982 67346910678814510))) (.seq (.seq (.w4 104922548789485523 246087893031521642 2182077729014102 292385694789209534) (.w4 119005531633425390 28503531258057958 283379105694297026 138701354020180094)) (.seq (.w4 355292216828956570 385558098816510586 140246322364352066 59782536832946070) (.seq (.w4 95492604376590613 123754731418617566 59747279661902906 127298289097051730) (.w4 136730758591221566 11339 0 0))))))))
def a14 : List (Nat × Nat) := [(1976,37910542407690405621999631802753518240081374429310),(1720,344185718485419458314700709933),(2220,5687362465956558237822467362930708684496945326),(1827,2341843273732809293052226974494211448460037560637661093893),(432,737766070895959746839610203850274976661514),(99,594271671494269287243455143994),(2294,2676386183947000643086678555537263425579712542),(1974,96718751605150746973298717),(1790,3568456831753781938588539513351503333887909919),(1723,314474552895193079814866313223),(2077,594271671494269277895525875758),(2834,98741221955364913097818307097611048404831213631727772480984965165)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20762930882227273 95492625968704587 213817253579918562 46373872196463310) (.w4 104641473257711895 103521775277903938 70863496547206794 71998519038907534)) (.seq (.w4 295623030685502198 20770953672854974 151649276097400082 283379165621063802) (.w4 137293137228009370 14015408273952502 392739637455038298 22589355810327862))) (.seq (.seq (.w4 18789453283787266 288160250110083338 293094849668776002 29355592567298726) (.w4 28080760678066034 9123569289200222 61295125556039721 313211630626832899)) (.seq (.w4 277041752300519938 28081164167610434 140530614952329822 223711212194398723) (.w4 65130810700269370 104921784146137129 188248376137818934 130930728382169486)))) (.seq (.seq (.seq (.w4 70871648425287846 72696709095163514 211855999700534 28077200062226114) (.w4 138701358219985502 61295808442208154 9078119994034842 355303465587376526)) (.seq (.w4 166285784857159514 355301468179336698 317188985204845178 295904256605495933) (.w4 29213407890844418 18087776173630150 382605704827830530 318000914177272730))) (.seq (.seq (.w4 28077779745312614 332457685174518158 125330377781479602 12459968671449830) (.w4 148135696432172286 32863614455055946 2330623201182978 207351652673323806)) (.seq (.w4 57215369445870930 207385311366554702 110834132973852318 58619859083398010) (.seq (.w4 119003573307508338 151796198092508458 382606847341437598 159781913768824650) (.w4 203580421231022566 19075828931037362 240738382327906314 317155617326041206)))))) (.seq (.seq (.seq (.seq (.w4 140394782526343934 45109970700017526 137714834511822854 46232336017990890) (.w4 21331434082869246 140530614952330014 18088785525670286 11479392389408626)) (.seq (.w4 18088785313997622 333481448298358642 119417513651930770 188522910382491626) (.w4 159537168090337546 372322797212077074 283378864938091810 288552081359443178))) (.seq (.seq (.w4 242712057412519250 113508256967233330 283379118292143502 277041752317691286) (.w4 138701358203076674 151478981465411482 146440202143601078 336162853426628210)) (.seq (.w4 128849253023419130 118853700148730618 335870087095324474 188388808445460738) (.seq (.w4 392739637455028738 21322156861230378 18130768543948662 123929698721539237) (.w4 26392009356938610 117023601815520618 56651359805708490 151648416874693442))))) (.seq (.seq (.seq (.w4 45107368156663222 122371317249933318 326974119728841502 100278512131841886) (.w4 203721953423335194 112663720602044874 110832934668143238 58619592786250618)) (.seq (.w4 323495010495956602 311811582846641274 98739024315617494 100947016255474598) (.w4 117026651346503282 285627014043212894 44261950875697426 240035132938978406))) (.seq (.seq (.w4 90849100444011882 98733097010662310 149537199998315418 251572033827835318) (.w4 46232336017992314 355295524095462686 21326018139857742 288206008667800350)) (.seq (.w4 288165808052577569 317996906956131742 355296078008487782 21322156861237882) (.seq (.w4 153063242426591066 58057295748731318 119981481330026838 117032436546865914) (.w4 7955828116491850 381617188306233406 392731502772948286 135892861902062366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 340279738670583318 45669824288071641 28087576789193566 354456734128341598) (.w4 119278893409042794 135886054675916270 167945456918013810 179371404230328450)) (.seq (.w4 342344166190292130 307019219652775786 126885228950660590 355292341382876822) (.w4 354448015123491450 267614024376025603 29355592567298538 149538140616069010))) (.seq (.seq (.w4 21326018139857742 121530125347685150 122093282586068822 175858103974171166) (.w4 115195796835341086 58338770657676306 293932634633475538 328561998470390762)) (.seq (.w4 98732422647588566 151787225988402782 151654159291844302 63971109188965843) (.w4 129271323740936998 310688032460710050 98592406947310458 382605705069008338)))) (.seq (.seq (.seq (.w4 138701353992399770 61299785496989594 67072040207223450 132226776674407702) (.w4 355293659900220882 60450370124327546 327014868394286930 109989222735613298)) (.seq (.w4 58337486422220810 71144975817841394 185425822404904926 90848095594422626) (.w4 128849356269226746 382605704921950846 283378551424232346 140530615109223714))) (.seq (.seq (.w4 267620943395750494 354447791788985590 94366812031981011 61294197750703786) (.w4 374717731134447934 282116462471614282 119005531841570650 283378495491869994)) (.seq (.w4 376795439711717046 231278838258797282 251154829054253610 221456706796851042) (.seq (.w4 118574965665107586 29207588072129310 15945713882825178 130534868867153934) (.w4 310686786797899610 235667933240304458 68893429507363442 328560636658779930)))))) (.seq (.seq (.seq (.seq (.w4 382605704795982490 149394254896769946 21326018139857742 144329981594108702) (.w4 14004271565709322 235709667362547546 100561803917863125 130114198408170283)) (.seq (.w4 64399360382670998 101403140678813610 98027124624263994 392739637455038298) (.w4 267899398053142390 492591964554758 287744853756412974 354448221599764278))) (.seq (.seq (.w4 282496473742643090 59183281495545502 87751939325625994 77162496694233986) (.w4 58060508293304358 78322227171764550 103797950169943666 367821873470317686)) (.seq (.w4 37651949054665374 382739785144540142 392739637455034922 149394255049854198) (.seq (.w4 117026788554639030 138706499613557070 120823990618886042 288586624474350042) (.w4 354447791799345158 235706106836624010 196547094704099113 196583734793807730))))) (.seq (.seq (.seq (.w4 57217195800077289 331931528917616250 281406654634073882 46235827896393142) (.w4 151790009252777402 138706499516698038 318173133665144730 27521985076724645)) (.seq (.w4 322644439606428398 191482907210746302 116742603550173998 140530614952202130) (.w4 100982921115537622 120833160408271950 219456799197826486 81555132058890))) (.seq (.seq (.w4 37510185072922906 322644306311578994 251146054627959422 388931835296554994) (.w4 59604364376741534 16681122855192178 98590181869161834 29206819503153158)) (.seq (.w4 311813614514545350 123641626699174102 149397407588095442 140394292594151270) (.seq (.w4 382605704869777298 14004237048163226 196575639093707358 46095691716300577) (.w4 128714786334255502 116045736422867742 374154844725151782 296325262))))))))
def a15 : List (Nat × Nat) := [(424,2676395714179565470665888029913642028921610288),(2629,42014858267595375028592685),(99,72542928649202792711856186),(2362,1240249705340246019289872407964237649962667331393795862036318871855120),(1473,17562309285998690402460),(128,4868273532881681307499828905254958),(1901,23097912572586042993105535966342529052),(2784,1020139065231094042835962437772),(714,653384684348158839855644509399539508314208),(267,188587606318871708885010678072731446222973142898704415),(737,23295503721384351084049101040282578442301130023052),(1396,4868273532881054001098385344962606),(2410,1379409132382428487295241701700479328602403575254135185438),(2260,42014858213553279011872813)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 318181118285784505 279268737152918969 343340302093591226 109294619230807102) (.w4 93382285007063670 58337486422214570 60449837277055814 376651798935571610)) (.seq (.w4 26107609536074174 342242933558158846 103796021610096949 119426202206022530) (.w4 153202271917380230 11755396450552618 73396445118012518 120968421888429374))) (.seq (.seq (.w4 148971179265429502 44966342941671898 339258751599052142 18087759064141462) (.w4 230459043910585498 136445851826333118 135892861895254866 23479652382741970)) (.seq (.w4 109288769602917825 58337495044000454 155271484906736454 109008230679644322) (.w4 311815130449383470 93382392420567826 312831929841951418 133630603828467005)))) (.seq (.seq (.seq (.w4 78188666490392034 312800395932665646 356703130711827914 23434546350198558) (.w4 139404641983073434 138700383262277634 119284854923405350 339955945188954254)) (.seq (.w4 73404953492262694 188248375889561270 354448015123481374 131386122760290818) (.w4 339294576252098002 32726982928171701 255372328021853586 184862769134505658))) (.seq (.seq (.w4 206534413874309782 110133301923096814 103375067544881118 58055994265111350) (.w4 354457391325324286 151654159344274730 71988121064254362 382605704858766070)) (.seq (.w4 207625130492366214 277018268554438046 52566948848271366 43982151105059878) (.seq (.w4 383583669078654978 146301075365891290 94366811764630538 98025810407001450) (.w4 354448015136598938 123360418129710326 289718545953787198 67063610204160834)))))) (.seq (.seq (.seq (.seq (.w4 70485973493419594 378096397312137857 49048357097504870 173610702035156994) (.w4 208091893671466414 136305664122233398 289718936674435870 355303465348694850)) (.seq (.w4 45669824152904247 318568408221420906 71444674446602 308146880587432866) (.w4 115620010924507970 119278786250081054 70485973493425646 79589427000322845))) (.seq (.seq (.w4 58337460652155882 168394567399049190 151790009085527922 177409132581259431) (.w4 58618935597665414 96901435257590626 324614674172676810 175010144182019030)) (.seq (.w4 301111500931536718 634347346788554 33144694267641870 98591238654460838) (.seq (.w4 123356776081329062 33745959729826530 221172779053289145 103375067655902878) (.w4 355301816008248118 221207139132975738 312230165946240725 59189625163811262))))) (.seq (.seq (.seq (.w4 265926570275964538 151656629015089218 135885508995910386 204111293458491250) (.w4 341509043979488030 25407349462870626 221171194302373154 203860006487133982)) (.seq (.w4 136307721394657310 128704800347859782 70442121644148902 339251480537534678) (.w4 196544049401502702 392739637455028738 14004237045009718 349205446288802398))) (.seq (.seq (.w4 138701323955671190 143907769182392218 286897710414079687 126883322156220778) (.w4 380597830119129694 351779117418514018 100420357728568922 194150343857736418)) (.seq (.w4 90998402087586978 206534409840955094 61856323070397174 117730527630003786) (.seq (.w4 151646071822028794 339955167919806242 363746696892321558 16115329347298246) (.w4 346994119854097182 217232472952343950 12033135074286610 203725990597037306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110832775748061726 58055994304564090 328555431394747370 208372226144800986) (.w4 120833791840952570 16115329627531362 382605704758755842 354447791798299546)) (.seq (.w4 11470614485303811 140530614840271022 21181380963115183 2331151782710718) (.w4 140530614839217698 324335049407827738 206535990152726358 98029113302258206))) (.seq (.seq (.w4 108723225251220474 63688732244118366 338552998332008058 328561538863016714) (.w4 67064426275735730 311808537693595350 251576908479140054 73396444973829366)) (.seq (.w4 349842362893018438 130404782942392005 293932016301574054 120823643012672266) (.w4 98033360951779570 136730758591218462 116041622058639222 137299665603462838)))) (.seq (.seq (.seq (.w4 291126169831411482 118997164931229530 14014223092624282 141934330555048779) (.w4 287749600023871490 46373893895161410 281694864229837555 98598561516298878)) (.seq (.w4 140530614952198942 391638660980874222 120826731149203201 391606277135477490) (.w4 349803918808911698 118574965390517574 136031430539415358 18093651502242798))) (.seq (.seq (.w4 355303465587376526 55381199470045018 133068075059581654 133917361691365198) (.w4 203723817602197026 110832775748062266 58337477871209338 328561538849769074)) (.seq (.w4 311808537683889462 98729545322795222 136031430539415122 98027378264582778) (.seq (.w4 146018788805617903 120828165609561382 265896313351770178 100982530284266746) (.w4 368663622475386254 151793393758708734 21181058710708894 233415171056274878)))))) (.seq (.seq (.seq (.seq (.w4 136730406347280214 137297097440698230 119004363402322002 149537861451590554) (.w4 140386072114564966 382605704755744538 232295395709459751 137994522576625098)) (.seq (.w4 77902415532465446 28082873556471378 136730754297696062 149538140623544182) (.w4 291123172047916902 136022849433174414 317859394893982330 354458207084678818))) (.seq (.seq (.w4 29203284535320659 291119061644553074 317859394876277338 138697222453530274) (.w4 355292341383008154 61300965779024506 123782153687475526 183171793231220258)) (.seq (.w4 18790226672298766 120824536059946106 16115329666193926 136736170230481486) (.seq (.w4 140530666616590182 14003932121337662 392739637455038298 118858371985542454) (.w4 255931940868266186 152352233242694254 330104870774581418 61716302920355042))))) (.seq (.seq (.seq (.w4 165722234506252346 224124452383794343 166881205652496522 182188580892511801) (.w4 166847919886117730 129409849574493438 58339320610497710 86344822135260790)) (.seq (.w4 59041182468868978 58759698922808382 151786792107843446 265504469498005210) (.w4 327288948398819206 324756811821154370 365004460663049022 55381843726541634))) (.seq (.seq (.w4 166003580766723114 120827418094801130 258890237004127351 100703138373111910) (.w4 253969909803719798 140249195781754462 120824544669667222 2326087786367906)) (.seq (.w4 40323036648112934 355301481063976538 90145713588182135 28368677845539958) (.seq (.w4 128426800219752562 61717836218569318 355301700294871706 103093300529663286) (.w4 330137667079833478 0 0 0))))))))
def a16 : List (Nat × Nat) := [(663,1190975698232577722493808771272),(2725,5132038957192619741894772780146830),(2189,42208100627662870679794882181322989585),(2481,344181487023689878227671973935),(2704,792318199317943646091152326703),(2091,42013013322962129484242973),(2485,179609236429978252190034489008166179182579439477784606),(2748,28581221478785150601061681215907930143),(99,8855337969873387782209),(1185,2576145826152015950926516175765533),(2345,558209031916648665147099879010421775118079424574915827528265155323224328200477143706770972702)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58478215362061477 58759698922808382 354448775685417094 382595289784722242) (.w4 114216333865428135 331089127106479690 58478215368084570 58196731786373310)) (.seq (.w4 137152395746780251 57211019711681302 54683569014771510 15693275823932642) (.w4 19492148579729430 130121731739025942 364304973717638414 180225497274715490))) (.seq (.seq (.w4 90003842343576614 366973071779890898 134478546451507418 392739637455037606) (.w4 103655327047813282 93944058090687622 58901608900789882 140386072323622534)) (.seq (.w4 354448775339515766 165728302409163586 355301863555272246 58478215359835034) (.w4 330144654916266118 15699284575715761 18929194331473122 26112230794265110)))) (.seq (.seq (.seq (.w4 12463078147264699 83388707871461186 80998622989322558 132929094004312498) (.w4 130261661650194618 78331585698664510 104779130973915646 151795291885735274)) (.seq (.w4 127165458641913970 134619576161341086 119005531841569958 74381547209296034) (.w4 59041182468868354 57915248219067962 140397320516085894 354448775339515766))) (.seq (.seq (.w4 313918916232717122 355295708627938010 90011013750951222 83424583688980594) (.w4 267194247102800961 98729892967288234 355302606303594214 58478215370575158)) (.seq (.w4 97321774991608658 151654335351293578 207766190109561050 36811999548611226) (.seq (.w4 125901462402039870 140397320833930522 354448775339515766 226383562366293779) (.w4 2331314939560982 83390825288240894 104781532027750118 382605705043709290)))))) (.seq (.seq (.seq (.seq (.w4 58478215376350106 21330377533237382 81039300844389666 137009686816565277) (.w4 267194307380454734 247487262246503206 128856369800347710 80998528504761882)) (.seq (.w4 59182641797998450 58196731786364558 46232915876194438 209736570979297114) (.w4 104646120228330138 36807575644608802 120826146674778438 128004596211591906))) (.seq (.seq (.w4 355294317297737766 58620606682049146 283379217373267582 82868888193008930) (.w4 123647021120954801 82828180285492766 14015056290849958 127834899014033270)) (.seq (.w4 78323992244326586 77064948303467578 58619798934857562 59041182468867710) (.w4 213395745711656514 82827639269951014 354448775339511702 298689397940888386)))) (.seq (.seq (.seq (.w4 85363684116596798 28221777060374694 87478431619555762 58619536933857114) (.w4 75226663643842174 93244695681369746 151796520242841202 120833044526335706)) (.seq (.w4 282119971587689378 128425279662788822 392737949532889922 53559485717586355) (.w4 49893082668933278 298574583710811390 121530534422322218 115057962670955202))) (.seq (.seq (.w4 129417382735842906 128426684120240362 120833018714070862 95494833423848038) (.w4 382605705041355862 103093730040286518 326442388853689218 365004469253245646)) (.seq (.w4 140249196036686222 354448775339511702 323952587963440978 244256965746692449) (.seq (.w4 141230071753016586 115763346830066198 118715750119968566 137154315443965198) (.w4 350095877675755658 67204025643636894 134478602508765694 392739637455037430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71004173906413194 58338555868415618 140386072323622518 354448775339515766) (.w4 330109470793862390 128005803285586935 392738804202154622 365004460663049022)) (.seq (.w4 150634183149027726 28502921370995930 76781699625848438 67204540967102630) (.w4 324753637835606946 196401486513508570 304630311765879834 282118180400860970))) (.seq (.seq (.w4 77759573658511218 75225972139428246 14014519144023698 46232915876188054) (.w4 330103341908567898 129411846585492471 313919316563795910 129274635158096310)) (.seq (.w4 48913589385494530 149260075895823718 298578380649470378 36812970109372446) (.w4 190069897428664382 140528450213980018 46240912972124050 185847416344356698)))) (.seq (.seq (.seq (.w4 58478215322348154 324756214839715974 196727809759710570 135181495148420001) (.w4 120826597746871362 390866555829161262 235242718360829982 209774030525373774)) (.seq (.w4 298577946778475162 151926185560316518 118715827490327874 177261411599321902) (.w4 196682536271678198 145738129628007330 119004389351826518 326443750398035886))) (.seq (.seq (.w4 392729754459245262 283379217163947930 330110595855614558 61021377372296354) (.w4 14014519143499394 123497212974634455 283385775778500334 71987292031855671)) (.seq (.w4 131100876789974902 354459517335311830 69184460989212530 365004460663047878) (.seq (.w4 330103341908558222 62144991288599542 299421327989607330 134619576161341086) (.w4 392738804202153126 58619601366355254 283375360492635774 194856122064806722)))))) (.seq (.seq (.seq (.seq (.w4 330137877552900730 31988597547143813 129271108963600582 207528265023819350) (.w4 124488310787607282 28368677858379822 355302980007559234 57915248243059322)) (.seq (.w4 97329935448737570 354448015165163146 95500270825972546 324756811840032814) (.w4 365004460663049022 14015365502405994 298580459432354983 129417932439356242))) (.seq (.seq (.w4 100706277998923094 120833207861583238 95494833423848038 382605705041355862) (.w4 326442388853689150 365004469253245646 140389933525041550 317584959368798070)) (.seq (.w4 32414881915014418 56517567017721254 329405641483160898 101264254565689606) (.seq (.w4 108721494367997062 97329935428290162 283379217088054922 366976593669718622) (.w4 2323944581171822 351639947545510694 29912843282875838 140389924682925370))))) (.seq (.seq (.seq (.w4 40322155869577078 200798622461009430 137151699700880573 57218059089286730) (.w4 28366448968142646 58620606682048370 46232915876185726 58338556155733850)) (.seq (.w4 321239632153511542 386965968700741371 121950470354312734 57210439967903642) (.w4 62562784176472874 185151390964192998 270149794435765850 127017634280312630))) (.seq (.seq (.w4 191897783912834194 330103882898680026 69184460963784538 105204435855150170) (.w4 93244695680845442 14014519142975090 117736600866859642 48881167859000310)) (.seq (.w4 29916524148752386 321412831885198922 125327555878257549 122098676890934694) (.seq (.w4 137712150204976278 152071501474376070 71004023826615618 58478215370574046) (.w4 46232915743025286 120827766016511730 366693405323764178 298822266))))))))
def a17 : List (Nat × Nat) := [(1070,15713016010923479752224978009645757896977084104716),(592,745938829958366034910805155341163943821454),(1476,23021327149640019780152165058161206500811191205918),(588,48119863392351336074676878035883407856948382947584804911515007304125844154640988415180812),(783,1651402469737097598957540946123453919940879025464975839784941253926924),(2829,37388716053057116007206278030329888796),(2301,4868273532880094693834912617152558),(1397,2576145826152015950918269838557213),(1426,517271070977869228142904889124248116109341),(1919,318525399468012491263599041527019395579920),(2345,39881403910936302687419879869500629050),(2283,21104009731682880654026608492685951023),(2279,141680261192381503430614105649980720474038334141326486146425169063387833305018513790908245606594817269772)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 385832689764213661 323910922485702974 330103947314004366 121819113377570678) (.w4 250165449232393119 137430979895042810 99014980052520334 125338147384265630)) (.seq (.w4 320814676038456790 58478215370581166 46232915743156358 392737257824784114) (.w4 299430781155213378 14013265068237634 283385006776454454 182862973527467890))) (.seq (.seq (.w4 137715345452370686 200763773295470982 28366448960147270 58478215376349910) (.w4 354448775339518086 283379101370879250 392728388935688658 385876700599361854)) (.seq (.w4 270438893140122285 56647751871696174 304068976612279610 116750355915285254) (.w4 299428917225532118 330103887200854482 69184460963777762 365004460663048162)))) (.seq (.seq (.seq (.w4 21330377533227406 117736600933041442 16262779083400182 2190564596581158) (.w4 382605704915914234 46232915743018906 119421124482803546 283380935319555326)) (.seq (.w4 249005804676645470 382603995621032398 2323579585367962 113510940479825754) (.w4 123078723972827654 355292654972119766 58478215370574654 58759698922808382))) (.seq (.seq (.w4 120833950648052634 113510940303657718 321377952439667206 196684503413621782) (.w4 58620606647176582 354448015374354046 196725516054892274 122232718458169545)) (.seq (.w4 328275399352066234 143485659784350214 270996160835685762 123078719633687674) (.seq (.w4 2323034233187030 112802864349914994 21330377456944770 151790009348588834) (.w4 317577829828594422 16262778901337558 331516287095480614 122375139514844182)))))) (.seq (.seq (.seq (.seq (.w4 365013518877658866 21326013846327194 120833044720190754 129378939826938966) (.w4 36805522826403930 317582790567464514 2184795374062982 123078577988243678)) (.seq (.w4 286476567251983750 69181368348379134 58478215361530686 58759698922808382) (.w4 145735080108566662 327288716702191674 57217625541615707 265364479255710974))) (.seq (.seq (.w4 58619231991174426 116742397618226814 298575077846457475 123075000447476026) (.w4 162907265638796610 98729545122127266 196684202923334786 146301066720120170)) (.seq (.w4 392738804202939478 140528493153158770 46232915743018898 185853738536216410) (.w4 58619026124645542 196716252037842558 28366650658859733 2182554482188614)))) (.seq (.seq (.seq (.w4 355297791684848694 283379221341350522 317584959391990366 127127139954926582) (.w4 249038608476083118 331516287346999758 324755441611375638 136595029020713278)) (.seq (.w4 323917403468666326 392739637455037250 58478215322339246 140249195683981446) (.w4 46232915876188054 15556785232521050 77547902275122 142223515168608842))) (.seq (.seq (.w4 56658635299692682 282675194641584774 58196732029767222 140387429247944482) (.w4 116041677678780278 366315314694130330 15587568051759873 95494846335625385)) (.seq (.w4 58478215359828582 175053068125143482 268352788866863609 255653446687726505) (.seq (.w4 129416725618690094 129269128996134346 355291860234474350 58759698922808382) (.w4 46232915743026074 146159423187649310 58620254283303578 117031825623713406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 383862391055650350 354458555123174906 97329935730681714 116047750797395594) (.w4 95500373908066362 58478215359828582 14015365500053638 49614768781437111)) (.seq (.w4 19492144285418722 103196359394001430 18369830771302494 122094433477132842) (.w4 265928455934649502 116743986587182350 95495443420883126 69174242959764090))) (.seq (.seq (.w4 67768246800942790 58478215368084354 58759698922808382 118572744855988358) (.w4 151655460873765662 324756214839185470 14015365502405994 48916424240441527)) (.seq (.w4 7952877125441962 56658635463663138 140249196001821506 116038916014804886) (.w4 325148930736980034 82543131844873486 201752397506219406 112803470055115814)))) (.seq (.seq (.seq (.w4 59183414590244482 151646054619481742 99012020773654746 255655929219159315) (.w4 125332525271942266 168394545967335426 332496519213943550 265642080152133950)) (.seq (.w4 58619330774109726 118572745176057470 120826675283690270 131661804065334358) (.w4 365286505860540274 368524701762000702 206254613870225222 19495713413473550))) (.seq (.seq (.w4 313212171901275978 382600675579994762 58619231999166382 57915248194422398) (.w4 65655840111659098 97329935428552314 392739100307949194 28080747479892574)) (.seq (.w4 120827598479632218 190526937867292318 56653352432509065 198232808161116994) (.seq (.w4 19494485209845006 288725476435626278 109429554336566670 151655460621063202) (.w4 131663118072090842 137714653974047130 114634100107093874 366131073556746630)))))) (.seq (.seq (.seq (.seq (.w4 57215370464137530 298724130361380678 99019614315546802 71715244470512026) (.w4 127159883581820154 366695543909190562 327289493924547946 355296417321657358)) (.seq (.w4 71005582673382710 74381547209297030 101967628271028482 59041182468869122) (.w4 57915248219067962 58901609150622330 392728388944725638 354457056042746462))) (.seq (.seq (.w4 381898228403768546 7952877174330574 365155209790164322 174307564884396554) (.w4 61434132367223138 265642080152129102 67777086080224794 58196731786364898)) (.seq (.w4 283379217163947930 116048876050252382 382606091563510398 365004460663048318) (.seq (.w4 145744794302254378 175151182553615466 111256701930376346 97321757811215166) (.w4 73405739229709962 37651837520876403 137016726023121770 128855485244969842))))) (.seq (.seq (.seq (.w4 58057059548866418 58901609150613102 283379221694056070 118582150857556574) (.w4 103664836384986782 287784118366701186 34551055580993769 56648258910099378)) (.seq (.w4 375287956767575346 21330510655325906 354448221379298594 73398163209129186) (.w4 136586160093857918 287783822223419574 310398559995104881 153477884155071782))) (.seq (.seq (.w4 283378753304464694 368523031223898379 367821890571278054 175148163004567818) (.w4 337990636762245890 101262733968088458 65657356242192262 57915248219067962)) (.seq (.w4 58759698922808382 354448775339518874 300556586654436650 203719290417646190) (.seq (.w4 58620327499737306 73398163192612478 136586160093857918 300590933663754422) (.w4 116893936899133241 116743986684174686 366703206200576126 341550962))))))))
def a18 : List (Nat × Nat) := [(2256,594271671494152184306019606586),(1906,2810068140690752038038064716929810188168699916),(138,11105516455254974636080),(2210,1416251145350761079807502740364200271707078672),(1244,23295503721383686470051212209308066342441097240714),(1090,7650122211643658007155885366873020308297367971660574622480202850688670230584286904344),(2605,12053261467572556463541137820227724086431153586168464748691472)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 21330377415534773 354457056042749226 157562671965375714 18788456861598946) (.w4 140535386799806390 29065884111671190 137017761164726655 195840800060149122)) (.seq (.w4 7672411768161026 27374826852516830 299559746389872206 270568394849194106) (.w4 355295665563182106 58619330774109274 58759698922800766 57915248219067962))) (.seq (.seq (.w4 283379221684627590 16118035182980394 120833121743078202 354448015153500542) (.w4 141659374334880666 313220422424665810 29062783145283482 46237073184198650)) (.seq (.w4 278740080340992606 137150411378204190 120824020927719282 21323140529325362) (.w4 321240134609512282 259177702611061474 321237498374981066 116751305160465918)))) (.seq (.seq (.seq (.w4 327294325816761514 257061830809421106 116049249795900218 103656250758997874) (.w4 97329935428814466 14014519143761546 283379217164217242 317574999362830942)) (.seq (.w4 55392001358276442 39618107741379054 12745888920837214 129409243985423126) (.w4 207810680681466786 112812773116284470 140256046198228610 120827941995089814))) (.seq (.seq (.w4 21323140748354646 387351095249010754 207799792773047086 392737949314519422) (.w4 207844902823724322 122375087984419629 354448015441336082 207846071339781482)) (.seq (.w4 206539318819753381 7952877378143702 56651931106741502 140249196001821506) (.seq (.w4 116883340944936854 19458687893307458 117589957837391450 124203606236666974) (.w4 122655918762690122 71004435955525490 120827942073993438 98738164976256290)))))) (.seq (.seq (.seq (.seq (.w4 325173969009935947 299701690501372398 21333405407193878 56685710994638114) (.w4 147845326483950705 16539427644840090 331515316684394030 122374443730142230)) (.seq (.w4 207801914528960002 77761094042066302 58620606390667142 140249196010866302) (.w4 157556475170197398 46244250335776106 387351095249011294 264774223116698430))) (.seq (.seq (.w4 231161902435729414 124482813314013338 36812970312147238 117025453163741246) (.w4 67767211950415222 283379217163947930 61021377243710238 146307758197507714)) (.seq (.w4 120827942271389754 21323140748354646 387421462698075994 54395041662835181) (.w4 48494194419238254 311107126580026222 116750394638142878 298549527994895610)))) (.seq (.seq (.seq (.w4 2191547882078678 122093415446160602 71995340815929878 355298131233016566) (.w4 101262390304778874 140537521174939266 366692382886530962 120827942271389742)) (.seq (.w4 317574570188809302 207844902823724322 299430858576040781 137714559653980866) (.w4 387098528327607502 157561959855623610 382605705043709290 94929808975932314))) (.seq (.seq (.w4 58478215355500766 140249195683981446 354448775339511702 125157154454446914) (.w4 117025431585489662 119979303938494458 243547978299412046 298584835795659458)) (.seq (.w4 267481301187366714 136589501284680726 317574999661287186 355302606248019234) (.seq (.w4 96619376095734394 97329935428814466 14014519143761546 283379217164217242) (.w4 149543079975756611 493708944802802 9359341510524930 258468737577189382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2323399076683250 140389924700229154 46373872407875374 296893980381191667) (.w4 77848447230246 115053813978959230 281971283915902806 269725636506096150)) (.seq (.w4 116048304945958482 101262390304771382 326442388853689550 365004469253245646) (.w4 145737859063287706 327288716702191674 46376719971192622 90145713588182515))) (.seq (.seq (.w4 72690424287062 40329994349907618 86346080619404666 58478215348029318) (.w4 327288716530493574 134768130470383406 394136751357365638 40367317550966618)) (.seq (.w4 283379212790865305 307727176335525443 131805689469798914 79871670777620338) (.w4 16262778918112306 116743466853798130 12040466498520186 140530013637779798)))) (.seq (.seq (.seq (.w4 134766133159202710 103656877564035882 145744808244086402 392736609299538958) (.w4 2193107305170214 354458207183110746 119419330286486651 16264291986905542)) (.seq (.w4 98732169460784038 123778687600231546 134757014874299890 119005222603140034) (.w4 57915248186689154 140389924700235910 120833044525813566 355301481074074710))) (.seq (.seq (.w4 40356902500900726 125476763234796049 9359478932315674 272260397107586066) (.w4 298583500060825398 11470331014094170 140538367347589186 283385775575732118)) (.seq (.w4 29213274808320798 373306190040439579 87753549997613194 244111413585452422) (.seq (.w4 146299709431154606 266074209794723898 118573118552868742 145738666506519358) (.w4 365004443482661902 138003945811018874 335740095712534002 382603510137946510)))))) (.seq (.seq (.seq (.seq (.w4 244154049849003838 127303773530822833 137855855457667110 70654389983102) (.w4 298574639543295546 140526740977164222 283379105492045718 353715853136429854)) (.seq (.w4 293374654019995694 138003945811024666 335734275917286994 57915248488556378) (.w4 326442388853689150 365004469253245646 145738133951680318 136736457996182542))) (.seq (.seq (.w4 392736609503093570 298549643929518478 300275184595311350 112069637162471322) (.w4 147989981035563810 388366995429203738 79870691541059746 280176348343504006)) (.seq (.w4 280141993086885337 236091352456831270 118997431449758438 365004460663048070) (.seq (.w4 21184610638172058 120826911402954322 392736609299539030 137969716197664602) (.w4 18370449194028206 293085821664962966 354448221599761218 39483992181149070))))) (.seq (.seq (.seq (.w4 18366815826149378 138137308840396070 331516265609502858 71995340786175298) (.w4 242846472586603238 335733055897403994 145737356458918686 137293592753808470)) (.seq (.w4 140249191639884610 382605705069006746 101262390304779162 14014519143499394) (.w4 380906835017114435 73680234943548898 281978396363788062 376265839180584714))) (.seq (.seq (.w4 97329935400763718 136023433237694090 95494025941952346 128714421159923770) (.w4 101272608280351334 14014519143499394 317585818673286934 353745590734989767)) (.seq (.w4 58619536985888438 57915248194422398 65655840111659098 97329935428552314) (.seq (.w4 151656628863829642 204608799896047254 303086116176855969 114215277302844658) (.w4 11760666407930294 61011812289292122 134345071687304834 10988154))))))))
def a19 : List (Nat × Nat) := [(1119,3488841878915948266199744426401837),(2282,43847892809343044443442832707086327623921829478445),(2358,3642921073752118774824518010147986171966940502726667589847727053523025162081482948624),(400,21104029924950525054190519249692491793),(1725,2921008686416058617145715136389137),(1990,50059274750306360483458584186005098012696844042366),(2256,8855337969870501945409),(2673,4868290872505302362948690256543773),(1453,2372478964047807369026041136310193868667516886402982068248),(83,58128413356142659626144006371257218841884608666591875346510376448519743725593)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 30051179978883405 161785446111936847 71861390742086 204563376343033262) (.w4 120123610310050126 162911741194734990 126877085825439138 165722079887698374)) (.seq (.w4 146301066720120134 119284932322986650 101262733902022258 326442388853688198) (.w4 365004469253245646 21325876642513294 317578242350190362 376300401021495930))) (.seq (.seq (.w4 371093298358593841 21322079862990977 366984324706412378 208363627533372014) (.w4 365013518990249754 194897913234391438 136307248998321221 136270648392615354)) (.seq (.w4 100703039591619850 44122708205440322 55239470622375938 51581966718666290) (.w4 136450846881416350 143767272122421014 208366002639406354 351211181851706931)))) (.seq (.seq (.seq (.w4 279298362570510110 28508552187546918 108722460989394722 57915248219067962) (.w4 58759698922808382 355295889229415006 59041182493779070 58338556155734322)) (.seq (.w4 382606847394252406 274232362748912835 142355976025089074 279434899673779526) (.w4 298574669608329186 143767895011557982 287210937790170386 29774742670876313))) (.seq (.seq (.w4 73396303440194174 101264018224778774 58057059548859146 58901609150613102) (.w4 354448015236990598 367964380408909546 371056172662328194 58196731786373310)) (.seq (.w4 365006827485861666 355295717466374542 261812860464736890 28369738925933390) (.seq (.w4 371058934601810526 58196731786373310 355301481073415970 382606847213250694) (.w4 142082107546705171 121813663080713538 2886550921613450 263777326809424166)))))) (.seq (.seq (.seq (.seq (.w4 136305127245946474 148830544749854802 136451353798447242 98026330064584787) (.w4 380913350312267138 191755744903364690 101264018373414694 58057059548859146)) (.seq (.w4 58901609150613102 203721614067172998 58478215362062554 58338556155734322) (.w4 365006827329488502 261845969363861902 382604554018557514 298583865315726667))) (.seq (.seq (.w4 212761339121566302 380910172000821081 191764932151154590 194859043532769318) (.w4 200202472687210058 135883812440181338 103664389555425002 366984324622255746)) (.seq (.w4 208363627533372014 355301481073420742 382606847213250694 61435562545026467) (.w4 217651563332571046 19355980955320338 250030982350045190 355300901127782878)))) (.seq (.seq (.seq (.w4 58478215331645318 21323522689534670 366984324706668682 365004452072852078) (.w4 46655871240579994 354448230215128866 382742216100453315 344462851913614586)) (.seq (.w4 50315346496783722 41306459391198578 344182072621991378 64250827637860406) (.w4 148830544677766786 93953472949981322 14014519143237242 45673461829938074))) (.seq (.seq (.w4 208372694281684270 354448230215131970 219651367405347 281971202518091122) (.w4 121960310223476126 101264494811088674 58478215370574574 58759698922808382)) (.seq (.w4 148974731300504158 58338556155734322 136034265284544118 72702897854818438) (.seq (.w4 355301481073284514 28505299677063802 45400001194561314 35120538179538242) (.w4 135883829620572638 366984324910482014 365004452072852078 354448758505537934))))))) (.seq (.seq (.seq (.seq (.seq (.w4 208372694281684270 325561509616624450 398504187781908210 67767211985275618) (.w4 97321757811214306 72702051787933322 372746826396380223 34975140693345546)) (.seq (.w4 195281711502655490 51580803008897998 58057059548859482 203722064932046446) (.w4 58478215362062554 58338556155734322 45681300417480310 67208509515433262))) (.seq (.seq (.w4 135894206333911850 382605705034662286 121674874134308698 98874852647051954) (.w4 306319307376232966 398502357980480954 143764768228312950 112804307470985050)) (.seq (.w4 134338079480546946 93953472949987546 376268033871251066 365013518990249754) (.w4 194862728862302606 180636572792163247 148971282334164442 382736095853716955)))) (.seq (.seq (.seq (.w4 119566432872629970 298583865119286746 58478215331645318 21323522689534670) (.w4 93953472949981326 14014519143237242 28362750762232730 136029141238228826)) (.seq (.w4 72737773307110210 237504985096330381 21325893500340242 148981474194165530) (.w4 382604554038089506 354448229956785570 273952472710678547 369510435395676746))) (.seq (.seq (.w4 58620606342694930 354448015236990590 149115915273965290 58338556155734322) (.w4 136034265284544118 14014519419937602 105207219284159386 380914372633200659)) (.seq (.w4 398502357980480798 194854263183707670 148834440297523506 392739444044671166) (.seq (.w4 365004452072852078 136023433309520270 382604553812780890 43699141882390386) (.w4 46663589474148018 371058938600554574 327296370225519362 2780216422501738)))))) (.seq (.seq (.seq (.seq (.w4 211884453020503841 284785952187687178 300274832403529730 12033706220003294) (.w4 2041559128149578 76072621001641494 138986853597784662 12037154927222750)) (.seq (.w4 119560956986199358 2748253155828750 136034265205378634 392728388900562802) (.w4 278985647282006650 347135936646940198 211463631904771734 195418166679115122))) (.seq (.seq (.w4 287037833654634074 58620606410591766 21325876616693374 12037155130773274) (.w4 355303272062979658 324755394721030978 287069719587791958 182044922694012701)) (.seq (.w4 136304259701080994 58055131170414858 116742113935558254 136307721557417371) (.seq (.w4 118858016690708747 28507173542101758 98589962912342282 111262148105932582) (.w4 200200861798960262 21323496918944346 266665996057251562 87472040707165033))))) (.seq (.seq (.seq (.w4 379924047489213614 380913363192581922 103093605640249146 135893184059213442) (.w4 2744748367741534 355295940789341618 119285838612603714 324755403090764886)) (.seq (.w4 136417948490738586 266636012932636938 116749844819676642 324756219134549982) (.w4 67768495879170970 57915248219067962 185847953046048538 58478215322347974))) (.seq (.seq (.w4 355295717113669766 382709176165542522 371058552217740482 243275978155959598) (.w4 12033139273570082 58338556179713610 135882472696252022 123367225545261662)) (.seq (.w4 382604554018564550 104780956386230351 328276576381471043 303644483446049286) (.seq (.w4 70864831586814 112806158813831482 136023433237431938 151790009129570026) (.w4 2041559139420918 236126008537448810 330391289186559321 142251316263456714))))))))
def a20 : List (Nat × Nat) := [(2636,7849901649006509202533051693391937),(2040,108567949374615221315356002908648723344109717778271296946924233597754810818564),(1511,174243349359091990715483916886020299415556),(2422,21923951961481493556062690602669595079219129450500),(2673,72542928649206091246739514),(19,72542928649213238072320058),(592,91056986071466001154498310885489238160),(1677,10684712239916500056946370117919550663645711774609028800156041340805849092),(1010,6985302046663836705359316665621819463756113521533815561094536887296827397)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 299993623840493345 236091378351021214 126875711200111026 354451515528646422) (.w4 324756214812315058 327287574060797290 134345415232793498 14014519143499394)) (.seq (.w4 382605705034665270 67204347756194227 365004443482655990 16996806956194359) (.w4 122098612520423206 324761742546250162 58620606410599322 135882472696252030))) (.seq (.seq (.w4 355303465517387498 261396162444470726 149120480943734830 116893945393392554) (.w4 134345415345111118 135886196106012506 376308535689552706 224134657548951169)) (.seq (.w4 118993896724440570 246185402646331998 250171204210593778 279297134324558230) (.w4 136173439353949034 87753309627027130 108160077758663538 93244695681369746)))) (.seq (.seq (.seq (.w4 151645534934729310 116048047207944410 329822468178644186 58901609150619470) (.w4 110130175114675846 146298730178615490 58478215328636298 152352993467764010)) (.seq (.w4 11473977282335254 376265602976648518 58057128411991834 317578289604658798) (.w4 324756202174883698 379749900466203546 290413389916741662 136449966512088010))) (.seq (.seq (.w4 116040973352640334 326442388853689150 365004469253245646 11473977350098710) (.w4 14015365500046662 136034265210359102 382604554018563930 261283508933796811)) (.seq (.w4 642013874290734 33291359088738306 217237476881269666 21331567223308630) (.seq (.w4 29213845735018266 317585818673286730 324755403065731526 377362229362109338) (.w4 281971717722801438 101263537075327510 97329935428814466 135893184059475594)))))) (.seq (.seq (.seq (.seq (.w4 126879306103063134 392737872003924294 376265602976645518 317584985448845082) (.w4 328941610167773818 307870769949641882 125049418192191490 218218399905422278)) (.seq (.w4 204843781723195422 139545516908023218 11473977514200950 59183225660837174) (.w4 58759698922800782 57915248219067962 28081280032640790 58619232174548826))) (.seq (.seq (.w4 29206647683614334 317585818673286730 119560956792482246 392737949314524174) (.w4 25411029351891342 87750569282834106 4437102796277790 133639434388971430)) (.seq (.w4 312229762300579250 109429966518294282 136167091340912494 265929447936560930) (.w4 122098612391708258 324761742462100426 101263408268782490 365004460663049350)))) (.seq (.seq (.seq (.w4 136023433309520270 128705324417099610 376271367068002162 21332168743619107) (.w4 371058316146845530 58196731786373310 317578293644695330 392728388944734066)) (.seq (.w4 87760305102105210 279297705440512738 373869140201252114 136446264167045694) (.w4 29203885790134878 212690799652446502 355302606584618978 382601221158806590))) (.seq (.seq (.w4 277465648647413731 287180190202797674 298575086212023454 110130174970636146) (.w4 200202395102152322 326442371673295450 21323522689534670 29213845735017770)) (.seq (.w4 367968194339999878 371056189842721618 58196731786373310 382606847540139810) (.seq (.w4 279297592642471974 98034142588902490 245523401183140806 382605704868600598) (.w4 28080747456703386 123325475253987162 139268856569080182 328703728053718550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 367969362571105950 128705324391667490 110130247985080154 101967628230133378) (.w4 58338555868939922 58057059548857974 58901609150613102 392728388944725638)) (.seq (.w4 355301481073282842 131346047718075002 375851039864332058 354451236583309674) (.w4 118575485088369974 123366396600986054 91280246607123046 365004460663049022))) (.seq (.seq (.w4 317584985245286798 354876634604874362 77311584306218 117594695234821210) (.w4 102812783552958738 29347135805656238 103094374478062750 108160077758663738)) (.seq (.w4 93244695681369746 136023433236907634 354458847044111658 120826782469132502) (.w4 69177885152846934 145741784589472930 165721955462352114 71990298484347110)))) (.seq (.seq (.seq (.w4 101270533644812650 97329935428814466 14014519143761546 317578289356680090) (.w4 152245563670996850 494151186717621 46100390331488902 113508256966577950)) (.seq (.w4 28081280154537354 119560136672750022 145741784837459306 12738939665714498) (.w4 58620254431416378 58901609150613118 392728388944725638 355301481073281782))) (.seq (.seq (.w4 231130786417420922 306324006070453474 342488726105689890 125056470476721878) (.w4 152211890992522178 116743943560301890 69174242959753578 58759698922808382)) (.seq (.w4 376262532090626654 98730988174911322 327288716511088698 165722157134058658) (.seq (.w4 101263408523715598 14014519143499394 382604554018557718 16123507134988651) (.w4 131382072604033746 280144127604493794 136167091316533434 265929447936560930)))))) (.seq (.seq (.seq (.seq (.w4 122098612391708258 98731795674235242 392731601542784086 58620606410591542) (.w4 135882472696252030 355301481073410654 376262532074383994 382703429288535898)) (.seq (.w4 247209562269751454 303228030549567886 149114936213710682 100531005994899234) (.w4 164173297486728530 245661449902427938 374158058347110162 392731833415967146))) (.seq (.seq (.w4 58619330774108990 355295936483886718 354448221379297886 382601220931791066) (.w4 308147662232920491 374294891515422994 96619376315010854 97329935428814466)) (.seq (.w4 392739100307949194 303221115731381498 14007531527670518 382605705034665750) (.w4 55380812975540770 29063732514723762 21325271035882110 116893300980387114)))) (.seq (.seq (.seq (.w4 58338556155734322 382606847540135542 207666614543354479 123357518794001066) (.w4 101269734660180590 326442388853689018 365004469253245646 148840710830762906)) (.seq (.w4 116748105428701322 376264688319924222 374294367508565786 382605705034665750) (.w4 113507852177869346 149118861609863906 303221115885914874 91271274312050906))) (.seq (.seq (.w4 136026929306216902 58478215359832898 355302606241212550 154002425421572730) (.w4 45107861853378506 236931568124495050 261146843058344086 2323034031063410)) (.seq (.w4 283379217145335094 36522789178770014 247636349123206831 70375194690642) (.seq (.w4 26107274540155326 116464173711163794 68618495765841714 330948741675814102) (.w4 397522882134869686 151648485670717134 140249195800105110 8355))))))))
def a21 : List (Nat × Nat) := [(1677,68009936508558843376173194),(120,10344662800240268739985266577760382),(81,174243348912876503555068596805228042641437),(99,1080973873275207745),(1963,505113691761854432490769719325),(2088,407436291985220549737083698821548868673780873602881751788563930459463046536669065020371599376)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 245236385623246049 293933815915680050 60171321549328606 146438548524959362) (.w4 322791336185498314 151648923749788706 36522789178770014 61295464832766102)) (.seq (.w4 128012099459548958 190067822831934178 316597413340851150 212603266174267) (.w4 129273909470102826 57776374770239926 276341900353537314 119173756918899494))) (.seq (.seq (.w4 81706205911520037 85924151578134818 160373995108242466 151929664230853902) (.w4 119003186522427618 67344733174697174 324615503121550378 75648390813386414)) (.seq (.w4 378517381294655090 322784395272456598 190067848563600418 75685503637983446) (.w4 117025444482059729 44261950844110950 158688396629839218 128004686586126946)))) (.seq (.seq (.seq (.w4 86349284898966678 96898952640661106 397522886667602634 140248624521743402) (.w4 46234028028661974 276341900353537038 149538140623672550 190067848613007206)) (.seq (.w4 316592615865658318 30754751466608903 118328670544267374 152073730376407373) (.w4 118293765529607306 87190784893455666 115337814193407890 58618961653860514))) (.seq (.seq (.w4 322643657820147778 118999840979624970 151653291750133082 330948767409443034) (.w4 394563349014578870 128431391409768314 32863163567115870 121105723417232642)) (.seq (.w4 228628056321364382 225395032555062890 355301451238288282 21322156965957478) (.seq (.w4 31983555557786914 31458399952115658 43137416763609370 228628056306287686) (.w4 225395032555062382 382605704868073626 140530052283181978 46234028028666662)))))) (.seq (.seq (.seq (.seq (.w4 225426699356415834 124483083704412841 230609170181197374 265362456637802638) (.w4 146306607209058518 69182386299801654 58478215328630946 365004477843441754)) (.seq (.w4 384256626935924442 230602001889559250 72833576632649870 61721109094665470) (.w4 350652685774164054 87478431747871810 151653291731520902 146159723539268190))) (.seq (.seq (.w4 58345676982264846 58620559144060534 58234085369382526 39899135950922021) (.w4 58198896575972138 140530331591185690 311812553498627986 120831566964396246)) (.seq (.w4 28221775963464790 90153710819808314 119004363389208282 77768305080864986) (.w4 58620606390667670 59182409614165630 158657684386940558 26389771597972018)))) (.seq (.seq (.seq (.w4 182191849243213826 213573053719972346 140530013724027458 57773389921324950) (.w4 316592899543074082 24248796199846286 174873508457681026 128283120455324518)) (.seq (.w4 228350485501647234 371902719458083618 19496606886465426 22310085292917342) (.w4 51441078885614274 46235986743984142 36530026198666602 111257612662548206))) (.seq (.seq (.w4 129131105944012418 125892352819268758 145743657240698542 365004443482661902) (.w4 128429836568563078 316599797286775706 124448695293378958 148552943928156178)) (.seq (.w4 333768065516767254 113367987550617654 140530099498455926 276341900267950294) (.seq (.w4 58057901478449198 58198303996839534 316592899543083642 225401075878396302) (.w4 143067243062471578 333767129341562110 129274381730120814 54404701035630074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120824544879902734 333795252814677610 115901228077490729 190066392700627610) (.w4 121810965656970990 58198673121551630 237778359649372382 58480886847702658)) (.seq (.w4 225402226901197910 140389276148895226 316600965302788766 276339172983505502) (.w4 354458207424151950 76774806352203331 159950301006991606 70863612529281430))) (.seq (.seq (.w4 323495010496218754 159986086660870358 310258183336435913 261007123435032062) (.w4 633320890892782 44263299485859850 240035132967945346 140248594463394722)) (.seq (.w4 115616961270976406 260971940049653262 634510588846098 245236492987341478) (.w4 72135180590453150 21326009532747006 188237505262323306 122375534778978430)))) (.seq (.seq (.seq (.w4 28501786506669006 219625731927647302 58619859072388154 309702870028977778) (.w4 242142699237345390 151648275463474734 57773389952258266 67495666721162974)) (.seq (.w4 382595289700568590 309731946986547034 146439686750936801 86211064210199770) (.w4 151790009084479098 31985226072001930 127438601047579762 118714736560508422))) (.seq (.seq (.w4 207382906319866954 58057209782537294 120263815525377146 382606847341437598) (.w4 14005143505535582 31983400710901126 496435973260010 397802050761984434)) (.seq (.w4 117027016195640682 86207791209318214 283379212849195930 46234028028666662) (.seq (.w4 394561283135833102 126596126110713726 354459040304537262 128432409291990898) (.w4 306460964288758511 60064355419096746 117024198872073393 60026319113488334)))))) (.seq (.seq (.seq (.seq (.w4 43137416763609370 115756590645314630 229332607043049826 90286120314015274) (.w4 392731824641483362 21331391126768950 276339172972758634 354458207424151950)) (.seq (.w4 138701358296532702 65937460276858778 293658409581356406 331797474346735102) (.w4 64116081453631158 75789424615425866 311664948311689434 183601960038502474))) (.seq (.seq (.w4 392739637186594726 152780178354835670 242142591863162830 328553438299229642) (.w4 382603295282105654 354447792139609970 58337851501774558 311702980527989402)) (.seq (.w4 59183856998094285 183595843932855010 311667637178674210 151656629165434738) (.seq (.w4 61864943020354510 260968091722909554 634510588846098 245236492987341478) (.w4 124204563872944542 120263755131717618 46234028028661650 148560460075172878))))) (.seq (.seq (.seq (.w4 181453292047241062 63791911306987630 315887713141851986 293654887937411486) (.w4 80433564177867846 311665008458932270 58618935629128950 74945025463355934)) (.seq (.w4 147002104092100574 96900735133880394 326310550537308874 60034101828854794) (.w4 392729806252217290 21326357425098038 61866167429308078 355299273504524146))) (.seq (.seq (.w4 316592899501401946 49054798538178958 228635800101913898 124204619513791598) (.w4 355299273504531146 57782400629542802 14015421151773986 309697131779925850)) (.seq (.w4 26960117708919907 71568743276807226 304068993736576254 121817627068271766) (.seq (.w4 61859870684939882 67065701855334526 227898510001768966 115197085327362974) (.w4 123956314598089706 0 0 0))))))))
def a22 : List (Nat × Nat) := [(912,4868290872505302421504832066560058),(1136,1551060606859713055797362286244492958021609031477980676126),(612,564911103363122834538060960118041102868538),(426,163817492270546328411537547),(2200,39881038827563437363297721376748085306),(455,1819900901625362470649272160313391979183470615001329640761321920364560),(1742,23204014854304554976718305375498425277374702034989),(615,8965444071357530913613645649895482),(1304,345766765830501046850214018237271361724474),(2172,104913621719630333890207456975682491389676135761710457914831355920),(880,228340978145693197778747457850913365500883844151461166867199033470)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70722763353820609 121953665923352542 42298154481913283 43137416763605902) (.w4 228628056306287686 124063667277071470 305755975453840526 355297392221948670)) (.seq (.w4 120263815560243834 36522789178770014 61864943020354510 140530614952332866) (.w4 43001548819767906 121535039614813250 40606834978915146 322646338051310678))) (.seq (.seq (.w4 206257006419846218 115195637887077434 68893996385897550 324190576154838658) (.w4 119005531816666090 151790009149099354 276339172983513894 138701353939577466)) (.seq (.w4 71707595067953050 128423385840946602 135185747178627682 121819138987468634) (.w4 146301079660825803 146440236480275466 210341020829454550 332916532372767530)))) (.seq (.seq (.seq (.w4 115195405947178750 131099296433775594 119005531636570850 276342690649148762) (.w4 60448797858146938 355297392252487670 128433775012424654 118854953285821026)) (.seq (.w4 58054834718705626 206112154083200270 146301079634904298 76219256510680718) (.w4 99013292083972730 60448939641743018 309694889848802730 392740002325530334))) (.seq (.seq (.w4 316593608013450550 382595289700565598 309731946985760626 17386261690253761) (.w4 198228810534428966 28218663271989650 182188258648591878 397242734311835826)) (.seq (.w4 126173905039722610 140530099724690350 21326361871978390 327288716729845026) (.seq (.w4 58619798934858650 59041182468867710 61583493918304390 261139069133557255) (.w4 126315789213303918 140389924815310230 276339172972765046 120823728936921722)))))) (.seq (.seq (.seq (.seq (.w4 21323492935672918 158547838454966106 140245317568365626 291792285979838058) (.w4 291857388043700226 83390533473209857 65381469297905046 43421404503412174)) (.seq (.w4 497802047718450 90286120386890802 126597225627720558 151790009282399542) (.w4 382603295305311014 58064124703221618 327288716621186670 21322844160600986))) (.seq (.seq (.w4 71002490278324058 365004460663049350 78324394896106082 133212063720746010) (.w4 115763582950515630 46240913032156902 58065056848872462 327288716417893998)) (.seq (.w4 77768279211312746 223001211112721710 146308295150077814 61011812544226318) (.w4 204889737725412994 264101114915523997 36523141576199514 132234580653808195)))) (.seq (.seq (.seq (.w4 117025409930959426 58620795625739966 120830390440232574 36525662823851094) (.w4 14005143505535582 133349532603553471 78322763979099442 267054810954927718)) (.seq (.w4 87753356723421706 382601667661729070 146307436040359222 61012074235891770) (.w4 131108109455132290 641282889459570 44544606955708434 231165858099698266))) (.seq (.seq (.w4 120260594296888734 57781387017260946 62704127331501070 350377150689773506) (.w4 286200383651515582 146160337826940810 94930955724982434 66781722838108130)) (.seq (.w4 59182409567372914 71707629705168526 160205148202798470 29626003906299430) (.seq (.w4 283382992363392310 235805663907186215 134897314594099722 118433154182221414) (.w4 133356597855458922 376828247999579686 57782400629540750 124771843047753718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 21322844143297454 70027592055103350 67916539309003842 131100168254859734) (.w4 120263815307928494 36526006345863062 146019609143484078 57773334125285434)) (.seq (.w4 115337766951258030 58478215331646090 75225954959034218 61583790208124562) (.w4 283382992424208374 120827259397017050 21323140748354646 126599622113568602))) (.seq (.seq (.w4 131142997539627618 39907047280679261 135182358453093162 140256583345575614) (.w4 57773389921324950 14004494965474594 309702831184875074 227895430535916442)) (.seq (.w4 90286451209603510 115336233639937910 365004460663049350 291822988645469578) (.w4 186833132818865702 316593612318774014 25409697771129598 132332541336813950)))) (.seq (.seq (.seq (.w4 118714749370041030 62841321267236150 177264435073586750 134900690200369346) (.w4 171070044280262350 382605704852349994 146297269974274262 69182386299801654)) (.seq (.w4 71004959887527002 66781722838109318 108159871558813298 58901608901576338) (.w4 33146872155801222 247064675880600626 120833950671244682 283376696253293654))) (.seq (.seq (.w4 50883063048406030 204703984741060910 254105248358013262 28500559064925670) (.w4 140248577306463998 43418694157017894 121956573475440138 36530026198664482)) (.seq (.w4 264239356732277835 13592877965186866 325742588417345422 355303465478988582) (.seq (.w4 237785897349484606 61011812198322070 31747442676270722 121956573475439534) (.w4 327288716729845026 36530026198674330 41729857440744367 71713539481472426)))))) (.seq (.seq (.seq (.seq (.w4 135179536564686078 493734447088850 121952055266843502 115337814241384126) (.w4 146301079581427330 365012586991388286 46233379588350562 355302606523008618)) (.seq (.w4 120263815560243834 80124478112858510 131808760384522354 397656408373529046) (.w4 58480873962800770 365012586991389746 73541516105289558 140530013883403810))) (.seq (.seq (.w4 397936118169014006 316592916722942350 87198231123044210 390761615875837638) (.w4 32864490673350822 75939228713944698 228631642671090178 138698665288739622)) (.seq (.w4 134760777353334070 57362443006837086 128426521157898070 397936118098759250) (.seq (.w4 316599823030354318 166004516987513691 103657182506715650 109847398885559154) (.w4 58480873962802078 390487300741997654 128426521157898070 119005531866992210))))) (.seq (.seq (.seq (.w4 121819138941979994 57361343423120170 128458570140429358 86345810222188773) (.w4 75929646696303054 327295056073395442 131804345281612286 138145877408029642)) (.seq (.w4 151790009129315226 46373872257404662 128435102181426782 127297455831973954) (.w4 394311685643642738 16399514793354621 120831923433442574 255658647707254798))) (.seq (.seq (.w4 125471841037649418 344737480641418006 218635694869514054 228635413620000718) (.w4 67487403229387218 119005587474417374 140389924700228954 46373872257408886)) (.seq (.w4 2325735565362782 182860280371413362 58479619822126722 123926456270267478) (.seq (.w4 394279795308825094 120263815560243034 57354244129885942 128423385768340526) (.w4 286337539218254791 33883583561669082 0 0))))))))
def a23 : List (Nat × Nat) := [(880,4627751758584913859295361607597527055308644480),(541,21468236361311975630383859583155071298535964106780),(1929,871611946353286175621332344857),(2073,1025091429187071592895368798238),(1680,345760119021063937929880213429810723561504),(2501,326692176030713722765559606071727910944793),(393,14616432624452884176225903257879821451671535583256),(960,12806758914022271833407507608892595659507066004633228558811264),(958,792320314347832162433014013977),(2249,594273788147619899758673928250),(912,594273788147619924497685553210),(2801,594273788147619923398173925434),(240,7983810903643000637938411714101259837736467949169385390485037124010377241824296255495)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 37507728246113217 499468222136566 54405138896846850 186971597968705018) (.w4 123783180329228758 115627887753893822 151648928063360922 39900828191097642)) (.seq (.w4 134758196055837946 133071893123865047 87190471144180998 223010672915710006) (.w4 77759324331778342 76070401330055086 146301079581430350 365012586991388286))) (.seq (.seq (.w4 131802554156653014 119005531866999486 28503625752448922 397936466278024486) (.w4 128434990537703822 232755464307412726 123925442568195517 232713652598147590)) (.seq (.w4 121810046490323910 354457026322435830 119005531866998642 154011659248536922) (.w4 48907585258854346 32722636461245694 71560850375810 282675194834922158)))) (.seq (.seq (.seq (.w4 57776357743725914 21333577187132706 107738487158047518 13450126295633470) (.w4 59463535793112078 83256103920175282 64812291622766842 127827365421190714)) (.seq (.w4 83248447213995798 59182568696253906 324620863194861650 392737476886209494) (.w4 354455797708424482 148560095004665714 206224421366337686 128286659758591230))) (.seq (.seq (.w4 127862398644193422 282533185904777366 138707611675463738 128004587563716506) (.w4 221452977589692274 354452392024411698 63976864503113586 129130105472452927)) (.seq (.w4 83248447123693102 59183779749628142 147001498609452682 322649507565603538) (.seq (.w4 121113231177229322 16688050600218166 118580849570024794 148554163741066858) (.w4 61295464832766102 125901724451669686 14004031140470446 355302606523007774)))))) (.seq (.seq (.seq (.seq (.w4 112662728206124966 151790009319753338 328553438335800990 49161191385017242) (.w4 226377601024327690 283379217372093114 255935062471705182 64812291374909790)) (.seq (.w4 221451208993086554 72833598110638378 90568488915242450 311812553631010098) (.w4 61295464832763170 125901724451669686 128001254969122478 28077779976005318))) (.seq (.seq (.w4 121960134271634802 354457026282725218 74381714671470186 77626751483185410) (.w4 151656629110376058 120127672316694746 210335803555517518 13447330118835170)) (.seq (.w4 231311719363185918 38915257720963618 497282092958762 54402274121940994) (.w4 39906729645901306 323348324733889414 58056002903017538 119005531816666110)))) (.seq (.seq (.seq (.w4 151648928063360346 36522789235396826 140530614952333462 125901724451669686) (.w4 21333577509445294 144470727631635230 363737802007187462 14013041883549066)) (.seq (.w4 363739726213883762 14013041883549066 261107631164041074 43987592824554582) (.w4 226384034693316610 144336282367365502 382605705002159498 316597628102716314))) (.seq (.seq (.w4 36532195146400350 309416209914364302 32722636461245806 387521913535266818) (.w4 283378603211031362 138698205724738142 87760382453845914 205408342150940570)) (.seq (.w4 289850805157173398 98166401796086030 58055994270091174 16686994075493354) (.seq (.w4 67068897238125930 387524571984898146 138698682550521986 140530052538117070) (.w4 316589837042651350 276339172983505502 354458207424151950 309416209789591394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 32722636461245806 271413485644349442 120271915530135274 46234028028665718) (.w4 231162516720229923 48906279391926766 157563901269056594 355296327290785130)) (.seq (.w4 283379217399097978 354448775339516710 76741654245475342 163471031914400042) (.w4 61857147783025330 145454334334962198 151790009358952614 256072836151477982))) (.seq (.seq (.w4 212165610173959718 117025422795810466 283378564367192614 181379288640719614) (.w4 90851583103276109 120263815552110082 388236037754129706 349248703887770398)) (.seq (.w4 57781545913090654 77619011964045130 110136956674706562 363739726185694850) (.w4 14013041758768522 392732593707886450 60457378429112534 388340543777212406)))) (.seq (.seq (.seq (.w4 348257842069706110 96477917030328994 121106380458100950 349248884490183658) (.w4 355303830632598890 120263815560243834 316592598706622678 36523141642388062)) (.seq (.w4 148692178070471054 39062621519978338 71711138978218 157562526906254702) (.w4 121957660406517098 21323140416606338 14015365553923930 36566224393146262))) (.seq (.seq (.w4 18226335839098985 44550761621554458 633763244737306 118571405056878298) (.w4 149399967119770398 140530614952333202 87760382343483286 323768569869174682)) (.seq (.w4 59186872059367110 185002402844839546 289858708077610774 98166401796086030) (.seq (.w4 58337641050081538 328561538670593650 120263871044594382 392732589373198554) (.w4 140530614923504250 128988096425952974 127298903169770070 29355511025442270)))))) (.seq (.seq (.seq (.seq (.w4 354447792066986782 54932244425933838 44268852837942830 240035133206365314) (.w4 149397407509324374 140249196001038182 316589875819909014 36532221001795150)) (.seq (.w4 237362885098701198 40051577450332386 141235035979485082 39056257399853362) (.w4 384574101173903294 29352414369481054 56798273167492294 133912491238130887))) (.seq (.seq (.w4 201892726732555930 32440401345580526 29344623278887026 148165847030892110) (.w4 286055999705260325 286088413815047398 237360897352336921 156152527690731674)) (.seq (.w4 176558793418510679 134900711728547482 74663583875043038 156155577163516426) (.seq (.w4 140389667082277454 71707629395713910 9370804862127698 120824867098787842) (.w4 28078024785989054 24560386101940054 293376023997907114 128988096501452054))))) (.seq (.seq (.seq (.w4 32733227929109702 77759500278366474 120824922661005034 58478193926934582) (.w4 309281769960973398 29345499699809726 14015365528489814 36532195398189854)) (.seq (.w4 6404842092924759 72835711232312042 116606277071866302 322642536749400994) (.w4 74580250270554 270720505593531938 128986283914500362 148554163608423734))) (.seq (.seq (.w4 140530614952202362 137995798449262715 54542487989194014 246642467683631654) (.w4 127303386853867890 110133301741430442 88315769778932814 324190576155101094)) (.seq (.w4 120823642749478010 151789665533103414 382606847341437598 138143506375839018) (.seq (.w4 354447792139603390 138701354212852750 29210589092745114 247807821275660638) (.w4 348256961553959029 127298903136603730 131800668591172298 9683049140782314))))))))
def a24 : List (Nat × Nat) := [(2249,72543187029738754878742586),(453,8113397171557437578627252007043088),(2584,326694170136391104387233531096381589512237),(2753,39879659442953309481209010632643797037),(1928,345766764207692852507729590100643899990061),(1161,321802752197057574191031318393925432005656687518531614),(439,21595817132031830767883009697562733937897957051561491678216222),(2474,2843671722769239506038325832427015589671870603),(259,72543187029738757294760001),(1911,3488918637545982436563034522886173),(2738,703181982427330947024880508957),(305,42207410745935298841430729231790727199),(2032,156563936992526048791470139),(1109,519993662240523042537764582922406213410823),(981,76775644915039418750443585),(326,594273788147619914054338453569),(1760,42014083378243489661149215),(68,472486007649100556246935526436363268233194562222931370483542122779467866165321735)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123780491509563665 355302606595624806 14007011851971194 36531039867572122) (.w4 119425174554382166 120263815394303218 214600302247084382 88175728089047033)) (.seq (.w4 214558027148364874 258608847900839762 496358634226442 272120200822980610) (.w4 9359341491268290 245946996790853842 127297129121652202 151654159333657910))) (.seq (.seq (.w4 354448221379308154 327288716702191674 58619867685530522 12315932877850238) (.w4 36525314592932238 237319813025965938 18929751893844642 32870387591352246)) (.seq (.w4 378267560162830846 118994321890809773 125469693843768019 293373417077277394) (.w4 151653291971775766 138137038264930366 365004460663048354 298575086206256242)))) (.seq (.seq (.seq (.w4 310541879033532314 316589871272501922 128998043630503642 327288716702191662) (.w4 36521805943211290 90571356857018226 24136490013329935 291679108212130578)) (.seq (.w4 87753884965474014 57354733553781798 293371070908434022 150945566990215874) (.w4 298584058406568166 131801879970652834 266064597572594726 14015056290844242))) (.seq (.seq (.w4 316589837011718042 145738133844469594 104642010124062778 69176691402810454) (.w4 58620606379394758 129022495096505982 165014741711917593 62138373525668826)) (.seq (.w4 199499953269186854 233554865015816418 211147037934818 385409897485238274) (.seq (.w4 127305164970328434 140389933271289142 327288716510175094 58619425266403206) (.w4 99012390368249470 118994317647841339 13441244205056719 25266466092944878)))))) (.seq (.seq (.seq (.seq (.w4 130398451967530250 221897447639218 90846214095963042 231165346860565734) (.w4 149397407566734478 140249195809280118 28081761190350742 58619330808450410)) (.seq (.w4 99012390368249470 365288885292336854 365322107909383250 211211462318605) (.w4 32018777211338754 291823011080635126 117870036768336014 168395177327142722))) (.seq (.seq (.w4 283379212849188114 77760655765868758 58478215370573794 59182409614166866) (.w4 99012390368249486 140535493953260770 374581503545479859 120965286433197906)) (.seq (.w4 337700490366097890 1900460908285602 140528570546987302 28088804936721054) (.w4 247356046557646894 140389366528413034 58478215369138038 97321774991608658)))) (.seq (.seq (.seq (.w4 116752885643150986 138135247247706170 392728388899636238 388332177448576882) (.w4 299283734456242286 8515676902984926 95921710102686406 36662762121797258)) (.seq (.w4 355294050768584766 14007050251741818 354457025977978778 327288222591026190) (.w4 79871421669518234 365004460663048890 138137781250491674 131810963765496507))) (.seq (.seq (.w4 109433436987002222 57354733553784718 99011771666728550 101967611086442066) (.w4 59181911400844422 146159568983885442 58478228205146158 45961929248154710)) (.seq (.w4 311813567014178646 355302606369394906 316624592142412410 242148025227094653) (.seq (.w4 128849274796320602 300729476490797826 382740914661558221 269309398310128946) (.w4 48906296530895926 120272169143443122 57773389978341266 128847359000381302))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58619330803606274 264097666012621026 14011813377937210 283385775575738202) (.w4 99118657539220262 90008201611119958 140246344169096914 368241427228198882)) (.seq (.w4 264097665799364962 67205821104983866 127019687375605326 382595289570549422) (.w4 316597628302862170 213711068215418195 120833426998633238 46234028028668826))) (.seq (.seq (.w4 134486346249473562 394561317731634766 316069862721529690 58901583166512141) (.w4 118995704691754610 382595289764138330 123507963034272350 70765434063497074)) (.seq (.w4 58901591756446733 117729067542448050 353344959748386 61160083263653098) (.w4 394567837313337014 344600024579902774 128847221479244382 276341934718919426)))) (.seq (.seq (.seq (.w4 354459040304533294 121958695452747634 115763581878508882 367823058858348342) (.w4 127019515345835610 119987007961014134 264520290792578906 71709519152881106)) (.seq (.w4 203723624172817662 111255151452424794 57915265366165422 140396783975082202) (.w4 134484293117746514 46232915743157146 14007552909446682 283385775778507386))) (.seq (.seq (.w4 46520295220552486 52566691030958554 137160414132772386 283379105407239786) (.w4 221455323576045371 130120924114134002 367540978158474378 96759477893794482)) (.seq (.w4 58900444970420294 154461508806058654 120272169218020590 71709291628013122) (.seq (.w4 60448797931409254 61162114816347674 349251757601915354 388228293784316002) (.w4 283375789776765534 14013041745530682 186794341777090418 225682516470080590)))))) (.seq (.seq (.seq (.seq (.w4 69034699520674958 70863500842174098 121116288977928666 120831940908755266) (.w4 127017346690525282 128848789455576750 28081301507484442 134478855682727798)) (.seq (.w4 354458207080882982 34552481716807779 16126298820642266 46234028028665718) (.w4 71716851009487307 128848789356613146 137149539268111130 344599844094290558))) (.seq (.seq (.w4 283385775575739002 344640586469147022 298582881606511301 123497212616449374) (.w4 57774149991867970 283384594459722334 382605705069006746 168114744976048526)) (.seq (.w4 215972260952606514 132654933372634738 60447612499862786 126882909754296758) (.seq (.w4 119005248099918722 392732589373194846 134337572969582002 136445912213294882) (.w4 355293552448579418 379087984072960634 377672694448040463 74378141697754))))) (.seq (.seq (.seq (.w4 120968361871877018 223004118883831026 378798822171937206 61012735684841874) (.w4 120824922671352922 330383038609297466 383450426324231254 30048710319083298)) (.seq (.w4 21325399901146918 375421014867904106 134344749636980030 382605704858763614) (.w4 173706163064868762 10070356302171522 227220677226335574 136313605806432526))) (.seq (.seq (.w4 121530109302606998 366140501054139178 58337477846960286 328561538849769074) (.w4 120827521196164370 21325399646219162 12319162494551658 123358279115279946)) (.seq (.w4 136023209955764654 104923390639145766 134336249798003202 143809371728318362) (.seq (.w4 10773098681008617 40743732825893486 378939920219309150 117729226277987914) (.w4 134338083774857822 382605704858763614 133926810 0))))))))
def a25 : List (Nat × Nat) := [(2216,32040113234947581831012359),(2687,234135538057122615484251671247184615170060),(180,174237533296973838631415529641578395328537),(643,1262775918427266851116041035951),(179,792320313167218022068198441001),(2595,25613652692138218850654782144381413640746796993950631836508302),(1430,20792286691085602701648486773052922603062360784428105055059996),(998,1080973873275052097),(2691,128717373619258425667049429289830857463425759025815581),(213,628946083144002918409069666362),(1021,179608231602967065236886897764414316024110267769266186)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 28362132353122701 348688823803946842 375419013405806230 12325347232910654) (.w4 140538058322284106 334614658356576654 32023351642492602 332915398716498190)) (.seq (.w4 302808257652526882 58056002856487318 21325361186677758 330948831985215322) (.seq (.w4 390761603186624378 90145563259512998 60458105048991902 117728779608854038) (.w4 382598961710960050 87472507961452402 120833040448302114 57773390023168066)))) (.seq (.seq (.w4 123358279126814934 136023209955764654 140537224885905242 40754980458441338) (.seq (.w4 16407473327771494 21325399669409074 12315438893960406 252424162725693034) (.w4 178808272953643162 125047481204018498 149262214644311870 149537814198823434))) (.seq (.w4 113367721341554682 87472010681065522 297734316393570138 103375067511461534) (.seq (.w4 58058223358118102 60458324343990606 61295563606001530 21325399646211286) (.w4 151654159344273002 119286478321298330 12318630107483930 140538058322284106))))) (.seq (.seq (.seq (.w4 80116686806253966 265502137580325390 119005531840777750 112803800661821846) (.seq (.w4 90153500343731842 112847124290146026 157841141223467817 112806635352951010) (.w4 366130919224973326 117729659993262194 151654159344273002 136026422829845938))) (.seq (.w4 14007307850426202 109848803271970870 134334849976443990 77768305317580698) (.seq (.w4 102388307392006550 75225954959035410 61302315231413906 133632687065697331) (.w4 314340996443606310 292534889038813170 134337564159582930 214945575857750366)))) (.seq (.seq (.w4 16255186625561114 21328483620029350 380066154133685866 10626722197347494) (.seq (.w4 314337959808663554 28221914499321558 116605164612819090 208506280794328214) (.w4 363880648318716342 131379354042568482 111254846488775730 119558285265799086))) (.seq (.w4 58478193926934586 61302315478885462 21325657244894038 14007531231061850) (.seq (.w4 392732589373197630 355303465352498922 32028308062506571 159953234636254202) (.w4 61582166709308726 67487154331651506 28362703520598526 13029206374289110)))))) (.seq (.seq (.seq (.seq (.w4 117730475999432214 77618887405145406 86344285505783418 151790009320408706) (.seq (.w4 65664009158952779 58619859072388154 392737988158621298 136449627223952694) (.w4 134336249853839230 382605704857060134 82544689855047514 345306040144040970))) (.seq (.w4 32023063629597990 70863694156860438 344878995614673318 120832490436895754) (.seq (.w4 29629319452495938 126875711200372730 57773389769411894 116894469326578334) (.w4 119286478321288918 136455811962306958 90005216606227670 140530481739796042)))) (.seq (.seq (.w4 283632213486545530 70863161550901482 345872271144715906 116743934932888090) (.seq (.w4 392731554079516666 61576218267160790 14007020425776562 67487154312122138) (.w4 382599150743916106 45679649844078450 71715390482351458 379076427150722414))) (.seq (.w4 131387789124895570 21325361246440662 119286478321288810 134344749636977038) (.seq (.w4 355303465348697674 375141346965163930 330386813872841614 13030082825358530) (.w4 21325399646208806 136449623078143594 86346136637870134 129974371279768782))))) (.seq (.seq (.seq (.w4 90012797524580366 59041182468869026 117730836814172378 123368393954494578) (.seq (.w4 136023209955764654 382599150743922522 58478215337944946 365004443482655582) (.w4 13446933846133974 115760632295392542 308010111557111586 67208956248266470))) (.seq (.w4 129972837993351158 76071810400201570 57776370474355198 61576218250907866) (.seq (.w4 119286478321290826 355302606354841998 146306607448133530 69184460935335994) (.w4 71003924824000674 59182409567897218 59078089392719502 184582153153487361)))) (.seq (.seq (.w4 48908465551907010 47088258349338134 61011503063179774 146301079523493806) (.seq (.w4 115626985984034430 57773390023167782 14007020425776562 140530481999187738) (.w4 355330901803608698 77619707927668901 119840958550313042 348397424151957558))) (.seq (.w4 151648283993646058 121950912816943322 117728968538262022 186797554153229222) (.seq (.w4 199225088420022570 70863612529282178 99011578336841946 75931076975462270) (.w4 2159 0 0 0)))))))
def a26 : List (Nat × Nat) := [(2694,4868360199264155667858642837127196),(1022,1066735138777167778212788132113543561682966419645063749660),(914,72543187029738760314560570),(2524,76775644915039418750345274),(866,12806783435447412020398306071305857798535229485254804256063546),(539,11034262249372045774797690683662475)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 46).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 55 then (if page < 27 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x27de4fb89f693ec27d64fa89f493e827ce4f98850903c207640e07f70f9c1de233b858d0a8e151a2a0053c0a7414e029bc5358a6314c428d45060a0a13c427744ea09b012c8238845d87f90f9e1dfc3bc075f0e701a68329064a0ba217342e105800a7414e0291850a06000be4158027004dc09a40ff0141 else (if page < 2 then 0x285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f0 else 0x28de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430)) else (if page < 4 then 0x295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a389470 else (if page < 5 then 0x29de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0 else 0x2a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f0))) else (if page < 9 then (if page < 7 then 0x2ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a989530 else (if page < 8 then 0x2b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab89570 else 0x2bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b0)) else (if page < 11 then (if page < 10 then 0x2c6458c4b18162f2c5c58b4b16162b2c5458a0b1396262c4a588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f0 else 0x2ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a1633) else (if page < 12 then 0x2d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a1673 else 0x2de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b3)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f4 else (if page < 15 then 0x2ee85dccbb917702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a9734 else 0x2f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc5978a2f125e20bc397862f0a5e10bc197822f005dfcbbf177d2ef85decbbd17792ef05ddcbbb1775)) else (if page < 18 then (if page < 17 then 0x2fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b7 else 0x306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f7) else (if page < 19 then 0x30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307660e8c1c9838 else 0x317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a))) else (if page < 23 then (if page < 21 then 0x31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863a8c7498e831ce6398c7298e431c66384c7018df31bc6374c6e18db31b46364c6c18d731ac6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba else (if page < 22 then 0x327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366464c8c1917322c6454c8a191232226440c87990e321a6430c85990a32126420c8319053208640cc811901320063fcc7f18fd else 0x32fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940)) else (if page < 25 then (if page < 24 then 0x337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc09980 else 0x33fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0) else (if page < 26 then 0x34826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a00 else 0x35026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a42))))) else (if page < 41 then (if page < 34 then (if page < 30 then (if page < 28 then 0x35846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a82 else (if page < 29 then 0x36086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d661acb35946b24d641ac7358c6b14d621ac3 else 0x36906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1b36346c64d8c1b1636286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b05)) else (if page < 32 then (if page < 31 then 0x37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b49 else 0x37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a) else (if page < 33 then 0x38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb else 0x389c7134e261c4b38947124e241c47388c7110e219c4238827100e1f9c3e387a70f0e1d9c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b))) else (if page < 37 then (if page < 35 then 0x391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f else (if page < 36 then 0x399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90 else 0x3a247444e881d0f3a1c7434e861d093a10741ce831d053a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0)) else (if page < 39 then (if page < 38 then 0x3aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d13 else 0x3b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d763ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d55) else (if page < 40 then 0x3bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da43b467688ed09da03b3e7674ece1d9b3b347664ecc1d97 else 0x3c38786cf0d1e193c30785cf0a9e143c267848f089e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef11de13bc0777ceef1ddd3bb8776ceed1dd9)))) else (if page < 48 then (if page < 44 then (if page < 42 then 0x3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e293c50789cf131e253c48788cf111e213c40787cf0f1e1d else (if page < 43 then 0x3d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f301e5f else 0x3dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b30f659eca3d927b20f639ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea1)) else (if page < 46 then (if page < 45 then 0x3e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c0cf811f013e007bfcf7f1efd3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee3 else 0x3ece7d98fb29f643ec67d88fb09f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f26) else (if page < 47 then 0x3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f993f307e5cfcb1f953f287e4cfc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f68 else 0x3fd67fa8ff49fe83fce7f98ff29fe43fc47f84ff01fdf3fbc7f74fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa))) else (if page < 51 then (if page < 49 then 0x405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec else (if page < 50 then 0x40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da039407080dd01b2035406880cd018a030405e80b9016a02c else 0x416482c5057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881c9038206e)) else (if page < 53 then (if page < 52 then 0x41e683c9078a0f041de83b9076a0ec41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3 else 0x426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232845d08b21154228844d08921114220843d087210d4218842d08521094210841d083210542088409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f4) else (if page < 54 then 0x42f285e10bba17642e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942ae85590aaa15442a685490a8a150429e85390a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427284e109ba136 else 0x437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb2195432886490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f50be217a)))))) else (if page < 83 then (if page < 69 then (if page < 62 then (if page < 58 then (if page < 56 then 0x440288010ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c9439087150e221c3438487050e021bf else (if page < 57 then 0x44848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202 else 0x45068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912c225744ac895512a225344a48945128224f449c8935126224b449489251242247448c89151222243)) else (if page < 60 then (if page < 59 then 0x458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a2d145228945108a19142a284 else 0x460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b8517022df45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c6) else (if page < 61 then 0x46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ce919ca338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c51189a312461e8c39186a30c46168c29184a308 else 0x471a8e311c5a38a47128e211c3a38647088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d))) else (if page < 65 then (if page < 63 then 0x47a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a9474c8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e else (if page < 64 then 0x48249045208240f481c9035206240b481490252042407480c901520224034804900520023fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d1 else 0x48a69149228a450489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a9214a428484e9099212a42448469089210a420483e907520e241b4834906520c2417482c905520a2413)) else (if page < 67 then (if page < 66 then 0x49269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a46048be917922ea45c48b6916922ca45848ae915922aa454 else 0x49a69349268a4d0499e9339266a4cc49969329264a4c8498e9319262a4c449869309260a4c0497e92f925ea4bc497692e925ca4b8496e92d925aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498492e925924aa494) else (if page < 68 then 0x4a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d949b0935926aa4d4 else 0x4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225424a82950129fa53e4a7a94f129da53a4a7294dd29b25344a6494c5298252f4a5c94b5296252b4a5494a529425274a4c9495291a5224a42948128fa51e4a3a947128da51a4a32946128ba516)))) else (if page < 76 then (if page < 72 then (if page < 70 then 0x4b3696652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b else (if page < 71 then 0x4bbc97752ee25db4bb497652ec25d74bac97512e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6096bd2d725ad4b5896a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c else 0x4c42987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df)) else (if page < 74 then (if page < 73 then 0x4cd899a9334a6684cce9999332a6634cc2998132fa65e4cba997132da65a4cb2996132ba6564caa9951329a6504c9e9939326a64b4c94992532426474c8c991132126414c8098fd31f263d4c7898ed31d26394c7098dd31b26354c6898cd31926314c5e98b9316a62c4c5698a9314a6284c4e9899311a622 else 0x4d5c9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533ba6754ce899cd33926714ce099bd337266d) else (if page < 75 then 0x4de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b8d37126e14dc09b7d36ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b34d649ac535826af else 0x4e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4c9c9539227234e449c85390271f4e3c9c7538e271b4e349c6538c27164e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f2))) else (if page < 79 then (if page < 77 then 0x4ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a527494e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b2734 else (if page < 78 then 0x4f689ecd3d927b14f609ebd3d727ad4f589ead3d527a94f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb2775 else 0x4fe89fcd3f927f14fe09fbd3f727ed4fd89fad3f527e94fd09f9d3f327e54fc89f8d3f127e14fc09f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd4f989f2d3e527c94f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b5)) else (if page < 81 then (if page < 80 then 0x5068a0cd41928315060a0bd417282d5058a0ad41528295050a09d41328255048a08d41128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f5 else 0x50eaa1d1439a87250e2a1c1437a86e50daa1b1435a86a50d2a1a1433a86650caa191431a86250c2a18142fa85e50baa17142da85a50b2a16142ba85650aaa151429a85250a2a141427a84e509aa131425a84a5092a121423a846508aa111421a8425082a10141fa83e507aa0f141da83a5072a0e141ba835) else (if page < 82 then 0x5170a2dd45b28b45166a2c9458a8b0515ea2b9456a8ac5156a2a9454a8a8514ea299452a8a45146a289450a8a0513ea27944ea89c5136a26944ca898512ea25944aa8945124a245448288f511ca235445a88a5112a221443a886510aa211441a8825102a20143fa87e50faa1f143da87a50f2a1e143ba876 else 0x51f0a3dd47b28f551e8a3cd47928f151e0a3bd47728ed51d8a3ad47528e951d0a39d47328e551c8a38d47128e151c0a37d46f28dd51b8a36d46d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5198a32d46528c95190a31d46328c55188a30d46128c15180a2fd45f28bd5178a2ed45d28b9))))) else (if page < 97 then (if page < 90 then (if page < 86 then (if page < 84 then 0x5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928524ea49549229235244a485490291f523ca47548e291b5234a46548c2917522ca455489a9125222a441487a90e521aa431485a90a5212a41d48329055208a40d48129015200a3fd47f28fd51f8a3ed47d28f9 else (if page < 85 then 0x5310a61d4c329855308a60d4c129815300a5fd4bf297d52f8a5ed4bd297952f0a5dd4bb297552e8a5cd4b9297152e0a5b94b6a96b52d2a5a14b3a96652caa5914b1a96252c2a5814aea95c52b4a5654ac295652aaa5514a92950529ca5354a6294b5294a5254a42947528ca5154a229435284a50149ea93c else 0x5390a71d4e329c55388a70d4e129c15380a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b55368a6cd4d929b15360a6bd4d729ad5358a6ad4d529a95350a69d4d329a55348a68d4d129a15340a67d4cf299d5338a66d4cd29995330a65d4cb29955328a64d4c929915320a63d4c7298d5318a62d4c52989)) else (if page < 88 then (if page < 87 then 0x5426a849508aa10541aa829504aa06540aa811501aa025402a8014ffa9fe53faa7f14fda9fa53f2a7e14fba9f653eaa7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a7694ec29d753aaa7514e9a9d253a2a73d4e729cd5398a72d4e529c9 else 0x54aaa951529aa5254a2a941527aa4e549aa931525aa4a5492a921523aa46548aa911521aa425482a90151faa3e547aa8f151daa3a5472a8e151baa36546aa8d1519aa325462a8c1517aa2e545aa8b1515aa2a5452a8a1513aa26544aa891511aa225442a88150faa1d5436a86950caa18542ea85950aaa14) else (if page < 89 then 0x552caa5554a2a935524aa455482a8f551caa355462a8b5514aa255442a87550caa155422a835504aa055402a7f54fca9f553e2a7b54f4a9e553c2a7754eca9d553a2a7354e4a9c55382a6f54dca9b55362a6b54d4a9a5533aa6654caa991531aa6254c2a98152faa5e54baa97152daa5a54b2a96152baa56 else 0x55aeab5956aaad455a6ab49568aad0559eab39566aacc5596ab29564aac8558eab19562aac45586ab09560aac0557eaaf955eaabc5576aae955caab8556eaad955aaab45566aac9558aab0555eaab9556aaac5556aaa9554aaa8554eaa955522aa35544aa855502a9f553caa7554e2a9b5534aa6554c2a97))) else (if page < 93 then (if page < 91 then 0x5634ac6558c2b17562cac5558a2b135624ac455882b0f561cac355862b0b5614ac255842b07560cac155822b035604ac055802aff55fcabf557e2afb55f4abe557c2af755ecabd557a2af355e4abc1577aaee55daabb1575aae955ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad8 else (if page < 92 then 0x56c0ad7d5af2b5d56b8ad695acab5856aead595aaab5456a6ad455a7ab4e569aad2d5a52b495690ad1d5a32b455688ad0d5a12b415680acfd59f2b3d5678aced59d2b395670acdd59b2b355668accd5992b315660acbd5972b2d5658acad5952b295650ac9d5932b255648ac8d5912b215640ac7958eab1c else 0x5748ae8d5d12ba15740ae795ceab9c5736ae655cc2b97572cae555ca2b935724ae415c7ab8e571aae315c5ab8a5712ae215c3ab86570aae115c1ab825702ae015bf2b7d56f8aded5bd2b7956f0addd5bb2b7556e8adcd5b92b7156e0adbd5b72b6d56d8adad5b52b6956d0ad9d5b32b6556c8ad8d5b12b61)) else (if page < 95 then (if page < 94 then 0x57d2afa15f3abe657caaf915f1abe257c2af815efabde57baaf715edabda57b2af615ebabd657a8af4d5e92bd0579eaf395e6abcc5796af295e4abc8578caf155e22bc35784af055e02bbf577caef55de2bbb5774aee55dc2bb7576caed55da2bb35764aec15d7abae575aaeb15d5aba95750ae9d5d32ba5 else 0x5852b0a1613ac26584ab091611ac225842b08160fac1e583ab07160dac1a5832b06160bac16582ab051609ac125822b041607ac0e581ab031605ac0a5812b021603ac06580ab011601ac025802b0015ffabfe57faaff15fdabfa57f2afe15fbabf657eaafd15f9abf257e2afc15f7abee57daafb15f5abea) else (if page < 96 then 0x58d2b1a1633ac6658cab191631ac6258c2b18162fac5e58bab17162dac5a58b2b16162bac5658aab151629ac5258a2b141627ac4e589ab131625ac4a5892b121623ac46588ab111621ac425882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0c1617ac2e585ab0b1615ac2a else 0x5952b2a1653aca6594ab291651aca25942b28164fac9e593ab27164dac9a5932b26164bac96592ab251649ac925922b241647ac8e591ab231645ac8a5912b221643ac86590ab211641ac825902b20163fac7e58fab1f163dac7a58f2b1e163bac7658eab1d1639ac7258e2b1c1637ac6e58dab1b1635ac6a)))) else (if page < 104 then (if page < 100 then (if page < 98 then 0x59d6b3a9674ace859ceb399672ace459c6b389670ace059beb37966eacdc59b6b36966cacd859aeb35966aacd459a6b349668acd0599eb339666accc5996b329664acc8598eb319662acc35982b30165facbe597ab2f165dacba5972b2e165bacb6596ab2d1659acb25962b2c1657acae595ab2b1655acaa else (if page < 99 then 0x5a66b4c9698ad2f5a5cb4b56962d2b5a54b4a56942d275a4cb4956922d235a44b4856902d1e5a3ab47168dad185a2eb45968aad145a26b449688ad105a1eb439686ad0c5a16b4256842d075a0cb4156822d035a04b4056802cff59fcb3f567e2cfb59f4b3e567c2cf759ecb3d567a2cf259e2b3c1677aced else 0x5aeab5d16b9ad725ae2b5c16b7ad6e5adab5b16b5ad6a5ad2b5a16b3ad665acab5916b1ad625ac2b5816afad5e5abab5716adad5a5ab2b5616abad565aa8b54d6a92d515aa0b53d6a72d4d5a98b52d6a52d485a8eb5196a2ad445a86b5096a0ad405a7eb4f969ead3c5a76b4e969cad385a6eb4d969aad34)) else (if page < 102 then (if page < 101 then 0x5b6ab6d16d9adb25b62b6c16d7adae5b5ab6b16d5adaa5b52b6a16d3ada65b4ab6916d1ada25b42b6816cfad9e5b3ab6716cdad9a5b32b6616cbad965b2ab6516c9ad925b22b6416c7ad8e5b1ab6316c5ad8a5b12b6216c3ad865b0ab6116c1ad825b02b6016bfad7e5afab5f16bdad7a5af2b5e16bbad76 else 0x5beab7d16f9adf25be2b7c16f7adee5bdab7b16f5adea5bd2b7a16f3ade65bcab7916f1ade25bc2b7816efadde5bbab7716edadda5bb2b7616ebadd65baab7516e9add25ba2b7416e7adce5b9ab7316e5adca5b92b7216e3adc65b8ab7116e1adc25b82b7016dfadbe5b7ab6f16ddadba5b72b6e16dbadb6) else (if page < 103 then 0x5c7eb8f971eae3c5c76b8e971c2e375c6cb8d571a2e335c64b8c1717ae2e5c5ab8b1715ae2a5c52b8a17132e255c48b88d7112e215c40b87970eae1c5c32b86170bae165c2ab851709ae125c22b8417072e0d5c18b82d7052e095c0eb819702ae045c06b8057002dff5bfab7f16fdadfa5bf2b7e16fbadf6 else 0x5d08ba0d7412e805cfeb9f973eae7c5cf6b9e973cae785ceeb9d973aae745ce6b9c9738ae705cdeb9b9736ae6c5cd6b9a9734ae685cceb999732ae645cc6b989730ae605cbcb97572e2e5b5cb4b96572c2e575caab951729ae525ca0b939726ae4c5c96b929724ae485c8eb919722ae445c86b909720ae40))) else (if page < 107 then (if page < 105 then 0x5d9ebb39766aecc5d96bb297642ec75d8abb09760aec05d7ebaf975e2eba5d70badd75aaeb45d66bac9758aeb05d5ebab9756aeac5d56baa9754aea85d4cba91751aea25d42ba8174fae9e5d3aba7174dae9a5d32ba6174bae965d2aba51749ae925d22ba41747ae8e5d1aba31745ae8a5d12ba21743ae85 else (if page < 106 then 0x5e3abc7178daf1a5e32bc5d78b2f145e24bc457882f0e5e18bc2d7852f095e10bc1d7832f055e08bc0d7812f015e00bbfd77f2efd5df8bbed77d2ef95df0bbdd77b2ef55de8bbc57782eef5ddcbbb1775aeea5dd2bba1773aee65dcabb91771aee25dc0bb7d76f2edd5db8bb6176baed65da8bb4d768aed0 else 0x5eccbd957b22f635ec4bd857b02f5f5ebcbd6d7acaf575eacbd557aa2f535ea4bd457a82f4f5e9cbd357a5af4a5e8ebd197a2af445e86bd057a02f3f5e7cbcf579e2f3b5e74bce579c2f375e6cbcd579a2f335e64bcc57982f2f5e5cbcb1795af2a5e52bca1793af265e4abc91791af225e42bc8178faf1e)) else (if page < 109 then (if page < 108 then 0x6456dcfdcf8b10f75bce4fdca73a026982d729b7cb31165c4d7f9c95386970aedfadbd638e56e0ad349c27b9d7757ce7a5ce4b7016414db55cee379b73aaeb89bf2baa67614bf317c62f865f0abe117c0af805efcbdf57bdaf7a5ef0bddd7bb2f755ee8bdcd7b92f715edebdb57b62f6b5ed4bda57b42f67 else 0x6518e0a5c7c374d7168d785ce03815617cc8fdcd1338c69b4e77dcd8352a6116c229b29b9af6f52d72db66338a6446d8dd90fbae669bed4e9a29302c75eec6b1bb3304875acc7f9bc3345a7378df51a85b2406a7cd291be636e867ecc5bdb4bb88569fadf9dd50b1fc753ed641af2b4b57056e821adbb262) else (if page < 110 then 0x6ed2e6718d4b47b7566c6dd9d833b262f6e6ddb41380b6ef6c83d9b132596372c67192b34626f3ac155821b06a6cfee5a1d1f36af6304e4a1c6e34516868e25183e376471baebfda103aae734ee075d4139a3752eca2595e375f6b66e8dd8cd36ad6de0dea1c7431a2713cdaa99fd38db746ad23d948ba33 else 0x641acd51ce7338467e0e9e1d3ab3d86b10e855852b275614ce9c5c4d36d2688edf89891baa4)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12274 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12274)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 20, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7060) : wantedMask i=outRhs i := by
  by_cases he0_55 : i<3520
  · by_cases he0_27 : i<1728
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
    · by_cases he27_41 : i<2624
      · by_cases he27_34 : i<2176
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
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
        · by_cases he34_37 : i<2368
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
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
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
      · by_cases he41_48 : i<3072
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
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := outPg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
            · by_cases he46_47 : i<3008
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
        · by_cases he48_51 : i<3264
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
  · by_cases he55_83 : i<5312
    · by_cases he55_69 : i<4416
      · by_cases he55_62 : i<3968
        · by_cases he55_58 : i<3712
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
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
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
        · by_cases he62_65 : i<4160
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
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
      · by_cases he69_76 : i<4864
        · by_cases he69_72 : i<4608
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
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
            · by_cases he81_82 : i<5248
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
    · by_cases he83_97 : i<6208
      · by_cases he83_90 : i<5760
        · by_cases he83_86 : i<5504
          · by_cases he83_84 : i<5376
            · have h := outPg83 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases he84_85 : i<5440
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
        · by_cases he90_93 : i<5952
          · by_cases he90_91 : i<5824
            · have h := outPg90 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases he91_92 : i<5888
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
      · by_cases he97_104 : i<6656
        · by_cases he97_100 : i<6400
          · by_cases he97_98 : i<6272
            · have h := outPg97 ⟨i-6208,by omega⟩
              rw [show 6208+(i-6208)=i by omega] at h
              exact h
            · by_cases he98_99 : i<6336
              · have h := outPg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
        · by_cases he104_107 : i<6848
          · by_cases he104_105 : i<6720
            · have h := outPg104 ⟨i-6656,by omega⟩
              rw [show 6656+(i-6656)=i by omega] at h
              exact h
            · by_cases he105_106 : i<6784
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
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
