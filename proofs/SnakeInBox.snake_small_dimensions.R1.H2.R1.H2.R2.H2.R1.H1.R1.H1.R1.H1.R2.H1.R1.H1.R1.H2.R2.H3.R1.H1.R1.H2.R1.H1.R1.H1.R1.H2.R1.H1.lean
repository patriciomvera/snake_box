import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3480d103400cf03380cb03180c503100b902cc0b202c40af02b80a702980a402880a10254094024c0920244090022c0890220087021807a01e407101c006f01b806d01a0064018c062017c05e017005b01680550134048010c04200f403c00ec02c00ac024006c01a00640180058014 else 0x63418c062c188060c18105ec16f05b816d05ac164057c15e055c150052c14505101430508141050013f04f813d04ec13a04e413804d413404c412f04b812d04b01270498124048c115043410c042c10a0424108041010103ac0e8039c0e603740dc03680d903600d703580d503500d3) else (if page < 3 then 0x858211083c20e082c206080c202080420007fc1fe07f41fc07ec1fa07e01f707d81f407cc1f207c41f007bc1ee07b41ec07ac1ea079c1e507881e007641d807581d307381cb07281c907201c707181c407081c006fc1be06a81a506901990660197065819506501930648191063c18e else (if page < 4 then 0xaf42b70ad82b50ad02b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a8029f0a7829d0a5c2960a542930a3828a09e027009bc26e09ac26a09a42680990263098825f09782580934249092024308f823d08f023a08e423808d023208c422f087421c086c218 else 0xda03630d883610d8035f0d7833e0cf43370cd83340ca03260c903170c543140c4c3050c103030c083010c002fe0bf42fc0bec2fa0be42f70bd02f10bc02ee0bac2ea0ba02e20b842da0b602d70b582d50b502d30b482d10b402cf0b382cd0b302cb0b282c90b202c70b182c50b102be))) else (if page < 7 then (if page < 6 then 0x10b042b108041f107841c106c416103440c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fc43e70f683d90f5c3d60f503d30f483cf0f383cc0f283c90f183c00efc3ba0ee03b50ec83b10eb43ab0ea839e0e7439c0e643940e2c38a0e243880e1c3860de03760dd43730da8369 else 0x13044c012fc4be12f44bc12ec4ba12e44b812d84b512d04b312c84af12b04ab12984a0126c498125c4961250493124848e1230488120c47e11f447c11ec47a11e447811d847511d0473119445911604531144450113844d113044b11284491120444110c44210e443610d043210bc42d) else (if page < 8 then 0x15d856d15b056b15a8550153854d1530546150053e14f053a14e052f14ac52a14a4523148051f147851d147051b1464518145c5161454513144850f143850d143050b1428509142050714185051410503140850013f44fb13b84ed13b04eb13a84e913a04e713984e413304ca13244c2 else (if page < 9 then 0x18b062918a06271898625186461818586151848611183860d183060b182460017f45fa17e45f717d85f517d05f317c85f017b45eb17a85dc17645d5174c5d117205c4170c5c216ec5b616d45b416cc5b216c45a916a0596164c591164058f163858d1624585160057f15ec57a15e0577 else 0x1c5c7161c547141c4c7121c447101c2c70a1c1c7061bc86f11bc06ef1bb86ed1ba46e81b9c6e51b8c6b61ad06b31ac86b11aac67719cc67219c066e19a06671994664198c65f197865d196c65a196065619546531948651193c64c192c64a1924648191063e18d463418c463018bc62e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1f187c51f107c31f007be1ee87b91ed07ae1e7c79c1e5c7961e507931e487911e4078f1e3878d1e2c78a1e187851e107831e087811e0077f1df87791de07761dd07641d847601d7c75d1d647561d407351cc872f1ca87291c987251c907231c887201c7c71e1c7471c1c6c71a1c64718 else 0x211884520ac82a20a0827209882520908232084820207c81020288092014804200c80220047fe1ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47f01fbc7ee1fb47ec1fac7ea1f707db1f687d91f607d71f587d51f507d31f487d11f407cf1f387cd1f307cb1f287c91f207c7) else (if page < 13 then 0x247891d247091b246891924609172458915245091324488fb23e88f923d88f023b48ec23ac8ea23a48e823948db23688d923608d723488d023348cc232c8c022f08bb22d88ad22b08ab22a88a922a088f223888d2228887220487421c487021bc8622184860217c84f21288492120847 else (if page < 14 then 0x27d09f027b89ed27b09eb27949e327809dd27709d9275c9d627549d427489c8271c9c327049b926d89b526c09ac26ac9aa26949a0267899d267099b266899526509932618984260097d25f097b25e897825cc96f25b896d25a0965259095d257095b256894024fc93e24f493824b092b else 0x29e0a7529d0a7329c8a7129c0a6f29b8a6c29aca6a29a0a64298ca622984a60297ca5e2970a5b2968a582948a4f2918a45290ca422904a4028fca3d28f0a3b28e8a3928e0a3728d8a3428cca3228c4a3028bca2e28b0a2a28a4a28289ca212850a122840a0f2838a0d2830a08281ca06))) else (if page < 18 then (if page < 16 then 0x39e0e7639c8e6e39b0e6a3990e583958e523908e4038f0e2b38a4e11383ce0137d4df337bcda03678d9c3660d943648d903630d8a3620d8234d4d2f34acd29349cd233448cc63308cc032f8cba32a4ca12a3ca8e2a34a8c2a2ca8a2a24a872a18a852a0ca8029fca7e29f4a7c29eca79 else (if page < 17 then 0x47451cf47151c346e11b746d51af469d1a54665197462d18945f917d45ed17545b916c458515e4561150452514044cd126446510c43fd0f443a10d1431d0bf42e10b642c10ae42a90a84298ed43b40ec83b18ec43ad8eb43ac8eae3aa8ea83a98ea23a70e9a3a60e943a40e8e39f8e7a else 0x4fa93a84e9139c4e4d38a4df53714d913574d393474d1933f4ce53374cc132a4ca13224c7931d4c513124c193054bfd2f94bd12ef4b952e34b512d24b112c24ae52b24ac12a74a892a14a5928d4a0d27349a925f493924c490524048e1237487d21d483d20d47f91fc47b91ec477d1dd)) else (if page < 19 then 0x51614565155454514d450512544751194455111443510943750d943450cd43250c542e50b542c50ad42a50a1427509942550914235089421508141f507541c506d41a5065418505d4165055414504d405501140350093fe4ff53fc4fe13f74fd53f44fcd3f24fc13ef4fb93ed4fb13eb else (if page < 20 then 0x538d4dd53714db53694d9534d4d0533d4cc53294c953014bf52f94bd52ed4b952e14b752d94b552cd4b252c54b052bd4ae52b54ac52ad4aa52a54a8529d4a652954a4528d4a252854a0527d49d527149a526548e523547751d947451c546d51a946951a146651914635189460517545b else 0x57b15ea57a15e757995e557915e357895da575d5c5570d5c056ed5b956c55aa568d5a15681598565d592564157e55f556f55655555535546550d54254ed53954dd53654b9529549d521547951d5471517542d5095419505540d50053f94fa53e54f553ad4ea53a54e8539d4e653954e4))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x5c157025c056fe5be96f45bc96eb5ba16e55b916e25b696d85b5d6ce5b356c05afd6ba5ae56b85add6b25ab56a75a7d69b5a556945a3968259ed67859d566a59a5668598565d5965656592d644590d64158fd63e58e963858dd63258c162e588d619584960c582d60257f15fb57e15ed else 0x60c582f60b982c60ad82a60a5828609d8266095822608181f603980c602980760017ee5fb57ec5fad7e95f957e35f857df5f317c45f0d7c05ed97b55eb17a45e797975e4178f5e217875de17735d717575d457505d3d7485d1d7455cd57345cc972f5cb972b5c857205c497105c3970d) else (if page < 24 then 0x62b98ab62a589b626189762558936245890623988d62218876219884620d87c61ed87861dd87661d587461cd87161bd86c61a986961a18636189861617d85d617185b61618576159855614d8526145850613d84e613184b6129849612184761198436109841610183f60ed83760d1832 else (if page < 25 then 0x65c1968659d9656561956655595465459506525948650993f64f193764c993164ad929646190f643990b642590163e58f863d98f563c58ef63b58eb63a98e963998e5638d8e163818df63758dc63658d8635d8d563518d263418cf63398cc63258c863198c5630d8bf62e58b462cd8b2 else 0x6b75adc6b59acd6b09ac06aedaaf6aa1a9a6a49a7869d5a7369a1a646981a596959a546949a516941a4e6935a48691da3f68f5a166845a0e6831a0968019fd67e99f667d59f467cd9ec67a19e267819dc67699d267319c367019bb66e59b666d19a466499916631983660998165f1971))) else (if page < 28 then (if page < 27 then 0x7095c247075c1b705dc15704dc12703dc0c7015c037009bff6ff9bfc6fddbee6fb5beb6f91be06f71bcb6eb1ba66e71b9a6e65b8c6e29b806dedb6e6d91b606d71b5b6d65b4d6d2db4a6d0db3f6cf5b3a6ce5b306cb9b286c95b066c15b026bc9aee6bb1aea6ba5ae86b99ae56b89ae0 else 0x759dd5d7545d4e7519d3f74e5d2c7495d227485d1f7479d1c7449d107421d0473e1cf773d5ced739dce47385ce07369cd7733dcce7335ccc7309cbf726dc9a7255c947245c8f722dc8671f1c7971ddc7571c1c6f71adc617165c537141c4f711dc45710dc3a70e1c3770bdc2d70adc28) else (if page < 29 then 0x7a19e8279f5e7779d9e7479cde7179bde6e7989e5c7965e58794de527939e4d78dde3578c9e3178c1e20787de1e7875e137839e0d7831e077819e0577b5dec77a1ddc7749dc176dddb476cddb276c1dac76a9da47689d9e7671d9b7651d927645d8f7631d8a7625d837605d7375b5d6a else (if page < 30 then 0x7d5df537d49f4d7d25f487d19f457d11f407cf5f397cddf367cd5f347ccdf2f7cb1f2b7ca5f267c89f217c7df1e7c71f197c5df147c49f107c31f077c19eff7be9ef97be1ef67badee67b91ee27b81eda7b41ecb7b29ec97b1dec57b0dec17b01ebe7ac5eae7aa1ea27a75e9c7a39e89 else 0x8112043810604080fa03d80f203a80e603880da03180a201d807201a8066017802e00a80120018001ffb7fe1ff37fc5fed7fadfe67f85fe07f71fd87f45fcc7f19fc47efdfb97eddfb47ec5fa77e95fa07e7df9c7e6df9a7e0df817e01f7c7de5f767dd5f747dcdf727da9f677d7df5e)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x854614e853214a851a144850614084fa13d84de13184be1268496124847611b842610583f60fc83e60f383be0ed837e0da83620d5833e0ce83220be82f20ba82e60b782c609d8262097825208d8232089821a084820e08081ea07581ba06b81a6068817605c816e059815a053813e045 else 0x88c222c88aa229889e2268896221888220f883620c882a209880a20187fa1fa87ca1f087be1ec87a61e8879e1e687921e387861df877a1da87561d4873a1cd87321ca87261c4870e1c287021be86e61b886d61b386ba1a4868219f8666198865618f85fe17e85f617785da171857215b) else (if page < 34 then 0x8d123438d0633a8cd632e8c9631a8c6630f8c3230b8c1a3048bee2fa8be62f38b9a2e58b922e28b622d28b462c88b1a2c58af22ba8ae22b78ad22b28a8e28c8a2e28a8a2628789ee27389be26d89b2265898625c896a259895a2558952252894624b891e246890623e88f623c88da234 else (if page < 35 then 0x9126447910e43c90de43690ca4309092412903a40b90064008ffa3fc8fe23db8f623d48f4a3d08f2e3ca8f263c88f123c18efa3bd8ef23b98ede3b68ed63b48eb23ab8ea63a78e963a48e8a39b8e4e38f8e0a3818e0237b8dea3798dc236e8db636c8da63668d623578d4a34f8d26348 else 0x956a5589556552953654c951e546950253e94de53294be521946650f943650a94164fa93c64ec93aa4e993a24df937a4d693524ce932e4c593124c392fa4bd92b24ab92924a3928649c926e49a9266495924e492923e48e9226488921a472919e457915a4559152452913a44d913244b))) else (if page < 39 then (if page < 37 then 0x990664098f663b98e663898de63698be62d98ae6299892623987e61e987261a9866617984660d981e605980e60297f25f097ba5ec97a65e5978e5d397465cf973a5cd972e5ca97265bc96ee5ba96e65b096be5ae96b65ab96a65a1967659c9662590963a588961a57d95e25779596563 else (if page < 38 then 0x9fc27e99f827de9ede7889dda7709d167449cf673c9cea71b9c627169c2e6ff9bf26f69bae6e89b8e6e09b6e6d59b526cf9b1e6c29b026bb9aa66a39a8a6a09a726959a4e68f9a3668b9a2268199fe67d99ee67999be665998e660997a65c996e6599962654994e651993a64b992a647 else 0xa426902a4068e8a3728c8a3068bfa2ca8b0a2b28a7a27e89aa262895a252893a24288da232887a216884a20e880a1fa87aa1e2877a1d286ea17e85ca15e856a15684ca122846a0f683aa0d6834a0ce82fa0b2829a0a2826a096824a08a821a07681ca066813a046810a0327fe9ff27f8)) else (if page < 40 then 0xa74a9d1a73e9cca72e9c9a71e9c6a70a9c1a6fa9bba6ea9b5a6d29afa6b29aba6a69a8a69e9a4a68e9a2a6869a0a67699ca66a998a65e993a64a991a64298fa63a98da632989a616982a5fe97ea5e2970a5ba96da59e966a58295da56294fa526947a4ae928a49e925a48a91ba46a912 else (if page < 41 then 0xa962a56a952a53a946a50a93aa49a922a44a90aa3fa8faa3ca8daa35a8baa2ba8a2a26a892a22a866a18a85ea14a84ea0ea832a0ba82aa08a81ea02a806a00a7fa9fda7f29fba7ea9f9a7de9f4a7ca9f0a7b69e9a7a29e7a79a9e4a78e9e1a7829dea7769dca76e9daa7629d7a7569d4 else 0xac3aaf3ab52aa9aaa2aa7aa9aaa4aa8eaa2aa86aa0aa6aa94aa36a85aa06a80a9fea7ea9f2a75a9c6a70a9baa6da9aea65a97ea5c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2654 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 30, refAt (2624+i.val)<11023 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2654) : refAt i<11023 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5969, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2654) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5969, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 253683731892218209 299007477016143698 45952239777030190 11329722147471370) (.w4 138978688518921822 373029130607208822 140249281615962198 103382789930291230)) (.seq (.w4 175153145182358042 354311650051952382 234127620298839890 253690586658706294) (.w4 98693614459758946 365154724414688790 132791405929500474 203021525903147846))) (.seq (.seq (.w4 66929023240307322 11329881082888566 46232267072667658 18656562973705510) (.w4 175007485818118834 354311650051953522 234127620298839890 133634353673343862)) (.seq (.w4 145172443670971766 277500592562576426 176555748275854769 67492080583516510) (.w4 164455876327445358 56506202552209990 247630598028565939 145033445763386654)))) (.seq (.seq (.seq (.w4 81561255096556978 71576409590009834 277468199651715002 133634353455370954) (.w4 354309442409530694 372044900067120978 372747655386048762 253683753349091338)) (.seq (.w4 214421099321925327 98588889178905206 70019041563576358 87611764495292278) (.w4 193447867610106606 357132764917729270 169382732192223166 170226113313575638))) (.seq (.seq (.w4 133068744915881714 234123222447753790 110701298489693046 253683731891556370) (.w4 307450532227163986 135744771539272070 71708845040408438 136027109785282498)) (.seq (.w4 132227889104884590 3308832191876850 372747655386039622 354315094558183402) (.seq (.w4 234127620298839890 253690586658706294 201045535793125327 253679741528514142) (.w4 278730907342771795 175153145286296858 364862980265254643 278730597854544674)))))) (.seq (.seq (.seq (.seq (.w4 3318706350400134 143347675459817490 210061514208906086 49195494188584970) (.w4 175295686550029638 373493463632128250 216530812797125257 369791820157223378)) (.seq (.w4 138989666459520854 142925462824621650 277467091567185898 162486775527836746) (.w4 210061514103788054 175295686754504714 134626783069022458 372039651444854486))) (.seq (.seq (.w4 310124127894078790 372043671832167882 18377398579530611 372044900067115694) (.w4 372747479255951610 365611618896515082 235950593361648197 233980165549001642)) (.seq (.w4 633720283929166 52716534137421834 289998431777654226 136028067610170166) (.w4 164596613815800686 234123222447756006 253690586658706294 7428002180959986)))) (.seq (.seq (.seq (.w4 367254701367039625 128425593162635318 78886590002695658 88033435777828818) (.w4 101266380356913598 71576169138293294 13722328298360662 354311804675362506)) (.seq (.w4 253690131180230482 136589810645674338 234121834996507134 20762900897272694) (.w4 44967339170004994 49189201734737614 216813295968299342 179376790278705906))) (.seq (.seq (.w4 107877563380472438 70159787644618946 87611764495288262 169239417559389426) (.w4 172901182185345734 46624501806075566 352758925010468886 141798227295280750)) (.seq (.w4 310965886589403822 162627508711522698 144473442365411858 134626783069022034) (.seq (.w4 164461098968485590 369089412811657798 103090212378316542 3315798546253370) (.w4 13909180766946630 637504205817681 132926976799090034 136027964531479242))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138103869516744054 144895878076636086 247630598250632474 170648445990014106) (.w4 81561255171920646 78886370948222362 88033435777959890 188662221731858882)) (.seq (.w4 169100419505261102 172901276674888398 372748432798716730 98449019168163246) (.w4 3309407867047962 56087997291630334 145179186808423750 354307050122316646))) (.seq (.seq (.w4 234127620298839890 253690586658706294 240450499390900975 24145428079252582) (.w4 145175080841186030 13867017122810714 103090212417242730 277465330586821118)) (.seq (.w4 135042965209546846 210061514103788098 175295686754504714 134623149634169166) (.w4 364866355119752518 372748518844471534 71230165287462 135610510782572334)))) (.seq (.seq (.seq (.w4 212560121897006 66920686727923562 291260340333250386 145172443831014254) (.w4 164597511345081214 277468238322929642 354170298425747286 369095417121151486)) (.seq (.w4 26952321224645674 144749483908211342 74667575008628414 87751960801118522) (.w4 141800443463272890 325741158145267950 135604729829205322 298020477263742182))) (.seq (.seq (.w4 47641235439027446 492591977006366 67063455491883014 65936103852541802) (.w4 169382848178104110 84376232531006166 47500626794981730 164454914226856022)) (.seq (.w4 143346155017278318 354315094593178466 234127620298839890 253690586658706294) (.seq (.w4 48062155285365763 46102662479290414 66498469690409766 164456718140901226) (.w4 253683731740037702 372044900067125074 288698921997379834 296613433029493566)))))) (.seq (.seq (.seq (.seq (.w4 23714569714739510 11330173379090414 84376159542383118 67769522407804894) (.w4 18370316109941310 291257729287653194 164597837881348674 33989553041903346)) (.seq (.w4 67485702417885094 135048995394228254 277468238322929642 354170298425747286) (.w4 369095417121151486 9930837643861034 71358776935310 291260340319233066))) (.seq (.seq (.w4 164597837881348674 68050993326260746 372746396992735102 102531634735288062) (.w4 210061514208907154 175295686754504714 325779843192793422 232150174386686925)) (.seq (.w4 113515670287357786 325741158145264454 144752112484420682 67485702418010138) (.w4 372745812870104966 277468238323847198 354170298425747286 369095417121151486)))) (.seq (.seq (.seq (.w4 91696625433812010 141798420481245934 224547764348059650 325746097619673358) (.w4 145175093708392006 277468238323845986 164457096060405062 144473442365411910)) (.seq (.w4 372044900067125074 372747273267128570 335595634443060551 143345553766681262) (.w4 356419954977475550 84801730614598406 171357476487895342 113648874235956262))) (.seq (.seq (.w4 107173910309703066 125333100735694922 70441266939759610 88174173266184142) (.w4 87611764495157702 71709364712181566 169101373053282214 172901186480575182)) (.seq (.w4 170226113313575738 176840779478797998 372744610285947454 354170298425747286) (.seq (.w4 369095417121151486 140220600980413482 272116245252483174 494039413106398) (.w4 295197923399508618 144473442365411070 69183314 0))))))))
def a0 : List (Nat × Nat) := [(1900,42205565041705071914175251611631476741),(1428,16949624572740699504337675956498178053),(1980,10425398722034937038408692013465631),(732,155352981954497169897160718),(2597,408372074311449731506247726187825435353116),(2595,948334915252664856379818205229),(337,109963981906017),(2532,60452305195830065851146284),(527,82283414095666452615047365862458819661332077577615592861190168581)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 176707292087257149 164460643909964698 234121835006464878 74285473377751926) (.w4 38355301685202833 74250172756460606 135042965326733398 210061514103788098)) (.seq (.w4 175295686754504714 176701313603676410 253690676548407314 337103735984033602) (.w4 107314750889331050 196827916748392398 169664207043630894 47510277666575066))) (.seq (.seq (.w4 144473442365410070 372044900067125074 335631467167426810 164460600906816213) (.w4 138106038141521602 13161551690662082 46235531247684566 132937319017285574)) (.seq (.w4 70714515335298 140255148531720466 176701317595730798 144752507882637886) (.w4 354311052991333630 234127620298839890 143352395788129142 356813186190870590)))) (.seq (.seq (.seq (.w4 107033009590570370 277470514901879790 145033982622239510 144751322250415870) (.w4 210061514297640190 175295686754504714 143345326269213006 83360246316468286)) (.seq (.w4 335876430709983182 300548958810735690 35684673702535218 137431607082029582) (.w4 175152827375623874 142077069451531118 144473442365417574 369089412811663186))) (.seq (.seq (.w4 253690676632299874 70160934499556375 99723447962244118 11331324405813102) (.w4 84376460317622274 172901164971665510 144473442365411070 176838104017086290)) (.seq (.w4 143352009022575514 277045935804319806 234121834996506318 175012412200391542) (.seq (.w4 279438497845324110 185290462002220734 51728734559346618 635279393097034) (.w4 66781989351391238 144900228886889550 179377202558341894 107174893979375498)))))) (.seq (.seq (.seq (.seq (.w4 352479180695603274 169101257036073746 47502937567466290 176560571637894914) (.w4 372744610285947454 354170298425747286 74243399863570242 164460222929243966)) (.seq (.w4 369089412811657798 140256261055124338 288127089940701510 138978688791938578) (.w4 137298566154094654 253690131377626830 369095417121151486 118437900376385427))) (.seq (.seq (.w4 273388427450191550 143341142627385674 289858235371947290 169381808528630206) (.w4 135042960995455706 132227889130705422 372744610285947454 354170298425747286)) (.seq (.w4 369095417121151486 137297161901117470 87753696002351647 169664211385653990) (.w4 119283621205084522 169239563562723258 357863064024584914 62557828650837725)))) (.seq (.seq (.seq (.w4 295206375895138594 270574291864850158 141803939537947630 140254285286152934) (.w4 372747359093330798 176560571599095110 144759383913336442 144473442365408510)) (.seq (.w4 372044900067125074 142470901958781178 283659657016977334 47791061151458746) (.w4 62567307621236750 34135951370814802 173188416688955590 92254873326916462))) (.seq (.seq (.w4 253259685252238970 141801847823336014 144752696637204418 363881112075308826) (.w4 354170298425747286 372754501624076798 233033838369378046 117589871844199785)) (.seq (.w4 339398823432621010 54680730006523662 201747634210148130 48344416278878682) (.seq (.w4 71002468847470 142085423171051550 307304367054326110 175011218017029950) (.w4 162908605731771250 47502937600234054 92258811817955074 356422119640082786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210061513992376338 175295686754504714 307343232218245454 71960316027137) (.w4 135602036770937306 162627508822681426 175295686577951298 28051332623313230)) (.seq (.w4 134197544097481602 175154833161390906 134335382338343442 354317731704801630) (.w4 234127620298839890 135048995641561974 179341774560766286 339812815424654342))) (.seq (.seq (.w4 215546492253834222 23293052913517346 492591946727902 168112345075221786) (.w4 307590841304031670 142078821691360198 140256011862615982 175012351888134854)) (.seq (.w4 164456722424336126 364584704950604518 210061513994742114 369095417121151486) (.w4 357445778058842122 307582126607507689 234121830580035166 133078559138190198)))) (.seq (.seq (.seq (.w4 310931325949509898 135747722338698290 87897010570725326 141798944492161858) (.w4 138989176833120658 145041314131421306 92264300756804126 176838026525085714)) (.seq (.w4 169664211331388326 210061514103657326 175295686754504714 372750979931384142) (.w4 268325862725223750 140249049687851398 71708845180000118 164597511463833534))) (.seq (.seq (.w4 129693716879058834 364584704974720074 210061513994742114 369095417121151486) (.w4 322542880946720778 142508022076086101 32302988169643982 83390047916206390)) (.seq (.w4 253398571506010058 132082242536278314 140255814294117406 279300123507228938) (.seq (.w4 70491181220170 45950805136834570 303641708956288290 307590841304031770) (.w4 138988111792767942 136588547903006842 162767868280640306 356429064603898434)))))) (.seq (.seq (.seq (.seq (.w4 145041073628319334 354170298425747286 47510166034913790 322542880963366654) (.w4 304627331066175537 234122157128880950 133500771603256182 358293565952139731)) (.seq (.w4 44091793887663361 46799245752472174 370076623846447302 122375113978091974) (.w4 363738179765995782 33570239803363218 181770491485949730 23153088528066710))) (.seq (.seq (.w4 162626318921958838 129700472682648086 113507883244128618 142075231133827594) (.w4 363463860263790534 210061514297640262 144759770488445438 173182640140125550)) (.seq (.w4 135610820138570774 253683731890900734 52433564192810834 24143417999958278) (.w4 138989202722457146 162627513044378066 363465441029460502 354170298425747286)))) (.seq (.seq (.seq (.w4 47510166034913790 253683740480835326 268325352560826687 138979422955962634) (.w4 85078399624351574 127159574360690378 70300525110430694 87893248110561226)) (.seq (.w4 255512528958065086 141795207889226562 363458521790355774 354310748118651606) (.w4 234127620298839890 372754501807313782 253683749056218438 140247482317185999))) (.seq (.seq (.w4 298020258288701098 66920690745672950 37940136983988082 175153145175154774) (.w4 354311650051952382 234127620298839890 47510277884547958 372041253467531154)) (.seq (.w4 330636172270571550 289857196272846166 46092981324423446 66920682155868170) (.seq (.w4 38634452807911282 244816913423470534 282675619978483390 179373581938136918) (.w4 98589902796951018 55804550944590310 282710847408245186 0))))))))
def a1 : List (Nat × Nat) := [(2384,5192923316647490999768606973575222),(1717,102164709944966477223534597),(1721,42540184433445541773838276148751114304),(2542,6133052057657393345466466140884157542465511569),(1655,42373199251181437184097941300884258890),(2185,6014075467224974843933),(2539,42374274412021468562094149979722727438),(2532,900809544262492241),(2164,6014147528117480431645),(2545,42374274325367178334824952134764830865),(1344,747749032103260390756932993055),(2291,9408740287136134037601),(2008,16121561519857331689984755979759337253631787368136314781311619783896447365771102966984588390666463305249954791468)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101409157983575905 173041069445023734 172901182185083602 164597511426610030) (.w4 144473442365412070 369089412811663186 49051440699877730 372047292446216222)) (.seq (.w4 51019180160360291 57781588921091414 75499126326702 297872906357514854) (.w4 175153145286299418 55803911082283586 130818418407933619 271140626315022358))) (.seq (.seq (.w4 283941471317462962 70301259603969990 38636802288585326 181210453521139378) (.w4 169528554979136534 47504187435324102 55806840189691794 293229132121575454)) (.seq (.w4 363881111934669682 144473442365411218 369089412811663186 144759860645276002) (.w4 107991776411851818 169101566514236950 76745781857293106 138136217880561626)))) (.seq (.seq (.seq (.w4 242146642065164242 142082674458167834 293228221335799402 297872906576134146) (.w4 135042965326728986 354170298425747286 372754501624076798 282672742489720134)) (.seq (.w4 144750209896748050 253689164813248846 93944423196696091 142078856118737634) (.w4 169804953025053774 144473442365411070 372044900067125074 145172169137137914))) (.seq (.seq (.w4 322962881342413866 137158971075403289 79308596400687850 372748419945140938) (.w4 171358829507579590 210061514043498374 145041245465156094 144472226603929578)) (.seq (.w4 372043671818279978 166712403737158606 292243407107989918 142083443081543774) (.seq (.w4 73820482803408714 20761199812086258 133077150319837186 169241247173126090) (.w4 172901182185476918 356422708092277614 282681087414437234 354309674478277382)))))) (.seq (.seq (.seq (.seq (.w4 369089412811659090 170223441850732570 135048428598398986 67213112853768526) (.w4 135741326958988814 205552717700859846 356421840469688710 99861913244206450)) (.seq (.w4 135042814884122602 145040794452430634 28229001241757102 322504385102413826) (.w4 210062076924990318 175295686754504714 205590028137343310 70441249781393309))) (.seq (.seq (.w4 140251463513738210 28229001241761490 135042961146183682 143344179469553694) (.w4 131108345726962238 175295686620292950 358391620065634638 253683749054124042)) (.seq (.w4 38634586085430995 363883332542598122 99861913244215650 175295686620292950) (.w4 144472226603935994 372043671818279978 140246090722093027 92257424570394594)))) (.seq (.seq (.seq (.w4 210061514084001738 175295686754504714 145041357314795854 358430940447838238) (.w4 38355301685202833 210061514076259390 175295686754504714 372750979931384142)) (.seq (.w4 365293099725395667 282672742210406226 175153145203204182 372044900067119686) (.w4 145181656564181242 273499088460522446 144752787048169862 359236775143876710))) (.seq (.seq (.w4 297870896262087458 282682182621009618 135042961169125406 354170298425747286) (.w4 369095417121151486 373140109340515370 144752787010824562 142085878390270054)) (.seq (.w4 144473442365411070 322511330023384914 297870896379530986 372044900067119982) (.seq (.w4 110695941592688890 84376451583382911 298156649066595850 132087542335864838) (.w4 272124912382183274 49058398555283814 169664211366645570 354311645729592174))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234127620298839890 253690586658706294 322510831918059182 70019621401307499) (.w4 358109212861730110 169664211363370362 47502937567465242 210061514297641534)) (.seq (.w4 175295686754504714 358149465514518862 32018090064937405 184018601837658634) (.w4 51589736492899426 180918524495201594 307592030740483950 48907739698111114))) (.seq (.seq (.w4 141802028243685134 169101265668483010 175153145176724182 210061514103656190) (.w4 175295686754504714 372747273374607694 134343774680590226 298195295478812702)) (.seq (.w4 311108930351073069 295197923405924082 182749778360574991 138139602314136006) (.w4 142498135160458034 309562072347251822 46374439127680814 164455906387104462)))) (.seq (.seq (.seq (.w4 141795817817057170 372748578864047118 354170298425747286 253690586475469310) (.w4 322501417349088622 43423616411935811 58204024843208234 493390859535878)) (.seq (.w4 144473442196595778 356429064603903826 322507696379601934 175159067973196286) (.w4 86035757649040238 87752759665035670 212869606693998514 142498483202100018))) (.seq (.seq (.w4 54396454745079822 326590402231993898 144758417542548014 169529688670019866) (.w4 175153145208050382 210061514103788098 175295686754504714 372750979931384142)) (.seq (.w4 373069739303315346 203717761382293421 134196130800537554 141382014850240342) (.seq (.w4 268041042837573430 293508287541872326 45950804980467318 289850551683056934) (.w4 175012235920875766 162908610052297586 210061514103788098 175295686754504714)))))) (.seq (.seq (.seq (.seq (.w4 356429064824498510 203760440579793870 57357383440205305 311242649902849586) (.w4 52567107664814338 175153084945204470 354170298425741054 132234134024821246)) (.seq (.w4 144758349022964066 224733938322971690 184162474836824005 237787194311904806) (.w4 298015696907599882 46796540040516526 309559907771686302 494017920304570))) (.seq (.seq (.w4 203719006940109042 204847466730559790 86345719919348458 70301096387087850) (.w4 87895790665795530 188667268318431678 173041069197822734 169804957441528530)) (.seq (.w4 162485551454032698 354311821850776130 234127620298839890 372754501807313782) (.w4 322504144638772550 253683740481753066 77479859339696743 138982618659367106)))) (.seq (.seq (.seq (.w4 181205033176204270 285487895934436335 46799280193340398 64678322917940638) (.w4 175151955387942330 234123222447755842 133500385053447030 322501417048147478)) (.seq (.w4 372043671614727498 272865614070353930 51732234987310933 64811750134450578) (.w4 140250544556542438 363882417705255478 212866797659818522 43421851200463058))) (.seq (.seq (.w4 297316862701930218 52567081891333750 272819636228916470 135042965324891502) (.w4 144473442365411910 372044900067125074 356419139158485242 253683740434695702)) (.seq (.w4 225533970525494859 367257437336045978 282257848445636462 363881056123427930) (.seq (.w4 292247890840194994 52567227917606338 492591946728026 55522354390959386) (.w4 54825577785008174 175011217990556262 354311645729592178 6759))))))))
def a2 : List (Nat × Nat) := [(428,285869540250483613937100860851581483352853644166012933),(2017,529902417483541715763116597411),(1460,7379431786048580476987),(2291,900809544262713441),(1375,4888568322188473908080078805385232),(2544,77078319244923232471769185),(2307,309519165739321869482529759237),(2320,631421962964152604547372245051),(2650,7379431786598336282683),(1447,8600335943619950211088105138241591),(1596,10669141723191940821355522828230700),(251,35727059346534469213327909499575967789),(1938,594271671162178345524353515565),(1689,98740317966885537180025339118672364724347499131471630929785651205)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 354170298425743973 369095417121151486 356419139158478510 253690706704802766) (.w4 137150157939579495 225118247785533394 128848462933727806 86203857019014122)) (.seq (.w4 47503023498529178 373029087610343230 237779966210673010 354170298425747286) (.w4 369095417121151486 35686506479066154 357798516113081694 70159787668215810))) (.seq (.seq (.w4 110698291765906414 145172216096005643 20063349322224318 138981312999654382) (.w4 21181320624807786 45950804980727810 175015912298186018 164456726719303422)) (.seq (.w4 373029087354229478 322501623285357158 144473442365409650 372044900067125074) (.w4 288910254678550778 145175055129451373 64105928370757662 335875537173415698)))) (.seq (.seq (.seq (.w4 288867833094932202 169664202773432690 354310748118782830 234127620298839890) (.w4 253690586658706294 54683770701162850 64811556055655374 309420982434075326)) (.seq (.w4 138979745105379742 175295686660919066 137300297239046478 246898354605721106) (.w4 294213860571023434 145181476029793854 354310748048530954 372044900067120978))) (.seq (.seq (.w4 137300296939546874 110701418535789518 253683731891559014 193588741568571218) (.w4 64111541849493194 294211721677309358 145172216312038974 135042961026781902)) (.seq (.w4 369095417121151486 372747273360707594 138979745293608850 251191074495994730) (.seq (.w4 141801835231776597 253686858514507714 246966364339113790 202736404292774149) (.w4 133349494135525266 367258811665949242 107319874818084718 169522284344712714)))))) (.seq (.seq (.seq (.seq (.w4 162627126492336838 372749648477753878 373029087437849926 52143241804582698) (.w4 135041758590735382 133210002300669962 52424725197689966 502028033396566)) (.seq (.w4 643177921709526 356422712493802970 289991057345676654 175295686587652970) (.w4 322511308475410682 134481886842297386 277043762649302702 323072351400169502))) (.seq (.seq (.w4 633333790082926 52426322926567434 289998431696913746 136034166527695722) (.w4 164457100392995882 372044900067119686 322510831918065914 106892263546857835)) (.seq (.w4 142499741443893026 46797008151056214 51589736500892782 354311645730506042) (.w4 234127620298839890 356419139155071862 372041047563767614 373029143335997418)))) (.seq (.seq (.seq (.w4 84382884328479786 322787337335671146 44125529901959950 297309660170621614) (.w4 99431050597041622 169379510928609058 132228065198543574 92257613689455942)) (.seq (.w4 144473442365417826 322508409255044946 175295686577951298 372044891422271738) (.w4 373029143335997418 93946634035371050 140215640323330770 38633623949351094))) (.seq (.seq (.w4 70160178506438022 352482560935007262 354311821823254406 234127620298839890) (.w4 372754501807313782 143350973935322438 253690706706503378 289297012084611255)) (.seq (.w4 292945500770996114 175151955436701470 322510831918059262 141796062631759598) (.seq (.w4 210061514157787918 175295686754504714 205551476510894414 48351069276016670) (.w4 143347924473548654 210061514085701330 175295686754504714 322507696588532046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 270572194806212970 48344789815861446 354310748118782830 234127620298839890) (.w4 372754501807313782 137300348566963526 270572194986433578 144473442365411070)) (.seq (.w4 372044900067125074 47510277777074426 46796376681389579 247072462787252166) (.w4 15834404154581598 311110467949368342 295197923481159022 169522546083175946))) (.seq (.seq (.w4 175011218013754054 132227889104884594 130404667103979874 354170298425747286) (.w4 369095417121151486 253683512834592702 15877993822232710 175153145336504517)) (.seq (.w4 369095417121151486 236372959561745398 140249122972965314 133208477381104266) (.w4 254953066406157410 11330800231843614 247068996846682114 135602062844302358)))) (.seq (.seq (.seq (.w4 173182657161794258 164456718103679858 356419138969866822 144473442365410938) (.w4 372044900067125074 35681010167523578 141793502990110698 322504144399443906)) (.seq (.w4 10775971170327594 46233667231875074 35686400308748334 358110866572509634) (.w4 164457096171293450 369095417121151486 313038394242830142 45950800685498674))) (.seq (.seq (.w4 272820710220956962 164457100392997902 369095417121151486 48351069021212690) (.w4 31745857038689230 164597455683127058 107177173353467710 142499384961468362)) (.seq (.w4 134475754810053874 141375087066416006 51439880757124950 351845922572074) (.seq (.w4 54396450188886030 296894577456776746 164457096093045454 99435453244319634) (.w4 141795817989539166 210061514297649090 175295686754504714 31779230018513230)))))) (.seq (.seq (.seq (.seq (.w4 364028626980116681 352620090001395098 87611768773478350 35543008476205034) (.w4 169664211330728910 322504144351073082 141795817755971266 210061514297649090)) (.seq (.w4 175295686754504714 130154734378887502 224693977902154061 337284978031005374) (.w4 87611223320890098 143344170786559218 31740441946300966 132937486427949614))) (.seq (.seq (.w4 169804957441528522 210061514102084110 175295686754504714 372750979931384142) (.w4 281831155460836106 243415577254888518 326585716244289458 203298555547555486)) (.seq (.w4 107877919886612734 73397321127103218 87611764478511050 91693564099761394) (.seq (.w4 169101265704652734 172901186480575182 99442419378097918 354317555608258922) (.w4 234127620298839890 253690586658706294 60448302995319138 49189098711875930))))) (.seq (.seq (.seq (.w4 20056288396382910 55529896560105062 162626288942391730 133493697598919190) (.w4 175012412159100438 255341946518307418 35396674598405494 293517092470727250)) (.seq (.w4 58196920725341278 137430803820512750 222576352866664450 283939297991656730) (.w4 272823995870939922 84800553750307854 99435453230419822 136033659800463722))) (.seq (.seq (.w4 164455876327445358 144473442365412070 372044900067125074 47510277777074426) (.w4 289848880933545875 13730299911274838 164456722424337262 135610940458443727)) (.seq (.w4 54680730006522570 275077577949774238 70714508384730 363879351107919902) (.seq (.w4 138979358825451410 144752928528211466 145032079905457510 175012351860615258) (.w4 45323122 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2010,10466421591448929829895141452914693),(1377,1084509830731452823539162873910),(2199,6014201571313008877597),(2532,109962102571105),(2291,386275074767925762341543845893),(345,31832557683723436481006111877570070457106410274393148760055069603389035047106224754622469)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162767868243412325 354311821850776086 234127620298839890 253690586658706294) (.w4 356421887634647394 339961226831564498 23715415823290334 32867295443747726)) (.seq (.w4 338966255953183310 62567307728584706 289290329109497198 68477796810564190) (.w4 175153145211327174 356421887742120462 92257592007790290 354317731704799754))) (.seq (.seq (.w4 234127620298839890 135048995641561974 68505456604424526 203156834557562217) (.w4 71004337169960310 132093216049794018 303650191516575662 364584704896344614)) (.seq (.w4 84374213905681694 47502937567465362 48628876335189830 210061514036416298) (.w4 369095417121151486 253683731891555402 61432266991970130 13730750854530338)))) (.seq (.seq (.seq (.w4 164457095966695974 369095417121151486 338973132098152367 125752882309306666) (.w4 145032131656223946 357407093298112442 110692124216984950 136028067610170166)) (.seq (.w4 354310748118782830 234127620298839890 253690586658706294 356421887634647394) (.w4 68505456493268802 245526957416065301 133493706194102422 126736416873320470))) (.seq (.seq (.w4 363738179771243526 78330757011280926 173182639985469534 71572741701305670) (.w4 18372016944516250 175156748579832494 68754689359024070 210061514297649042)) (.seq (.w4 144478295511734782 138989623622707026 48626891863171538 297454781839285290) (.seq (.w4 53981921647468802 70379524392394 56092833398325846 145034223364018118) (.w4 68473205522768338 175153145211192678 354311650051952382 234127620298839890)))))) (.seq (.seq (.seq (.seq (.w4 253690586658706294 211987327152105826 71568111753303898 110693640546355562) (.w4 29207059929402523 23723099519789366 136868017287005854 492583356927942)) (.seq (.w4 84381300637114606 46374404762839142 289853137359540902 307592688152813814) (.w4 205555990517973958 164455876327445358 49051088591458886 110692850005643286))) (.seq (.seq (.w4 68050993099378542 48629232548384794 372744687792492358 175295686620292950) (.w4 354170298573859150 121678447690488874 107456338747525062 135749778600331838)) (.seq (.w4 210754648909479942 6826844264667466 117589871749041678 96477685142458322) (.w4 335592606249062118 212024284070618918 143344179501537242 110693498612029138)))) (.seq (.seq (.seq (.w4 145034399234067006 67767160143286294 162485551372636190 354311821850776082) (.w4 234127620298839890 253690586658706294 356421887634647394 243131284989707623)) (.seq (.w4 357132485733984238 109432981543652162 113648874181432070 107175190235780538) (.w4 73400967532578890 70019041563576278 87611764495288778 110697428487968122))) (.seq (.seq (.w4 169382727796461586 170226113313575638 71716627449840966 372744721952344622) (.w4 354170298425747286 369095417121151486 66648212754504746 9359861198291182)) (.seq (.w4 6830009598155082 84798432075252786 106755301363617482 225115817005091798) (.seq (.w4 70160522116140006 322784107585669062 255512528744163434 145034403757493058) (.w4 68048673775751198 141795207889226826 47509779452724582 170228402734442850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 172901182185082890 135042965400004434 234121834994930186 210097149640643446) (.w4 232150840105177125 9363185707975986 140396410098745566 143485934644039398)) (.seq (.w4 173884420400159078 134761112381362698 107463880774060590 215972226534018590) (.w4 352198213962562 45950792103298338 173045548889612334 234121830709663570))) (.seq (.seq (.w4 372044891602883446 102386808527428655 169240860796060002 372041051683753726) (.w4 210055887674081670 33715627838515026 6834837034435350 30892117276820786)) (.seq (.w4 138284978522230742 372750644659424202 169382732064555398 162908610052297434) (.w4 369095417121151486 354170135144501986 60282205878424286 145738009319768758)))) (.seq (.seq (.seq (.w4 134626782929161078 28219663884557358 633720339366126 45952209435033602) (.w4 355718140289025314 73403407077279754 70582163330632294 88174181855987658)) (.seq (.w4 87334515766004158 169664211366646474 234121830711366458 44969796139029366) (.w4 215965921541826894 169944848758017854 268001573364897618 143061153772672322))) (.seq (.seq (.w4 354169048490512430 136592142845809522 296887426175534334 353886020632578) (.w4 234121830818317602 372044891602883446 65940661067221871 354170336948198962)) (.seq (.w4 44969795990917854 168720417957807658 142219610705305197 13727052729224038) (.seq (.w4 66923817612281206 26530380261294454 46374413310296074 175017875331555374) (.w4 372044900067119682 134762555497195770 103376131657797362 268316122544541642)))))) (.seq (.seq (.seq (.seq (.w4 253690131058467506 369089412811657798 134616780049552094 322052096124192110) (.w4 145738009390023350 184580375022603106 70019531455537842 169239971642156366)) (.seq (.w4 164462563585889078 369089412811657798 210055892005098206 102996010891939626) (.w4 322082189855369269 86628303133147830 70159787679622678 216950109017411530))) (.seq (.seq (.w4 135048428523428198 175295686577951298 170086720181577978 372040922836571986) (.w4 266176757489535534 237923993432298262 106760240650460550 123923221931691594)) (.seq (.w4 70019041597655442 274090637453108758 46242493389668726 11331131121802510) (.w4 56083990137339906 175017875216338646 175295686577819390 170086720181577978)))) (.seq (.seq (.seq (.w4 134757517469488978 261736963074622838 89301190045013121 70160904334809150) (.w4 169242136498866118 134761335734997818 263999152225980362 7821695986505633)) (.seq (.w4 70624305284714 85079907058126682 106611905284869926 89301207151086046) (.w4 162627126492336850 369089412811657746 139123120016917758 91698529008291786))) (.seq (.seq (.w4 169951325601470458 354733191374542674 215547278140575782 46232275672966942) (.w4 135609630533813802 106610788573714514 355722057162883338 175015053393995598)) (.seq (.w4 234121830699962894 44969796139029366 372041051652820726 102956454332006790) (.seq (.w4 72413597557787182 354170221121834866 168646683182830302 67210300431729746) (.w4 229760445878567670 229800170316693522 0 0))))))))
def a4 : List (Nat × Nat) := [(2539,6014075449631781937181),(1492,13423108193),(514,5192923327528450565591629919166508),(1198,2341928587247814253282535699453856959048763028190424981520),(731,32071499774349554627909074905001598992),(1625,348491184477383207562733070287497228812385),(1859,5192928284426542440474903508164652),(1632,983827040518234325644790993437390913647096162649030782698518983563453414206840848)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 268325464249016565 261705807098742322 228773071597273478 136024992383044462) (.w4 369089412811657794 134767498888154922 215965921541820078 210055887873183682)) (.seq (.w4 67203514498844683 307159587687432206 309420836404668454 38914016807427530) (.w4 234121830675054982 49048387277624182 354172299843145774 38212239552391502))) (.seq (.seq (.w4 70168107061544698 297314440619952534 173179087940945782 136590923083622650) (.w4 145735372192154878 372050358948139742 24419133486703219 86211601111125986)) (.seq (.w4 138284836608739478 309420213647904526 140395112890434858 136027943056255278) (.w4 234121834996503406 170086720367039350 134767498888154922 354172299843145774)))) (.seq (.seq (.seq (.w4 13730093739714863 216946849167901986 175018386288617246 369089412811657794) (.w4 91694508910773502 141936851731418994 145735372192157510 210055887610777190)) (.seq (.w4 3564375451838290 132084145036395586 58204033205601882 46232279957438578) (.w4 289858231092449966 135604948798873846 86491993586739070 226238186213803974))) (.seq (.seq (.w4 169247582324853170 173182657162056502 234121834996503406 44969796139029366) (.w4 215965921541820078 145456392677952322 145735372192157318 210055887610777190)) (.seq (.w4 46482549121689426 135602621147185170 70022031063975762 87329288790810174) (.seq (.w4 102958563157147650 49048717768199922 72413636210135086 169382848025791298) (.w4 164457096096322262 372044900067119686 139121805533587706 169951325606451194)))))) (.seq (.seq (.seq (.seq (.w4 77345138007185234 255229572007399394 282259287302930846 300126832420789438) (.w4 173041906901131958 170086720149983942 55803910993020158 210055887679069890)) (.seq (.w4 234121834996508498 175012412200391542 326449448942807374 100842789258600998) (.w4 271986515758222094 102949487789016694 277051287147979930 253683473982096946))) (.seq (.seq (.w4 164597511463965550 136596996163836414 141937869784024318 169944960377751458) (.w4 259986868037818194 70165169303914222 282259888557197718 58196920725346210)) (.seq (.w4 55522350053392394 175016127273312794 369089412811657794 44969795953693666) (.w4 169944960396765518 143456060175882066 333763057568653862 70019574140964142)))) (.seq (.seq (.seq (.w4 169101257083397454 372044900067119630 141938947641125114 210055887873183602) (.w4 296887391976465679 72413881193669902 141940347719061362 372044900067125074)) (.seq (.w4 136592142845815034 210477231436697262 103522543978352678 189222577574186966) (.w4 142216943544637258 184439066302030778 98875801612001746 70020291433138126))) (.seq (.seq (.w4 58054856357127482 355982042661522 20619642189451306 169245907211453974) (.w4 354171174560928566 175295686587781998 170086720181577978 91701827451426642)) (.seq (.w4 289567405962592843 143489362213536354 111114392484781074 173182760209818938) (.seq (.w4 234121835006469970 169951781087286134 133495918102123490 20336577824332819) (.w4 296894577188078882 162627508608900114 175295686577820182 52886185369741646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126320518105865017 106757143998175314 126597122549419094 70301641866677650) (.w4 343050645145847754 99859808666850126 103375931055869934 52851267273296410)) (.seq (.w4 173182760211385958 170086720181577554 133493620263425874 355680431299168814) (.w4 58197092674374038 46377247988721906 296894577456776746 175295686577820526))) (.seq (.seq (.w4 136590923083622650 145595030141601022 307205561188422366 103091960419518057) (.w4 282393801235173158 86204999662248958 70020304287762430 307163706849436986)) (.seq (.w4 216949615126840694 169664202773435082 179093945173611322 44969795962737378) (.w4 68750892398612142 145602842474253158 175295686510052830 372044891422271738)))) (.seq (.seq (.seq (.w4 102709592524269394 289291454264706665 145595029890731978 175158612562609630) (.w4 169951780904049150 372040922836571986 301254139720337966 136590755566264662)) (.seq (.w4 99722352546849111 99012218433640394 102393912400480210 300267771672594970) (.w4 175153145352490990 369089412811656958 49049812904906538 20622489546074446))) (.seq (.seq (.w4 300309424259011294 89301598004644317 99856372896303050 173182657162187574) (.w4 170086720369790718 354172299843145674 66922550743703923 38360137540905318)) (.seq (.w4 140394838145572950 175011407036353050 234121834996503410 91694642272998262) (.seq (.w4 145735372209849714 354172299843142218 73513818761550 309839260762309238) (.w4 145595708422427694 164456726719308118 369089412811657798 49049812904906538)))))) (.seq (.seq (.seq (.seq (.w4 20622489534662542 372050358948139742 206956978670969175 140390010541508958) (.w4 134616595206313434 179093635968209610 354170268301069998 273246116834284254)) (.seq (.w4 300549091983697510 98871841607058514 71989370695650070 111115646656776262) (.w4 336020986488096710 355982006617330 54818851859796010 55811577722635790))) (.seq (.seq (.w4 91691103011932046 354171174560928458 175295686587781998 179093640448911694) (.w4 88561863988155106 89301597944092130 343051710297874590 169523585479287154)) (.seq (.w4 179092575114564310 142216604352320226 164595291110582614 234121770570289730) (.w4 210055887887078262 372041253549844306 372606217818513779 44125340923405626)))) (.seq (.seq (.seq (.w4 46092891366039598 66920682155868170 291258244405725042 140388795273514990) (.w4 297870896256589414 135042965326730042 44969795953693666 91700560740945866)) (.seq (.w4 162486393294099014 169951780904049150 49051209057245010 312059292069332530) (.w4 135604789859917218 86489571365037054 205267776462850210 179937000119675230))) (.seq (.seq (.w4 142219400416269026 164595291110582614 234121770570289730 143071011002979190) (.w4 77803455169237726 133771775325966261 132093491136106186 37933037474875554)) (.seq (.w4 134624601122997314 169381761323180310 142216604392558334 164595291110582614) (.seq (.w4 234121770570289730 169951871278846838 342880802002507602 141936392063223754) (.w4 133771775127005054 162632976241070794 369095417121151486 94474974))))))))
def a5 : List (Nat × Nat) := [(1796,42374274293168040382182793701478498349),(651,869284348011880545),(2117,76471679267994863716409441),(720,347130055171966155155866456970247276994577)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91700560488634193 372463457575537475 164456718129238898 89413955281162822) (.w4 90567213186090958 179797632621421566 90610566572216266 334326282590949313)) (.seq (.w4 70027253705281394 184720678706153418 136590923083617082 164602579709005770) (.w4 234121770570289730 169951871278846838 45925809674327890 212874296676386662))) (.seq (.seq (.w4 44969795958283282 90146692850455482 101411825170851102 142224326712036218) (.w4 164595291110582614 234121770570289730 169951871278846838 369196113869739858)) (.seq (.w4 138278827978859734 308008432362914214 212874528601611978 90574776535420866) (.w4 253682417603776170 137293588308104050 330533353870920570 162627186617158190)))) (.seq (.seq (.seq (.w4 369089412811657738 298016079151835470 298057624445326046 252803672357544385) (.w4 141943156832929294 342910921515928066 68051023154580290 142219189926174998)) (.seq (.w4 164595291110582614 234121770570289730 169951871278846838 369197333640451922) (.w4 138278827978859734 90150077448913318 101411825170851102 256073936814673966))) (.seq (.seq (.w4 253683512778624838 129693879845457706 91700560740945866 162486393294099014) (.w4 372050814182300158 298057624445326046 329828210429208045 98588751699315006)) (.seq (.w4 216249702923438254 169241161524252654 175153145176724282 129693879907718114) (.seq (.w4 372050814182300158 139123072703336490 354168687925199270 89128614987633374) (.w4 90152568453400518 140388795120162818 330533353870921318 162627186617158190)))))) (.seq (.seq (.seq (.seq (.w4 369089412811657738 354172299843152206 126885000330191126 355718333373025086) (.w4 342910972768355030 140389813101596330 369089412811656806 330522444651112782)) (.seq (.w4 210055887873182254 70442392317892611 25551243759521730 103235068854338274) (.w4 372325365629259670 162486393294099014 372050814182300158 253683491274821466))) (.seq (.seq (.w4 91700560408022898 216249561254930258 143491780147453347 107457090516752790) (.w4 132093503812995838 145735372395061406 133208485976938498 135042965326728986)) (.seq (.w4 103235060181700394 372325365629259670 164456778192856242 175295686575985166) (.w4 145595030141610234 354172299843150102 25975311523026947 136589763441134094)))) (.seq (.seq (.seq (.w4 129693879845455102 91700560740945866 162486393294099014 372050814182300158) (.w4 169949611917903778 298053415511594834 298021035475017445 175150602737227778)) (.seq (.w4 44976891244517886 26117267789424974 311387389387968174 281941469256683290) (.w4 143491234687288162 355718247518505806 86212373955286530 89159339979508158))) (.seq (.seq (.w4 141936512399903210 169664211332433422 175295686577820178 144328409923529038) (.w4 210055887675787822 48909422480303954 44967390950391810 91694878217021774)) (.seq (.w4 278349977991718738 184016823722381169 72642977012110 48916531533907910) (.seq (.w4 179938039423110926 44970818164691938 144332893833463730 210055887873182254) (.w4 372050814182300158 143492218427705251 778503646551974 140387743016494326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164461159098556282 175295686626059442 298016074863028474 54540108368908978) (.w4 44969796054484574 91694878217021774 283561663144727262 285068161698703061)) (.seq (.w4 140390092140777418 44685499070874994 46373026035860126 135042961138721442) (.w4 234123411404165698 145597091723154294 54540108368912662 44969796054484574))) (.seq (.seq (.w4 91694878217021774 349849020160086750 139122123304536489 87610647893181782) (.w4 336013899577098242 169101257083389294 170086720181310158 216253237653210366)) (.seq (.w4 175295686510055430 169944849010075898 145700584314967890 49189249107037094) (.w4 44689695249207242 283515685346152178 311955318123986966 168397539514589230)))) (.seq (.seq (.seq (.w4 175016161498695182 175295686577819390 278310133548787962 69324566802927402) (.w4 169951325559656454 166001213172848466 353417867891822 308709173257371662)) (.seq (.w4 175015560337760294 234121834969109362 372040923053101942 354168687751792562) (.w4 88567559114789598 350229524069813158 70303991186526838 335307076847470006))) (.seq (.seq (.w4 142219679547983314 56085592334213158 136450400342050346 175012351885120210) (.w4 164597511426610034 69314585415455714 91694878353859762 234123222276056914)) (.seq (.w4 166327880953697142 145596743580715749 268458234492686014 272964643024608518) (.seq (.w4 268040673472355874 169660388855976622 135042965290423002 216253237715866606) (.w4 25407448145661898 86344590239141814 296888371008440398 46091533921615874)))))) (.seq (.seq (.seq (.seq (.w4 44975147325260118 46373017487083442 289850268164883894 86203848632635150) (.w4 91694878176520062 278312465747355474 173183889821078134 369089412811657794)) (.seq (.w4 212690894349341550 49051299057437606 70301104926819702 142219563788863898) (.w4 133771736472158942 216253237743525606 369095417121151486 169951325559656454))) (.seq (.seq (.w4 25412137308100434 48066098185965506 52004291091698798 4292499838010830) (.w4 135041655202054250 369089412811657794 144328409621663530 210055887873182254)) (.seq (.w4 166286765053382314 4331755962313038 141515923516366669 330384271212485590) (.seq (.w4 111116406864545742 335308816473327558 47359447008879950 145594398561207938) (.w4 312086971714043918 6122259260579798 277886967644356610 169236961051616802))))) (.seq (.seq (.seq (.w4 253683474007659206 164597511452299786 179099717647145470 69314585384260322) (.w4 169951325559656454 166286765053384530 186697337467152718 288586663142564498)) (.seq (.w4 74522641190561490 173039299800270922 179093945174528826 177685109917291502) (.w4 325606266063753846 91694878156459978 234123222276056914 311428141256479606))) (.seq (.seq (.w4 24709039229576413 124907542746931959 33294966716827602 356003689991918) (.w4 335177364479739486 48344794259853354 234121830711366458 170086720367039350)) (.seq (.w4 133072369909305130 42151008891372222 311385938849497106 144328409706464510) (.seq (.w4 210055887873182254 70442507064551758 134478808646493498 212508797902894) (.w4 136305818740523010 47813742 0 0))))))))
def a6 : List (Nat × Nat) := [(2436,356560887047617793504768540677),(643,60755643734621116843802664),(921,43525498907179905292836869),(651,106113811751009),(1536,34155733428283679669600261),(2117,2535581008154745378462208687996960),(2189,2821302909298945455755818262142464982878896160),(1181,734148868178182158),(30,6457094599956362960928),(2212,52292056053059401118654496),(341,52292056053035210789068832),(364,448395372855055170078291633876330893459781817475517293909198971988676315697094662)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48063636880039861 139128449725433306 253683474007663250 164597511463965550) (.w4 179099717647145470 69314585384260322 24710783107273654 91694878156459978)) (.seq (.w4 311423287755220818 633995174812977 136032225013474170 44970599105633322) (.w4 52715107112552370 54546322228347486 65910876326273654 345591912940897318))) (.seq (.seq (.w4 74382582432337638 70019174722243142 135605640374854990 51732067432469614) (.w4 139121565164437522 311386024733778810 142225168412910770 169101265704648826)) (.seq (.w4 164597455629390542 179944142577277438 179797332009096162 144328409621663530) (.w4 210055887873182254 166286765053382314 41589174427298126 145743120302407682)))) (.seq (.seq (.seq (.w4 135605640473421306 173179058158638190 234121830674140954 44971093219152758) (.w4 177543139865855922 140385745698624442 169945592039407738 295588981530761042)) (.seq (.w4 295658446977304190 90709630090547825 70159916532307486 143486312651499198) (.w4 134475681620886494 175295686577822762 2895205365000442 4296777627799498))) (.seq (.seq (.w4 361767292392899902 177681854565515282 91694878217015926 44972037926496082) (.w4 204566256924862798 70020995964012946 135603338449725022 51722468269036766)) (.seq (.w4 169237605264195602 253684491911107282 164597511452300146 179944142577277438) (.seq (.w4 44971114508653538 354168687751792562 166286765083661022 70023563199883598) (.w4 135604815918467054 169101257294029402 136590923083616026 91694878217012478)))))) (.seq (.seq (.seq (.seq (.w4 142220968044071430 140385732989091934 354172299843141754 88709245750159694) (.w4 145735806021077478 310821408308005306 134625541625286382 136309387946172982)) (.seq (.w4 169523950511923478 164600234468119246 44969795958544894 132084931127084978) (.w4 187959247257146298 2895205245063114 210055887547338646 53551900816779090))) (.seq (.seq (.w4 297309995053287038 372048992953501146 89022475700906234 89442339776432602) (.w4 25836184723589070 187959247257150042 2885219750842314 166285373322629014)) (.seq (.w4 135042797817893686 91694878279674190 166322937260877650 118863479960308141) (.w4 192038581406337470 169945802304328398 192073667053163490 288583622305718317)))) (.seq (.seq (.seq (.w4 118713834577002498 173040901806687838 234121830711366458 44969796139029366) (.w4 24710783004641202 169951325559656454 58337463822554962 296894577344578854)) (.seq (.w4 24701140903990126 30469668553528543 143486222423622666 230743216094514858) (.w4 74522976213866894 336021179546667450 187959053945079122 169101257092694138))) (.seq (.seq (.w4 136028067610694350 179944142577277438 44970818164691938 71428349131165386) (.w4 362333003858249274 91413317622894334 139119443309172050 15561579321164202)) (.seq (.w4 169943315494670966 57321204019173202 87610849666338594 336013899577098242) (.seq (.w4 169101257083389294 44970818155516622 56086068929824690 136596789974598334) (.w4 132085249166741246 349664430929549710 179088911475742034 133213317698883478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 15561579361145850 354168687751795318 143449475856798430 500219830280102) (.w4 289859085775604874 230180193117085942 192046973772433482 71428615457014462)) (.seq (.w4 135042961030064186 372044900067119682 179516131910691066 330526056716243682) (.w4 140386102178021818 91694878307320214 362374656623710942 96620638737335057))) (.seq (.seq (.w4 255088542464284342 28219629671618842 79205686910050 44124348703380078) (.w4 253683474004120274 162908610026738546 138280069297410630 51722395072528822)) (.seq (.w4 70019531169793342 46522585512879438 141934532523261970 91694878217021498) (.w4 164453127543531346 175018330484840958 169241990317287758 310362788426486498)))) (.seq (.seq (.seq (.w4 36804113965450766 95916951396746194 92400403965217466 132082242528677590) (.w4 74523130837796158 289852995781724102 295619113621587242 169382727796724426)) (.seq (.w4 164456718141035374 179944142577277438 136591219427972066 14286970685949182) (.w4 14992788099507378 25408191166353242 91694878489907138 362370258539849554))) (.seq (.seq (.w4 88597639912163821 135602788478690618 55811264045453358 362332827793294906) (.w4 15551928710270870 169521103029604982 175017875216339670 372044900067119986)) (.seq (.w4 170086720181577978 308852860351125330 91276840645896214 234121830711366454) (.seq (.w4 91694908560970614 136455803441320670 74531853994890162 372150179274100014) (.w4 308572018030739898 210055887873183690 52565467098581550 175295686577954854)))))) (.seq (.seq (.seq (.seq (.w4 308613481500322042 141519741506885249 133773789528657858 162908605757332522) (.w4 210055887628734498 21041845794580306 289568982166734370 369089412811657798)) (.seq (.w4 145559434526397298 281131334566093386 308576879933720098 173045578877042702) (.w4 164597511463965550 145322720441866750 354172299843144238 372044947258937126))) (.seq (.seq (.w4 308605827816032326 260162638232880557 361066469650010094 281131334552849298) (.w4 169523585471285726 175295686577820374 136447793267026170 74525896875774906)) (.seq (.w4 70301104998124846 145738954461482070 308568663485908542 179092592446080966) (.w4 372044741092905670 260199240077742814 213720465328377793 493219299528746)))) (.seq (.seq (.seq (.w4 198791871958548486 142223171537928634 56370507466084398 162627508873791038) (.w4 175295686577820182 169943315495594234 176842068090234706 70020600651393358)) (.seq (.w4 169101557731108174 308608537988240074 143064095824355225 131382888523829230) (.w4 297592543811800902 145736381576453590 169522645106756126 175295686577951446))) (.seq (.seq (.w4 145316943714789626 136455803403962926 176842068089705402 336012890307504462) (.w4 70301105042821830 170085393190685782 354311912087426018 299111430145516098)) (.seq (.w4 224972566968209114 56507821844795002 121254763263893770 169240968261208006) (.seq (.w4 234122157202150086 179516132086846326 91694908384678626 136455803441320670) (.w4 308613481501889466 133773742217170881 20376186144887310 0))))))))
def a7 : List (Nat × Nat) := [(2076,19627844657263103287301),(2455,17539447049488120511974769860100825323434034855948),(2100,160791856884195786282631213),(1335,309519165296523446671947194373),(651,10939670625),(2192,89617647542363),(144,49850187891777160600435037906766479365)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167975335660814913 169949577475067850 493227931670354 164461172128941350) (.w4 175018330484840958 134480546731501902 89722388878272542 70159791936440766)) (.seq (.w4 71426553890408518 184015741475427906 74489888450594 138282783684756762) (.w4 177403566314690122 20340258719863714 51443716131853302 164460600671404042))) (.seq (.seq (.w4 142225662445556590 169239628053808706 308576003504934958 372050814182300158) (.w4 169951325600944838 268845358139381586 253683474154193338 176842068090229318)) (.seq (.w4 164460600671141890 142225662445556590 169239628053808706 308576003504934958) (.w4 372050814182300158 210055887873184454 168541884843597275 46373017465197222)))) (.seq (.seq (.seq (.w4 144331635253387310 145313176993736178 56229074194205230 175295686712041718) (.w4 354171050195888378 268848931623473886 179514357969522502 169943315495588854)) (.seq (.w4 20340731367987026 200484771006485174 143059942534877042 140386024750518254) (.w4 346858567477300126 73963913461041630 107736684152293882 168536833943473526))) (.seq (.seq (.w4 341781392184771138 46236712495808522 296894577223075394 136450417521926722) (.w4 169664202773435082 234121830674142062 145322720625103734 354172299843144238)) (.seq (.w4 139125125548909123 143486235456118214 162767863919741854 8375291454226762) (.seq (.w4 135609415558299650 173040442112417802 175295686577820474 361073380284639482) (.w4 169943315495586358 121952321527424850 98168775792236370 65939617263453946)))))) (.seq (.seq (.seq (.seq (.w4 20341014569620834 88880008137871038 169522383118477342 308571064398320342) (.w4 121388224839618258 79429046569466 353885990094106 288586358343533858)) (.seq (.w4 173182760196442054 369089412811657794 134760180568494958 91694908302895126) (.w4 107736843325870814 65910915138653578 68329191189713598 66929736233848878))) (.seq (.seq (.w4 164460600671404042 175018330484840958 210055887675795790 320252597101897554) (.w4 103941174436499182 143064035761922382 24283451151812590 169247414826638722)) (.seq (.w4 98731422145125418 362753133354223562 45950792371997090 46373017467159042) (.w4 70025707413512238 164457040261614966 175018330484840958 91982967501957454)))) (.seq (.seq (.seq (.w4 354171075704590370 210054423059826778 138275529561515651 204284748829886806) (.w4 162486771427901534 372044900067119634 270890891108886778 230184427952345033)) (.seq (.w4 179938056603242154 86775731932959726 8375295749325314 211323171176450) (.w4 288586358343533854 173182760196442054 369089412811657794 91982967725298542))) (.seq (.seq (.w4 354171075704590370 210054423059826778 143482610525571547 145744327383125962) (.w4 346849041188458390 308572133853825498 362753618685528010 145315178416376226)) (.seq (.w4 296890918188419630 289850272459981462 121247483233111822 164457040296088374) (.seq (.w4 175018330484840958 132788342565480782 106475007493348078 84379092949864058) (.w4 49189249107038254 83671720496533270 11614762061334650 135609415558561802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 173040442112417802 175295686577820474 91983302549252346 169666019522315614) (.w4 139124176317780002 253682031067337982 354169611135682650 82658676252938974)) (.seq (.w4 127863257474341614 103515921057648182 91694908384022338 107736877433687026) (.w4 288586139144621450 173182760196442054 169944801655203670 214241390411454290))) (.seq (.seq (.w4 272120042004876046 308571966246166490 66924380187593462 135609415558561802) (.w4 173040442112417802 175295686577820474 145604285612632314 91694908375243106)) (.seq (.w4 354172299843146446 257905512712019511 75336110119698 46232275672958234) (.w4 70025707413512238 164457040261614966 175018330484840958 169951325603834190)))) (.seq (.seq (.seq (.w4 252698538101806930 98731095565468622 70025707400267722 354311912052952438) (.w4 354170135066385450 88844288152638174 272124689158311666 346851287546398590)) (.seq (.w4 354313604285009962 169664211363367386 133498924574121002 121952321541048410) (.w4 289850268164884334 121247483233111822 234121830709662518 372044891602883446))) (.seq (.seq (.w4 91694908302888622 88780979260953310 140386828155164289 272121485247447786) (.w4 145742364398913406 162485551490470610 179516157666202134 119840267118912066)) (.seq (.w4 107737195521183438 16819532165352842 66922090905142002 135609415558561802) (.seq (.w4 173040442112417802 175295686577820474 132234224218876154 228632493059541558) (.w4 145316634546218838 210055887701084718 134482380679259986 253680484776218606)))))) (.seq (.seq (.seq (.seq (.w4 74073218812662 46232275672958234 70025707413512238 164457040261614966) (.w4 175018330484840958 242846876351146318 210055887628734498 31596421943502674)) (.seq (.w4 100845507965030358 228349824132910830 38073774908578662 179093425508388594) (.w4 107597514322285282 28219277312328010 135609415558299650 173040442112417802))) (.seq (.seq (.w4 175295686577820474 91983302549252346 169666019522315614 75229957944054478) (.w4 16822109259238390 210055887628734498 38112416980739922 132086511558661769)) (.seq (.w4 179093945251732326 132232287184032750 91694908443398090 203059819805479646) (.w4 340659443713903185 85079915585152858 203018111513467666 16822109371827258)))) (.seq (.seq (.seq (.w4 189085258878616926 169382732263790946 135045361913631446 122374100201181922) (.w4 362753172008929226 296889453375064482 493292069126146 46232275672958246)) (.seq (.w4 70025707413512238 164457040261614966 175018330484840958 91694908302895438) (.w4 11656835642233566 355439667348048249 133068796334119534 135042969621696282))) (.seq (.seq (.w4 270856319906843018 362756354634223274 46373017462311330 7108645468831982) (.w4 135609415558430726 173040442112417802 175295686577820474 361073380284639482)) (.seq (.w4 91694908302885194 107736843325870814 238030544114879882 143489400734155810) (.seq (.w4 71428521167757222 142223343051413166 170086720180915518 73961254605365826) (.w4 18093827567986758 252281494 0 0))))))))
def a8 : List (Nat × Nat) := [(2192,10939654241),(630,18337135561097304219745),(82,18336842821622758645824),(1924,568398442946669697167085210454210165657496318167582278908482519962271820868186515272078852101)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 13160370353413649 211323171438602 288586358343533854 173182760196442054) (.w4 369089412811657794 88739021876302702 91972303311277814 354171075704590370)) (.seq (.w4 210054423059826778 145596541704904211 361351720039419630 145742364398913430) (.w4 88735341079109138 135042797817760310 87753898053407302 89863182087948234))) (.seq (.seq (.w4 86775731960875062 91694908330806262 66921953624008530 135609415558561802) (.w4 173040442112417802 234121830709663570 372044891602883446 15552276480428507)) (.seq (.w4 142218382545813835 145317523668405930 273809067867179566 234121774865130674) (.w4 169951781087286134 145704552864749394 230599192893003898 101264975954251758)))) (.seq (.seq (.seq (.w4 256505276251576754 15270470734385010 91835654480662218 140385999299221858) (.w4 10769126143893094 492591952102306 135609415558694178 78041585409140806)) (.seq (.w4 93523074031880698 121247487359649734 169382848010980746 175014808609690326) (.w4 234121830699831818 145322720625103734 354172299843144238 232428097565788635))) (.seq (.seq (.w4 67484783187927210 143486235345356146 225402158094422062 86771699090531322) (.w4 135040903671908522 175295686576378378 372040927291713786 169666019522316850)) (.seq (.w4 133213201806856226 14148401823813466 354166342694800190 253690135536276190) (.seq (.w4 77901766863526299 255231801268443638 67492080371306290 354171062870017394) (.w4 164597511463965550 369095417121151486 233879938185892574 372043671714604893)))))) (.seq (.seq (.seq (.seq (.w4 253690135426043938 354175976190709618 335282704073954014 289852145191554146) (.w4 211121307851162 354595238061606770 138278866668555070 173177945438355878)) (.seq (.w4 175295686577820526 170086720367044942 228632493062431922 145316634546218838) (.w4 210055887701084718 274658040137492306 66361945692380246 9079395570096630))) (.seq (.seq (.w4 361765737440280790 111118932299424418 140388795184121806 372188742721798226) (.w4 341785437955229566 145595734469971914 169101257287080290 175014808606413518)) (.seq (.w4 164597511426610034 145322720441866750 354172299843144238 372049637240021570) (.w4 361767296575375923 288586328135114714 86203857019016906 5840960432834970)))) (.seq (.seq (.seq (.w4 173182760371159054 162627126460093294 45115781886972482 68329547695853514) (.w4 169944964974317226 330522466326222674 372050814182300158 288586358364218315)) (.seq (.w4 330385572568957658 162486715424647174 15555566392906254 91841147691141642) (.w4 372044900067124402 169943315495594234 308824236785997650 372461941338865678))) (.seq (.seq (.w4 86212781919764810 322362857256847302 90434837937197098 91831686048976842) (.w4 135042961176593666 164597511452299786 369095417121151486 210055887628734498)) (.seq (.w4 63932807912695634 276902810138256042 306878095506867334 48344399094947830) (.seq (.w4 360538373388442666 71637941032633 242987652489880106 71430780199046826) (.w4 234121830718182942 179944142760514422 360924095772693486 169943315495586266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 87615496825415506 278172092399454278 265643811069829802 306882253035209862) (.w4 48344399180144630 175014808748625778 164456722424337266 372044900067119686)) (.seq (.w4 360925401404090618 91834009458379226 354172299843145770 111116041986679755) (.w4 136314490362469758 289850800866795966 45959240356531954 306878095506867346))) (.seq (.seq (.w4 48344399094947830 135042961105031994 164597511452430862 369095417121151486) (.w4 134758952019760098 91694908299880466 169944857389107762 192572279675754322)) (.seq (.w4 134484061103523686 140389675687546862 200345894266541994 17526157615239026) (.w4 234121830848594610 133500771603256182 360925401404083886 169943315495586266)))) (.seq (.seq (.seq (.w4 87615496825415506 36663371221010502 145461559525049206 139123454803118890) (.w4 349388921674206846 87618924233955770 164456722430890702 369095417121151486)) (.seq (.w4 360925401404083922 169943315495586266 322400811774191442 268741844181917601) (.w4 320256373308074014 132226944212081706 119840692264700470 164460600671141890))) (.seq (.seq (.w4 175018330484840958 135611610244383918 173046579620683786 145314165039895354) (.w4 91842019595323950 65770255110575954 145456560095299218 361346664726466606)) (.seq (.w4 281415287650061950 143485479514089134 134475741748858922 133498924546598602) (.seq (.w4 67204871619807798 288586358410510354 173182760383743942 91694908299880466) (.w4 210053504166335198 221732442583968078 268181634427454770 200484836520821618)))))) (.seq (.seq (.seq (.seq (.w4 169244940962827990 162486775629288146 179937901978259986 133351577100948462) (.w4 53551170533263398 88746001188585490 70624380129314 288586358343533850)) (.seq (.w4 173182760383743942 369089412811657794 139121187281638254 210055887873189578) (.w4 361347840392923698 134479049093481482 70160315938707370 139121186985019466))) (.seq (.seq (.w4 361765733183989450 73397321307852558 169382848198150086 372043671649718998) (.w4 88746000937324242 354171075704590370 192573907334138418 265786850724751390)) (.seq (.w4 169664211363105206 134760180346326782 70160315939891218 73678804675398038) (.w4 45950792176043982 70025707413512238 91981786594085266 169943315495586354)))) (.seq (.seq (.seq (.w4 173183889821083474 369089412811657794 145568776080266094 134475741887532322) (.w4 162627345535406794 369095417121151486 86344590214367678 145314263788234622)) (.seq (.w4 361345681177774638 210055887873182258 348540468216108387 320252598006392858) (.w4 361345681177777506 633320869921966 135609415852426522 86203857019019274))) (.seq (.seq (.w4 173046579886754202 164457096171295546 369095417121151486 360924095771512530) (.w4 169943315495586266 360962883583551314 143064095832611109 71230091895878)) (.seq (.w4 101691680954713370 77617744964161294 143486312603656202 213571279685617614) (.seq (.w4 74522782925789534 139123291597899850 14988978463385622 169382848234065610) (.w4 164457096096322262 336173566 0 0))))))))
def a9 : List (Nat × Nat) := [(82,5517171968243934548807743801753608),(1412,129969561506633082221633568),(630,273240250671201),(1661,945862963924753445588116152417),(652,95118695727201),(2564,99152497685590371509709289844771411595163423190089529830745915398)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 369095417121155089 133494990397969402 91694908302756406 360967281740157662) (.w4 26811082124763489 143064035765192430 324051105721426166 288584588628528910)) (.seq (.w4 70159774756833726 228208115917719630 234122152832209718 133500771603256182) (.w4 169666019522316854 138279751387648034 140392265458975134 354313217691419014))) (.seq (.seq (.w4 169943319891486738 201578233389979474 219907735199745070 62421128702789114) (.w4 313077649087595046 26530672274900846 492591946728086 289850272502580506)) (.seq (.w4 265505410110267638 83108869272182794 135042961030058806 234121834996503054) (.w4 170092518575641462 132225578411041346 228632493021923894 169380365542167254)))) (.seq (.seq (.seq (.w4 142215676640956106 139119426129303574 253690337534089210 354172299843144242) (.w4 19352553740339675 23292863934177986 45950804980727810 296894577213900066)) (.seq (.w4 99255924490834798 111537111755459574 307592013889736686 81983952825945870) (.w4 324058467324463390 75507936759846990 173182661381916614 369095417121151486))) (.seq (.seq (.w4 170086733074994170 91975983886312002 169666019522315614 133213201806856226) (.w4 216951178377760602 215965921469206422 91838953166546774 228216645848994526)) (.seq (.w4 235667061096880471 143484809378861902 134475754634678230 13726125050763606) (.w4 91977233721524638 145316634522882090 215965921614170670 91838953166546774))))) (.seq (.seq (.seq (.seq (.w4 14607924813834066 221456010726417873 93383054029559782 91977139207866466) (.w4 91694908375243106 360932101668541134 169944870223944746 66888299505588050)) (.seq (.w4 49049074395840522 134624253232743714 288587526430989326 175012351888263922) (.w4 175295686577951298 145602348763130190 91694908375243106 354172299843146446))) (.seq (.seq (.w4 253690337534085902 228355849969114127 310679407986941998 136312128180649986) (.w4 71990032224551922 252696297169816546 162627508744030990 175295686577820178)) (.seq (.w4 132226944430057806 169666019522315614 139124176317780002 253690337534089210) (.w4 210055887873182258 45959634452185502 34269924445847554 14569368867774086)))) (.seq (.seq (.seq (.w4 215966119154484574 91842225925462370 175014808606413518 372044900067119682) (.w4 169943315495594234 140353264132101970 137576446379754562 355157724343636014)) (.seq (.w4 164455876287466046 145316935125242438 67062905989827118 74521541903450126) (.w4 236794219395091830 169106346558557486 120124727101428426 135610802893424590))) (.seq (.seq (.w4 169943319787413702 369089412811663186 170092608586584942 111293454069863394) (.w4 29213459405017133 18370818650481458 150523341698433562 152493675126132962)) (.seq (.w4 151508534183137486 150804868215673054 150101202247946486 149538269473870086) (.seq (.w4 149256811676635414 148975925110182182 148693887492493614 335452547424653630) (.w4 148271700796838218 147990230114832726 111263071441978626 157560417985827166))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158967835820364166 160375253654901166 161360450434440218 181345190961287662) (.w4 236794657627247098 67063610187646926 494718058959242 311110472556160494)) (.seq (.w4 34132979171788530 169523585514152134 173186320769553110 172901349680156442) (.w4 169382538799682062 179515938622869938 175012532261949766 147849750344962402))) (.seq (.seq (.w4 162486921559216226 175293032272042494 369088570937518414 308569741525586634) (.w4 354170268250869698 195098386031514334 70306946219969878 335309202856283510)) (.seq (.w4 169101373078840654 372043671649719090 91694908375634914 280887650865976030) (.w4 252137277043707761 121952321557563898 229898971590759774 492759472086630)))) (.seq (.seq (.seq (.w4 280845796483990822 164456718129238894 369095417121151486 131101349207674818) (.w4 91694908249018410 210055887679071410 15274236479776594 177261257023760650)) (.seq (.w4 112950190528597910 142641690028738054 134475694504869902 296894577453499686) (.w4 162627126497316622 369089412811657794 143484671976612418 210055887575126058))) (.seq (.seq (.w4 34034641597966162 198793048778283841 70538436739662 53840943421259782) (.w4 175153084960932378 369089412811656958 169943319787414082 330523368269354834)) (.seq (.w4 24989379269339470 21041876102224262 75258586006066 52426305847230474) (.seq (.w4 45111267992736218 158827111218090434 157419693383553434 256217367258009970) (.w4 173322935075410234 153478923446718754 152212251690733826 150804833856196826)))))) (.seq (.seq (.seq (.seq (.w4 149538153510015154 148975182080970902 148553330392633478 148412601668145634) (.w4 158404971756982762 114778003941691506 115056227628290158 70303909665245678)) (.seq (.w4 70020291484256254 336020986520086786 291264802885534662 289713400577459570) (.w4 135045361882174266 162627444325028286 159390374707269790 179797619765613126))) (.seq (.seq (.w4 175012532261949766 147849750344962402 162486921559216226 175293032272042494) (.w4 369088570937518414 91835542711767754 210055887873183726 24007107459392690)) (.seq (.w4 147711405127434326 164456718129243314 372044900067119686 308569741525592314) (.w4 210055887628865474 126878549225482066 139123291716527530 245523671815360290)))) (.seq (.seq (.seq (.w4 46373017465193110 142219370201161774 175012351953282926 175295686577819390) (.w4 141943174065891662 34133284203465266 145315964380974766 354172299843144238)) (.seq (.w4 219062039102266103 70302406363780138 38221010933327682 141943173846598154) (.w4 34133284191930930 147708029236088866 164459166245003350 234121835006464878))) (.seq (.seq (.w4 143493133276484470 38251822857529170 59325204547440677 65656050541203234) (.w4 21183034514545474 45950804980727810 112950679933486370 145315457776291598)) (.seq (.w4 164460643623701038 234121835006464878 38362229475054454 145596030748659758) (.seq (.w4 357407097332499402 38214568354975638 354170268250869698 242882228293014238) (.w4 107033005476878217 336020986273139798 242880819427089142 0))))))))
def a10 : List (Nat × Nat) := [(652,11611168865),(242,869296993603657825),(1049,869296993603813473),(271,7121280971599285452847),(1725,57903030001598589845270256412437201354944967356938653525555514301956477427760)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140396551930056561 169237995963357206 179093739046900534 143484671976608482) (.w4 145312498392043150 354172299843144238 264663316182306918 70020291433138126)) (.seq (.w4 173041906943993146 170086720184586950 101544896154898062 139121594988826666) (.w4 141940377829189550 169951325607889458 247454788930967378 289437470400644026))) (.seq (.seq (.w4 65939690205417510 32723508355073866 46233671526842374 135609630533812762) (.w4 49055903162370886 341787611298729878 175153145207526090 175295686577951298)) (.seq (.w4 91694908560976206 143484671976612418 210055887575126058 353709664198928210) (.w4 355716641140975474 38211398599508642 131101478094309950 135042784806899754)))) (.seq (.seq (.seq (.w4 141936555312884046 354172299843144242 355012700547089355 84375253352785798) (.w4 170086539963731654 132223911964903986 91694908339325502 353367457368969950)) (.seq (.w4 214984744846174057 169240830838384494 91842565023666886 132223911964511990) (.w4 169943315495586366 178501103525631826 265368645561689994 107736843063593014))) (.seq (.seq (.w4 132225685989959546 162626288976859850 369095417121151486 210055887628734498) (.w4 92289649604110162 330522083766643033 162627126466775614 175295686577951298)) (.seq (.w4 141943174065891662 354172299843144242 134475123536726591 70168893226422130) (.seq (.w4 372465793931217386 164456718129238842 372044900067119686 308572133853833466) (.w4 91131601867050946 210055887628734498 34131656372594514 14852049545307314)))))) (.seq (.seq (.seq (.seq (.w4 132084274209302770 24990797724584342 175295686732481194 179093945391589710) (.w4 91835542793818850 145734710816870102 91694908303156722 210055887700824778)) (.seq (.w4 353466566787311442 106753480380973250 85077952880774118 131100018013840918) (.w4 139128849169584170 179093421213160250 91130326308426466 8380501379976030))) (.seq (.seq (.w4 135609415558299650 169247260097718118 169943315495588550 210051743025014610) (.w4 234121830673877566 372044891602883446 142640354421670279 277045008090340698)) (.seq (.w4 131382888855179302 99722945250922126 64530180680649066 296894577213767690) (.w4 216957668190523150 102390970262815402 134336748304534046 169101257082602442)))) (.seq (.seq (.seq (.w4 135042965326730042 175295686577951298 91694908560976206 210055887628865474) (.w4 316032276089907026 192322062080738346 34981372742800810 172900447808718762)) (.seq (.w4 141945110878166058 281127168143331334 169943315495586354 236831289522067282) (.w4 142640285682700325 270287396630889334 307863257963503362 119279468883412010))) (.seq (.seq (.w4 169241114199130518 234120933058351822 145322720625103734 91835542649506350) (.w4 169951325506048006 284895968755652434 236798931087730086 265371390085628610)) (.seq (.w4 121388280669211950 73537616226225490 343052934363547590 135042905195352778) (.seq (.w4 145316647361653070 144329096906738222 210055887873180618 37374974234431150) (.w4 164460209808548202 301007644174914118 142226293739034845 169943315495588554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132225673105839954 86210385635354687 336010768545940230 289998431777654230) (.w4 17663188322555718 169237558013657090 164597837881348806 369095417121151486)) (.seq (.w4 91835542784775138 169951325506048006 276628369232861010 70168333745099334) (.w4 355715146507292718 276621202203809094 162908605769126614 369095417121151486))) (.seq (.seq (.w4 142217338750046146 144326730372679126 210055887873180618 286893389402250599) (.w4 145737807427872810 70159774883061770 24851022304971154 140387145738820966)) (.seq (.w4 142639551178549310 100700076045701162 173182760330661614 175295686577951298) (.w4 170086720367044942 144329096906744386 210055887873180618 100137722172903146)))) (.seq (.seq (.seq (.w4 201327363148812246 289990262754316046 209635994621775842 20760048884061870) (.w4 34982094161641974 253684504796530602 162485551490470766 234121834995061262)) (.seq (.w4 91701737561723766 34133245500657602 210055887675133674 339111261537150802) (.w4 144327434656878638 210055887873180618 18648350981528399 135609501691346946))) (.seq (.seq (.w4 140396118039134302 124774132397446210 135042965290421854 372044900067119686) (.w4 308569741525592314 34133245500657602 128715078335670098 179091527300745162)) (.seq (.w4 245944046053823202 95631593765113439 197666753818074626 204284830442000422) (.seq (.w4 307863257941214366 172901186480313042 372044900067119930 91835542793169146) (.w4 169944964659482630 279266611157342034 270286348666733522 129412568045003310)))))) (.seq (.seq (.seq (.seq (.w4 94649712659864398 173891820594726854 202736795213309462 91271072386977718) (.w4 234122097083485914 179099717830382454 141936555312878306 354166931110169138)) (.seq (.w4 265399753983464158 145456177911110305 103798182153225078 204281514600501206) (.w4 17663824211546038 318567506132404794 173041189636867990 234120933061497650))) (.seq (.seq (.w4 179099717830382454 91694908384678898 133634688462430786 141934798670332582) (.w4 354172299843144242 141512083749905247 199222846237245442 140392918294790238)) (.seq (.w4 23864726250523530 135042965321354966 372044900067119686 308569741525592314) (.w4 34133245500657602 73545982989242098 124063847750895690 145596005077682122)))) (.seq (.seq (.seq (.w4 318600899832910558 91276462520866333 70159916721967050 145596005077558974) (.w4 210055887628734498 355689463843333970 86492830956723686 104077518110658454)) (.seq (.w4 169239615280057234 145322810709185334 69039836324497966 91835542951232482) (.w4 169951325506048006 291823628764026706 289571666566515606 41594325423956018))) (.seq (.seq (.w4 23863832581571150 69032805631987658 175015165056067258 234121834996503410) (.w4 308578207117284214 34133245500657602 265402129063028562 145604255508534745)) (.seq (.w4 145743511173137450 281129882641960854 118855538480979298 86485327701019382) (.seq (.w4 24844507090454934 297317575739376294 287878551778035162 265364779883103198) (.w4 169664323032256234 164457096171295450 372044900067119686 265398516972595450))))))))
def a11 : List (Nat × Nat) := [(242,12953346145),(1682,675202305779817583263357807841211799314480),(2138,42205585329074899347499202722098683909),(2575,57430470419782991728091182),(1965,3448272106738934743386370188091397),(1885,33899391119887253262069588608139403309)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144329097021689793 210055887873180618 49049099959836023 134618609572581422) (.w4 303652192815485610 307586065298563318 175014808781259178 175295686577951298)) (.seq (.w4 33153095567223118 91835542873509870 142218017301139462 210055887628734498) (.w4 71770213558098 24844305155825710 86486577802319954 175295686577820526))) (.seq (.seq (.w4 141936555521288526 354166931110169138 361737215831249630 211125590236302) (.w4 291258244405725046 36525825956448150 140389284665033110 226382119342640810)) (.seq (.w4 219060046030900606 142218017505611634 164457100392993482 372044900067119686) (.w4 308569741525592314 265364913044000430 34133245500657602 354172299843145770)))) (.seq (.seq (.seq (.w4 138275052646603819 143068558303626082 92120294794927698 70304455066847554) (.w4 111116299436230726 32018764425398214 63130150491333946 289852888225353486)) (.seq (.w4 45959721603241218 71066701595546 18367352739536874 169244571550286502) (.w4 175011218017030854 164597511426610034 369095417121151486 91694908375634914))) (.seq (.seq (.w4 265364913044005442 34133245500657602 136064377264482130 355717667595819593) (.w4 86205334535473102 91270398048143430 135604910407755066 309561114627870578)) (.seq (.w4 265364913139814206 175012351884595914 372044900067119986 145316647361652986) (.seq (.w4 144329096906738222 210055887873180618 111116041851275823 145603164560107534) (.w4 34977404188037102 142219262812554158 325607546235200166 91700560417718714)))))) (.seq (.seq (.seq (.seq (.w4 91835542658158598 169945982693352002 162627186617161554 175292662985724426) (.w4 354171174747187534 145315453301991675 250731457206360658 215402971811220630)) (.seq (.w4 179515676601035002 143487468035445726 116189605080797226 98873366500673478) (.w4 339532581599382726 14716706860012346 169946116025418718 372075506115875638))) (.seq (.seq (.w4 14013402630917997 180928128135528866 78185993985430558 215402786897595278) (.w4 59327191980157178 145175140942291218 98731215931907854 118152662783166410)) (.seq (.w4 302660386184826506 72398309101458 34410481388556242 308010077212050398) (.seq (.w4 180923571284550418 25266500493710354 143346172185481738 372043959386311822) (.w4 354170899833360142 329088833100257258 172900001021627714 369090636761861262))))) (.seq (.seq (.seq (.w4 30331800059290763 199395018663333606 197806542186423237 49474237387703454) (.w4 138134800585885055 93105869468667278 68188822827241190 328412073992458258)) (.seq (.w4 138982618747572114 169381671109329874 330522762474623706 173046304742771294) (.w4 128853170101097162 179239424283576270 135611378450109158 162204901188113210))) (.seq (.seq (.w4 49509421952079850 41031014490513141 162200726400470774 167025224536756750) (.w4 17807606599984821 217125761909958 201188661579284482 68189385753698050)) (.seq (.w4 110131510753562322 144471981897488458 369090636989141562 81704349540257142) (.seq (.w4 347555589360129786 351915234275825114 143346313925955314 98879349321960590) (.w4 123078324508888562 335310465538919054 173188287840981734 367540191374184478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 351919185624900726 262128002366641638 111819480059285070 110137317462838358) (.w4 308010669959226058 144471406356009702 173182760241146190 133641508945733458)) (.seq (.w4 162204901292180174 372078873194205754 215409534555203129 315578034007910650) (.w4 297879335862338126 25267557029712754 164174710488237026 206815884591276595))) (.seq (.seq (.w4 37088689915631446 354170298365321778 21014470899601386 276620403387203594) (.w4 144612191117059142 308011649280711326 81138707764416466 138137300438026182)) (.seq (.w4 15133521586359182 133208481565451382 369090636820583126 165165529339203286) (.w4 143352485668523790 354170899660083942 144749978145823659 206820432968361142)))) (.seq (.seq (.seq (.w4 98871918953301034 67626508646418926 250452593423092822 218780551087461350) (.w4 249185363191595158 173181888338662118 162486380406974290 34977404210188814)) (.seq (.w4 25266457577725922 145283877792457906 206815528243369514 125608863412453398) (.w4 315608063308925690 140389267552274382 70020291591078306 143487214759257146))) (.seq (.seq (.w4 169946115947701682 137290487457455018 169664323000936782 369090636989141818) (.w4 330522762473443030 34973912542783823 14004795591294990 296895256045486498)) (.seq (.w4 354171075959526254 162482201596598250 249215926327382542 315605232882877017) (.seq (.w4 164457096211537966 343893184655299679 367398703246157370 328411390915579734) (.w4 369090636783354274 170226366897786582 326838141374238730 3733960815477330)))))) (.seq (.seq (.seq (.seq (.w4 164180886881380554 54685023953716194 347552372355831110 132089775850981250) (.w4 218779786780934294 215399793494660190 25266453061773562 162627126485389822)) (.seq (.w4 143351940309651990 133640332270574506 168119439511884346 134764453892920822) (.w4 162627117767921362 37510734835159574 5560515921352007 354172029102130450))) (.seq (.seq (.w4 162485504390539514 222408927677846030 175433331794183694 366555029991921114) (.w4 169804957380716750 162767868242105146 145033432889889346 215409534365929482)) (.seq (.w4 68193159922690298 5281708406249651 348258945891505626 114212120608319142) (.seq (.w4 347132968662010770 278880844511778994 162482201410998998 287179271086346766) (.w4 162204901188111418 330533345380601866 215409534365929174 367540191336704250))))) (.seq (.seq (.seq (.w4 144477118541145206 119567119209441106 369090636779949230 236089170667939495) (.w4 164175226165077842 6832504052617794 135464048185508698 231590381197921154)) (.seq (.w4 110132051892181318 215409534365929482 126877698893261050 75370910295985386) (.w4 30333144385915238 162486612342021574 164174689055740434 134204458899154770))) (.seq (.seq (.w4 116040398071833659 94649510797315286 103663629221824626 40888335922434014) (.w4 351632616811070622 169101265755901734 164455867735675610 110132554384216806)) (.seq (.w4 145171864191047658 144478248234460838 94195409338836818 70160526425134578) (.seq (.w4 142922082757322262 173182755946697426 197711795186897638 71771323703581) (.w4 30330734812398750 292844552012762870 0 0))))))))
def a12 : List (Nat × Nat) := [(2622,1335393),(1780,42041196579995289043037732521233621025),(1471,4503160453989181298683525089902650),(2338,10953127656477198938519278278008995),(1416,8884304533351065347690103872954425),(2500,359221759521283005008341557728627642777066000676806714),(2643,433328282790104548886024921093),(1770,4077167925990022068475823470551045),(1303,3320769750626851987461),(2446,281787034060256963262287671755832570626081),(2040,433328282790257671273355517957),(1361,1427420569109647181895228319072925353406242821),(1981,283142015219608945170822315336148055228421),(1580,1416251140697834297770506510958584993633411077),(2214,29080168797110737708068864734188011525),(2469,42041034320718459829674340943223332897),(2473,77078355985281845868912797),(2173,345753970408550486153432339957242795245573),(1593,862822382661472777741035169421674170710197455159425502784889324568581),(1404,2832532235882280544620000554378084052183351350),(2080,2832368885889201543910007013603251037147488261)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 292841609841942657 94649712886093561 103663629221824626 144898180074378738) (.w4 144472226720977606 164174710555879250 325880607163451507 336012890280757854)) (.seq (.w4 122096615284614290 305896961837960834 169101257084307346 369090636817437390) (.w4 170222763236724470 34414664682509286 140255530882892842 311664231096723662))) (.seq (.seq (.w4 162204901188118166 144475795812585450 330533345380607826 289815995552173782) (.w4 12878882614354862 119425806945559946 76079223439691402 140255530882892842)) (.seq (.w4 34414557315803342 110137691350041566 169664215661615178 215404011046114094) (.w4 162204901007894778 143351940309652034 249180733479915546 347590490244852046)))) (.seq (.seq (.seq (.w4 250587201954848645 135047144337777782 170230756181616278 372047154841456618) (.w4 330522762473580370 164456765374009866 221732439168952655 53273234683791242)) (.seq (.w4 218856778433018 201187609127747586 369090636794109698 164597464207527634) (.w4 175017875207950346 300518246574920562 279295248860514194 173041172225794134))) (.seq (.seq (.w4 175012089887265338 279329741648892786 262837651266934169 93523447660218538) (.w4 117025362674256886 129555324212677874 169382727709040386 369090636820583130)) (.seq (.w4 14711308937401062 180786943860608854 135610820138570774 25263390759261278) (.seq (.w4 354170899660088498 28219900357287683 210195491392652026 70019046109030354) (.w4 134339217700621550 291265403186811622 145172422457885714 110412758065942546)))))) (.seq (.seq (.seq (.seq (.w4 164457036045159642 183456661320962630 369090636764742574 257384490267906058) (.w4 132786681466265801 142925256881406714 221736021137360930 354170298355224530)) (.seq (.w4 221770668641552714 257345264273661697 175152827374178834 138988292070117066) (.w4 180923558460457378 144613367901267274 330522762695607214 257384490267906058))) (.seq (.seq (.w4 340522043280659865 75368311662381226 221734054010620918 245660835823291646) (.w4 145039269751753794 113228826436115602 135604811439220042 14707495188234670)) (.seq (.w4 175157444483157706 173182639985594382 330522762692859882 33148701623652882) (.w4 164174689108961614 20764497359382354 194437977979289602 145171838135371650)))) (.seq (.seq (.seq (.w4 67066436318466558 194465036289507342 261570640316141421 329963321689841450) (.w4 492939878143382 330522762473579146 179233312788120494 116190060389665850)) (.seq (.w4 173041713649354694 354170899660083914 130262580771593483 369090636761861294) (.w4 173046304742771942 70302307593032394 179234386495736918 67626383169393466))) (.seq (.seq (.w4 72398422478878 273956132067282242 133493787945796622 110131205966987982) (.w4 178390206410201066 261565976097261298 170227277274747878 164462563581300746)) (.seq (.w4 314759548705024334 502556313059442 67061578576889102 67633500759326722) (.seq (.w4 133077364925989906 178394995013264498 173185461781337034 162491517060452054) (.w4 372040562085270030 110132554404664038 354170899660083734 293903043672217578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 36664012007608982 164456765357757846 321382899251909190 74399582979354) (.w4 273956132067284842 329963321689834510 261564760414426518 164461841897426642)) (.seq (.w4 110131205817706830 354170899660083734 197357126660462570 18931097052710474) (.w4 354171170379076246 41413740094493186 327989633587938470 258330117628694450))) (.seq (.seq (.w4 125612140514318634 291680590018318050 342626396904557662 135602479152833850) (.w4 71195555595854 273956132067282550 114212120505680910 173182760211522722)) (.seq (.w4 25266453061766870 33147778207261874 179233312600172878 354170298381831226) (.w4 261564687638665194 173573410060570650 36664012007609846 127972019867684894)))) (.seq (.seq (.seq (.w4 125612140497148202 111113065313275870 62558125271352210 71358787030798) (.w4 273956132067282550 119565397808186382 211603008085101742 173041168140275402)) (.seq (.w4 25266453060719418 33147778205426866 179233312600172878 164174689102138426) (.w4 261607070232815442 41447454518346917 138137978755290906 116180942279609570))) (.seq (.seq (.w4 313362250647931990 134761430218642122 144470392775578342 328422192829507410) (.w4 66648066816315962 305190508660327582 304738305343947622 138987553577440122)) (.seq (.w4 304244275875227474 205687841502470377 116323565017831990 304206664747915590) (.seq (.w4 208084514931412822 114212425423065666 328419439685469198 164174689052984238) (.w4 135048883829286738 208125647659667262 205687841502470377 116323565017831990)))))) (.seq (.seq (.seq (.seq (.w4 164181088559372614 113085932831183426 369090636765662818 79590479300827007) (.w4 208224977676994502 138143158706704162 304207192980916582 33147816809926102)) (.seq (.w4 144470482930830394 215402211414452050 304244275662104826 268175934796923133) (.w4 279156967961729858 203861363715153678 70301916879463550 93382735983480334))) (.seq (.seq (.w4 313362250647931990 278877683417948614 114212120505689206 173041906751710370) (.w4 134761430215627470 162491517060452050 170233345942688274 162907003750125310)) (.seq (.w4 144475014098784062 369090636989141562 41024980041766683 134764655641436478) (.seq (.w4 36663127489184462 93664593222345159 144897265234943758 134194120807221342) (.w4 222014648580378578 20759640712093114 169379648426147842 134767408852570842))))) (.seq (.seq (.seq (.w4 164174710459401134 130959877406360355 138144339599632026 15133521346366642) (.w4 304208146280293494 261564812042768414 144472003347156026 133641508945733458)) (.seq (.w4 372044560854483662 55811092394185275 219767246814384162 179656882460104682) (.w4 135609376926010598 145742557788050230 175012085768983262 284400302898615154))) (.seq (.seq (.w4 5423815862583441 299421053027950554 145602425791774734 145734788076871570) (.w4 164597511452299786 139123072596644722 315885720093524386 330522762379995282)) (.seq (.w4 145284951739798238 333347321957130698 288584356727037842 14007518421913494) (.seq (.w4 365434528739557794 372040562085008094 215409534374318902 372084821593630970) (.w4 20765065217122477 133491610142573118 70583480884233186 251370998))))))))
def a13 : List (Nat × Nat) := [(2080,42205565031806386786630309216761667589),(2336,631422266597807799224054866080),(1381,42207045751698044358442840169724092421),(200,23204159809148677692192940999228913478348034121733),(2643,6457094591706804101125),(1166,188580206496655019010787244634738474797284109261570052),(1917,11257965443623967427465352054382767)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 338413712739863645 164174714931711606 173037315596947314 170092518429758266) (.w4 234122157128879866 169944960673059702 113937688386185042 119281723889100414)) (.seq (.w4 145322720479219318 217762782557835998 369090636765930662 330140153944281822) (.w4 70650190831989 330109659640440550 130256185662181234 215409534370648098))) (.seq (.seq (.w4 134902068785129722 365424972429728290 57350533001156707 68892673748312286) (.w4 143488571801928966 354170332622431634 178952902640340690 2751564518855534)) (.seq (.w4 365436242423912958 14013478948414642 369090636989137314 293338813600436958) (.w4 139119009705299734 219629331329384602 136448635080606982 133641053612221658)))) (.seq (.seq (.seq (.w4 175295725246026462 129553048112005198 70441365715625478 173188743173579782) (.w4 20199989551997959 5419026860547802 10063158047866882 307023076732768150)) (.seq (.w4 137299321955222446 369094871654671762 134902068785123026 175295686427220514) (.w4 338448562193508686 17105662915059373 41594015944213658 134756177327489614))) (.seq (.seq (.w4 136310129782132434 295480919014581706 301962995071913878 17099606994650622) (.w4 176701304801922698 323907490769867682 369090636820583114 33144252105032398)) (.seq (.w4 139129334623831058 134906969321841174 372050702513150462 41422394558981970) (.seq (.w4 20908706142431514 493408020660686 5559309031243782 25266491907965082) (.w4 18798541645353842 372050702513150462 338407738223166382 145286661136782046)))))) (.seq (.seq (.seq (.seq (.w4 296050766547850810 133500771457378130 16301516322837214 53981749631197065) (.w4 20762917733474510 136306394237181962 173042400738741478 133500771457372986)) (.seq (.w4 57180264355014802 68196978936847914 185426075504018994 1196438341092974) (.w4 70442825936207878 14003841931089918 139122467152400074 18789466446169106))) (.seq (.seq (.w4 134897653878953962 175295686427220514 145743756262975822 340419608402929042) (.w4 309982798515732637 138245994096165582 12317113692520666 330947723797922858)) (.seq (.w4 215402782630028486 179656882241874170 354170268293205754 9792226065617630) (.w4 21321748824268782 354171054163172778 126877857607290578 104081482413051258)))) (.seq (.seq (.seq (.w4 357547873523535550 219765833975398678 323907490675626906 169659211875681442) (.w4 175011183519535834 145745023156027470 145315453327582610 137299807473571838)) (.seq (.w4 365430238115598038 215409534371308722 100708321420617978 278451261881788095) (.w4 20900013275286906 25266453140930566 175295725425859070 169951325607897234))) (.seq (.seq (.w4 330526181460088930 135609625099865814 13024043796208210 272260178243686214) (.w4 70161698882913322 132936666282140862 134902343983241194 143486059254589586)) (.seq (.w4 237042942117619538 135744827352484150 70298738465374522 70020291334048998) (.seq (.w4 278035715392602718 145320293748379274 71749624733902 190914648830715978) (.w4 219762170187424378 215409534374318902 169941288260020474 134902365280998382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234116895850173298 338414442979464054 330526181460088930 6834037275725526) (.w4 31173381721236134 145456512901384074 254245998788548698 282815837700950606)) (.seq (.w4 81137359023181326 78468586585786310 237076519066209758 169240349581052262) (.w4 169664211363369782 25266453060719322 113368236774070818 37510601882015722))) (.seq (.seq (.w4 200589566278176814 45248805733992294 130960220927103014 114919493004365638) (.w4 70159882145958378 331236328339604866 34414561786269654 219627557295162334)) (.seq (.w4 169241019804880878 133641508945728198 179656865103680506 2751564481369078) (.w4 365436242423912958 169950844573656242 37514848504227666 134199438013536355)))) (.seq (.seq (.seq (.w4 169382740562220634 5248616591206226 39759274644149770 169521231934686315) (.w4 30651075077673678 15974561928650285 15133499832078262 143068657054188678)) (.seq (.w4 27515057481778206 137154972382593214 78190251229646806 169804957417409422) (.w4 2749868011228918 234117583161598614 1200342590757410 175153145342263302))) (.seq (.seq (.w4 219482675346869954 365434537363181462 34975329713727822 338407738506022954) (.w4 215409534371308722 262697080427358458 62145477577998338 34977339650278418)) (.seq (.w4 356989475357034370 75756829214206 139119456364865610 67635369330681038) (.seq (.w4 145744056705942498 234123995214456210 365430229469565814 354171170266746618) (.w4 134943421014541006 116607316327468065 119419248704559818 140395946216197770)))))) (.seq (.seq (.seq (.seq (.w4 132092666355060770 20908396883416514 212508847448354 145593097065005058) (.w4 172765482568324254 133500771457372986 174730919864369870 235388609934988170)) (.seq (.w4 174452008985760618 351321623919923210 350932477203646410 110271818704692122) (.w4 20201810447896610 179235631848296150 72977548372935198 144472355649555634))) (.seq (.seq (.w4 369090636737488722 143490899682698999 81278633485080510 116323092571424722) (.w4 169104529846642514 228955972934371666 320674565723590689 775845253027714)) (.seq (.w4 114351771563524706 333909992732824330 45960885539639054 174585625412703022) (.seq (.w4 211041200504902502 144472355649557478 337605313944692562 285910060933121173) (.w4 145315904300979302 137574891455057538 134767408852576082 351353873625027687))))) (.seq (.seq (.seq (.w4 116323092571424722 354170298392583350 145317437742688003 351361518766198542) (.w4 133212192510645350 249035610581307286 57774601082576214 5418885094769822)) (.seq (.w4 133494780091760642 176138337686061774 235388609934988178 185709569269764970) (.w4 258610604801599822 134907691008332638 296157162768242666 104081679931870990))) (.seq (.seq (.w4 109989051127107314 193305077085309974 132087121550052530 264242668355391382) (.w4 334894360554310978 169664215814836266 133641508945728302 174730597601054418)) (.seq (.w4 174452008976326322 134901291535374882 138249700797654866 140395920653355366) (.seq (.w4 72271116423074774 93662943912463098 171775329525238354 143486312654775898) (.w4 134475681620886482 185709569269769594 276486688095671270 7893238616938))))))))
def a14 : List (Nat × Nat) := [(121,5753690273343809124508874121617078661337391110),(1317,3040660492170126666237293578098761516696392014249236463627),(1535,2292107899386104228701117815595020),(2479,19997410097120347971741),(1560,792320315454636805755404279825),(1430,38733361824316627354993227006821915528241384693808),(282,24848471729006163368652565980205745095727133065222),(2458,23020067055439628008335479703895919750194495840260),(958,7416379337185891459117),(2496,79925026169895596305215848935043915935),(1837,92569876805479635027246718028363616559451250542692716169731907588)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169101257197948937 215409534371173070 372043624551622906 333909918754770682) (.w4 185743585366840162 6830082568818653 134197617021229542 169804948938627222)) (.seq (.w4 165722608181510542 197814628534555226 98167561498988510 134761327136282358) (.w4 143341559364387534 165267733566391214 220750802860971378 14004430336099022))) (.seq (.seq (.w4 34836769726992214 10733659413616618 369928752501030922 79453495511161986) (.w4 84657814769173422 369090636691738478 63411900256127187 220746757081206462)) (.seq (.w4 235383846578095286 345304785950801922 133500316064228662 135038047747638190) (.w4 111114392509680378 138138275240813882 215399789061671270 25267848973592826)))) (.seq (.seq (.seq (.w4 142922082860959955 345299429866018330 138144107719103058 369090636816779622) (.w4 123075361237438198 76353486965115534 173187712284691446 34836769679020010)) (.seq (.w4 25267848973586462 41589961487977567 142919127977623902 180501332898810754) (.w4 169522352921054998 133641508945728214 61715245311430390 141372097739948054))) (.seq (.seq (.w4 96620458371777674 345022374556012262 138136145069808942 144750587788858374) (.w4 348124221363136274 185707490438483922 111819480059283950 335309202856282718)) (.seq (.w4 169382848055550666 25266491752256218 33147782454252262 14013913530696670) (.seq (.w4 215402086906662654 78471669310531834 344776036652092894 290974922592945433) (.w4 113796780115172694 169099491851832338 134485933875858574 332319794951816110)))))) (.seq (.seq (.seq (.seq (.w4 174454280986234142 333091500716920558 333059640844029805 179373225361607414) (.w4 169804957441266438 34833539957986098 183030909774767335 103657345916145630)) (.seq (.w4 206816734999809310 295482409238464062 292392850328591058 169659435243079522) (.w4 369090636764615386 234121186316330578 145172233249428342 95074257243247623))) (.seq (.seq (.w4 116746168325310346 130959838647755618 277886323363745538 180355093479883934) (.w4 126741729818641450 25266491682917870 369090636900142222 14014734158860014)) (.seq (.w4 34836769679020010 235384499519426514 340207421061927798 173182639959248522) (.seq (.w4 281661283072022506 145174917685250962 297456054258959966 44263531645437570) (.w4 5418580132823062 340237046406913754 70160934440865354 175295686643884898))))) (.seq (.seq (.seq (.w4 25266753718653810 169106436700701614 181205037606310714 345168833069518598) (.w4 258615221709252942 5420427011460871 276486859986116686 25267539666734854)) (.seq (.w4 258609251925566642 313355941582244959 290980819647270814 775458800862850) (.w4 169236995109224450 174871661645992758 140636066086326170 313354154875888774))) (.seq (.seq (.w4 45960885539639054 174730919861228234 169104529886090090 140782717744648090) (.w4 126877698981201594 318707887344651498 72166244818950 40184759916110986)) (.seq (.w4 249039050845389950 110137708371054342 176138346380726170 139828018445619766) (.seq (.w4 111398002098638694 25273642912125638 134482562251564210 111429956557276078) (.w4 232156801565134037 70020776773225550 173180337808934862 369090636764615398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137722848791267943 229476727973056350 104082440134528322 139263981815401650) (.w4 174448195231619050 176134815794106119 93667555864318866 369090636780998030)) (.seq (.w4 329125832961985127 176279079479084730 367542670580680379 170233255918111630) (.w4 75367782547820230 60591476920618958 40463254233616134 288445513335112110))) (.seq (.seq (.w4 58900500990204838 369090636664342122 34411378938154734 276483801811063646) (.w4 58939159964881606 116187328896241653 231170887502596038 143625967746485426)) (.seq (.w4 215402177095209674 139375338529958138 137152846484282350 114360425937312182) (.seq (.w4 369090636820450362 104080533299465942 139263741501152239 369090636893594878) (.w4 180924369075671902 333065516256004042 251572291329925230 40465904416525198))))) (.seq (.seq (.seq (.w4 172901169266753966 34833539957981902 235388820283657926 174730915713189082) (.w4 169104529884779370 71771321995022 180924368879060618 335874068326975826)) (.seq (.w4 72981302227046262 215404002452770474 174448177740458234 169104529884910134) (.w4 290978895538493986 292137638897452314 215406403260059397 7815132389812474))) (.seq (.seq (.w4 369090636737481050 70020446129127647 220188050714987578 137572125382747274) (.w4 169240006147644398 369090636764615398 133068358275239662 330804800130585494)) (.seq (.w4 174590190964380510 290978895533121202 40463825346037018 116188582854169487) (.seq (.w4 83954312063161870 72975877588460234 176137349820124218 8796116863616642) (.w4 4714720897990842 290978895413320594 58898641066992826 174730928453917218)))))) (.seq (.seq (.seq (.seq (.w4 174449500710572898 369090636820452042 372049637221535446 34833540073590522) (.w4 58937222839337938 283940023875606985 83957563630488310 143345373478062990)) (.seq (.w4 34835927958488714 369090636784534446 111436798566272762 283940023875606985) (.w4 78187326607919862 133072490096692110 58945087001135442 144890517905278101))) (.seq (.seq (.w4 309978516554842118 193876273490232326 369090636747443434 171352305314631414) (.w4 217335102438315034 80294952734623838 170790158371068286 212309096226950786)) (.seq (.w4 172760547935328134 215402177092588346 175295725208807674 180923558325850126) (.seq (.w4 15976005015996651 131806716024785038 45253697433305518 330527341003473614) (.w4 246228497461054979 20481155128692362 70400961479246 78049294730338694))))) (.seq (.seq (.seq (.w4 70583138272874070 80294299891076326 81279634116120082 181064308577208266) (.w4 173041906790634514 170222763236725562 83953972799278222 2751564699473898)) (.seq (.w4 175295686442165426 58903013647388686 80330038445805422 204423725200643985) (.w4 83390374361237750 70027317975649518 114070124526634958 335873312448121850))) (.seq (.seq (.w4 172901164922508266 258608586017674042 134901123946974918 115583114008139754) (.w4 170930883214380542 215402207104144074 126033845143709946 76497304076489450)) (.seq (.w4 82688478074702074 81279333460019522 78322553376409702 108019323121372330) (.seq (.w4 172901165014787402 83953972800852710 41273750221297642 144890517753758570) (.w4 112558794189508638 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1837,7527059801628148768813),(1319,4422095196011960702110697276039185),(2449,344402645863545148039116108130275427827740),(2361,344402147119058331317611869752068963180558),(1281,116258428139874607945044111811923134281492765866537205339392188419215756238852),(2417,9736183073306738356817323644289096),(902,42040993693994996416801405289286041624),(961,4103616177150678661855127910562991190244171804),(791,76471015185217002104397869),(418,626459624706197567676506955933),(287,223801325967696775748018857110091290880455399870915351189851029516),(896,11264566784763032063963305602460299019833162672133492943407707325657817102),(570,23112291875696190315918819503450157764669688094748),(577,23112381100457881037969588175599155423344751411228),(799,3181653076273191662664580115705462048380192592949942853680)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 309978516553796733 369090636976166790 171352305314631414 137578142759423103) (.w4 20202875590348578 5419026848088646 80018476982403102 78049294802423486)) (.seq (.w4 116463559476709326 237638683023314150 181200751125924890 142499187462968338) (.w4 173041906705828690 133493620297503430 111397173197996750 369090636737482438))) (.seq (.seq (.w4 18798541428693538 372043963709463038 258609376187977706 168119022707379962) (.w4 20199680352650454 5419026860540486 132795035115651102 169239211384575758)) (.seq (.w4 83953972719062738 175295725423106026 180777877478375502 30338593608274974) (.w4 130674764515312802 340239344460957586 171351742611131646 369090636737479374)))) (.seq (.seq (.seq (.w4 144613118886089586 258151589545190578 72286499440482 30330189352215162) (.w4 341225035006674826 107738101499103354 108582453410072526 126176632559176706)) (.seq (.w4 104499820769513438 234119262283303846 169100505500947318 330522762474623794) (.w4 83953311375894862 58903013644638186 80330038445805422 20484363549482661))) (.seq (.seq (.w4 16115075963098662 137150763502075906 70020545077121042 134761314201573102) (.w4 36665605536026322 135039847232770078 231348510236412986 202171285424119809)) (.seq (.w4 42291617398982090 144890169865733278 189788701499395850 83953362935682326) (.seq (.w4 369090636761861886 18795512668980242 231338017648744994 50315690095478609) (.w4 199495967686433187 52284614850978410 164319687315988135 54119240341856518)))))) (.seq (.seq (.seq (.seq (.w4 212448452740558 162346050953222562 135604755539499438 119425321954775058) (.w4 116185099567042342 354171170266095618 114353270338814670 72979442331223058)) (.seq (.w4 369090636761861886 367931778302021610 164738266208208266 42574866204792150) (.w4 211121265509778 42011426884747266 68192610989048994 15133444080209938))) (.seq (.seq (.w4 343895241938114998 145171838346006494 110129311685089706 58903013375676158) (.w4 215409534342465874 25266453060724986 258609251925566642 367643955432721502)) (.seq (.w4 36664196892532722 110129311793877022 215409534414295054 25266453061773562) (.seq (.w4 41420667825750434 142918938780304558 84234576024112982 145177666563808766) (.w4 114356263883712742 133641053604349978 215402095453474550 2753595144644858))))) (.seq (.seq (.seq (.w4 144752503583608846 169237123970047874 369090636764611278 283833319632470434) (.w4 70161183648191929 169099100975466438 109399456318560234 72131310903432154)) (.seq (.w4 116323079686522822 135048862481851846 110412556191869130 133641053636202514) (.w4 143352395642244238 2745762192858623 166423601810342306 351920255400744090))) (.seq (.seq (.w4 68189449958526182 352199994995057354 114360395746318774 144613239028516890) (.w4 143344308269819978 234118343096868738 2046687501549570 169239280149922210)) (.seq (.w4 133641053639873334 372049637221535442 215406618035556090 80329982474135802) (.seq (.w4 70375235201017 136585897810272554 195840353560731947 133490910319943758) (.w4 174871661645992798 229058137253781379 229193544609632250 68190858669133574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 335317333191101526 195985926995256010 61159099492008526 15129286558942830) (.w4 193732752954429130 114356264050695458 333201473424656410 173182760241139498)) (.seq (.w4 134897653659537110 215406618035557094 174448177811761402 276484175484490598) (.w4 330527328118575814 139402279793626651 114352853780437359 250696896740136938))) (.seq (.seq (.w4 270149992041883878 136311247634239114 249035602095574730 20766787679362362) (.w4 134897653659533466 369090636900142222 169104529884646494 127025670134241826)) (.seq (.w4 114352853784107991 104077170212276250 369090636762123990 83952138996061807) (.w4 130962398469492722 41418172791592938 134619717740069746 342632482976106842)))) (.seq (.seq (.seq (.w4 179232681192660478 134760223332962290 138039555456830530 110975055271241017) (.w4 89300657288579014 42014351586433114 298441422650277902 130959838727831970)) (.seq (.w4 25266457392516162 113087766782092466 111404985785588918 169104529884647110) (.w4 71771321995022 136310297458088918 136450490537674234 231585450563669034))) (.seq (.seq (.w4 367539127104899014 72975877588460234 202033116401568826 290975339183410958) (.w4 71771101275322 173041906749348822 133641508945733458 174590178157596370)) (.seq (.w4 235388609934988134 146687524827894634 57913478659252442 296041923083436622) (.seq (.w4 176279075184381650 57531609025937942 173045772365926473 250764180537803286) (.w4 137575364047078549 70020446125889906 294642811843060426 139404710645407830)))))) (.seq (.seq (.seq (.seq (.w4 134761425920135242 174589860241804430 110132245298746214 146765279734860978) (.w4 68196287568618841 173038496640730638 57534099849545322 291256242919250885)) (.seq (.w4 297456363236819986 56930068552680974 15133757758701574 249035610714738378) (.w4 20760048875674938 250723837657547210 333199364561115562 133493586120218602))) (.seq (.seq (.w4 164034544330015438 174873512777028450 169104529739681514 291961953265165567) (.w4 231587602400613606 133633734965534206 169104529886090134 292006367717559362)) (.seq (.w4 133210603576037213 332672299335227370 336862185692142421 83675684836677390) (.seq (.w4 335317410656620118 117029172310379510 126744422735613174 79027426267041262) (.w4 291970070931113930 173182751654744778 174448177813328614 169104529739681514))))) (.seq (.seq (.seq (.w4 215402722497728298 298826824011426042 71771321991462 194995821188284570) (.w4 276485979325146366 164034875042894730 25267539637769110 111401614161290418)) (.seq (.w4 139689969584343275 342633453638722702 179234699884302222 333908811616944422) (.w4 45951337827340046 5418567247921162 176000666870808722 176419447600517994))) (.seq (.seq (.w4 25267664274527070 130959602443691186 258608740821702634 249743102549921450) (.w4 135047084380456322 354176882571421858 369090636781260586 222863285829207238)) (.seq (.w4 70019045901143042 169239061051148334 369090636820320966 123504985489247914) (.seq (.w4 126601361641903538 136591008895929718 369090636781259842 7670580815957278) (.w4 5277657999409518 312833797989540882 0 0))))))))
def a16 : List (Nat × Nat) := [(1640,47501635710086570280652756591292933057185260748830),(1961,10506567979970450522697846021791756),(2617,73611193160206684966091656499855384688),(2578,279798327967631188973991370763),(2122,45362197525967825533108886356904476683),(2016,46953572612434163006995452049926724701325718011916),(1627,42041703652618709736565889745346314268),(1919,5192893608203238300169834140524686),(2074,191583958785054592688962320353850240254538200826331153),(2363,510091748490921139702904234001),(570,626450556397365278668575219757),(2123,42041723860740727840007186181029109805),(1193,952356471771646518553553128638366314434160719342570267930584926395928216638373892),(521,5192841615023856775180083640008847),(608,404099085371452115023065455348176466949542756463280160),(2222,355749035159248466850881532420547200287254502336986910163639717586330952231124996)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132788214998830957 124908951355458602 128432521113046798 138136458373565562) (.w4 169245361942498530 25266491920814902 132085532634588338 180504949484621714)) (.seq (.w4 110412556150182926 369090636900142222 178817344027987706 342346081559316482) (.w4 169101257199783146 118153195580625722 130958472907920358 258608585933917250))) (.seq (.seq (.w4 260614761131874282 109571644500157129 2051579360123006 169244782002110518) (.w4 118159208534840118 110412556150182914 215406618035554538 20450073514944762)) (.seq (.w4 215454906384838 141371384731213582 221602477798397810 118012097108055474) (.w4 70159787694302646 138142376881622258 133500316151522334 136589183762891470)))) (.seq (.seq (.seq (.w4 369090636781259842 45397724104461598 368239644729345298 45714586417833810) (.w4 277192102211424109 180644518569510162 73398721366529026 132091253315150966)) (.seq (.w4 134908236642461522 136588182831434894 369090636781259842 261816034390641950) (.w4 313354154677573062 138136428455595170 277192102198054766 172901285264426258))) (.seq (.seq (.w4 136589183478605650 369090636781259842 330532524935548190 165723445593147431) (.w4 70375508214566 30470931135530146 145175067927839174 73398974834746510)) (.seq (.w4 140254929583941202 372049637221535478 130958683297222394 173040386527529494) (.seq (.w4 110413831848403246 169529568476339382 139789751369142998 139686232847492238) (.w4 290975339453678150 212508847440466 133489673066446850 135048883829280394)))))) (.seq (.seq (.seq (.seq (.w4 276484128238537238 174625375392961222 196127252887575825 227647094654045346) (.w4 140108234858367790 193733216754143078 113083342997754722 338127285524565642)) (.seq (.w4 172760552074579266 169529568476335170 169104529883206358 116184781918081891) (.w4 137855842616936390 133208460091660614 113087848421987018 369090636781259842))) (.seq (.seq (.w4 338550721115426078 295067382250278642 5559132937724122 174592845266747546) (.w4 73399984082722482 172760427520527682 25266457392517938 136588182831441074)) (.seq (.w4 118160385226640450 140493438928231606 46624622128993118 333899878225084438) (.w4 25267539820485974 59321738522041687 183035805941170526 176700347204568106)))) (.seq (.seq (.seq (.w4 100702799194299150 360222732043226990 360078146190643178 42574772050141406) (.w4 52145054121263698 70375187087726 169096257620344998 354171174561583830)) (.seq (.w4 368381146841026294 136589101972655390 345169953943784590 235390594115507054) (.w4 174592918240564086 183592940496267259 180355467307454418 125471338498819938))) (.seq (.seq (.w4 17103966439800834 340234022804327658 132793257134331354 138978310646864826) (.w4 278454178189214238 199500417338380970 20900816299696350 169664206936932398)) (.seq (.w4 25266453266109146 235390594115511890 264239008946000758 7676250428511074) (.seq (.w4 134756520948472346 41729062588448802 145177361743773899 169100200430082138) (.w4 363353088976558058 7107249947355133 323912726240760730 111394493315219606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110412556191869158 369090636764614442 372046695308404306 363318239431432738) (.w4 80296065321475414 134904774869321766 330524231390527886 289534438892965626)) (.seq (.w4 298715321337710026 277887551607341210 234123995346704382 175153153802437006) (.w4 333654171775734626 348118607740607889 178389141122781038 248195596737516490))) (.seq (.seq (.w4 366139745172263814 20900816434176874 42997233342284102 5559132937715754) (.w4 133500316147843226 347102952311164670 223565741780706982 248195596737515498)) (.seq (.w4 11471404869554762 234120933230056138 178246058432987178 50004568142451662) (.w4 135891672239774330 1197542115450426 134767408883105798 14013913624412878)))) (.seq (.seq (.seq (.w4 6966898882321750 39730731500242322 211980284395554 367817445298344546) (.w4 9228070389092306 124768025031547158 142927919649466022 37507668209116810)) (.seq (.w4 167133341722149902 215409534371042170 234120933024671994 264239052039323798) (.w4 111396172380448010 345165873537289978 12887566938745166 138943913258975430))) (.seq (.seq (.w4 9228899157616294 219209871923938318 12877907659527046 167408068429710534) (.w4 80292977242875538 264245167920057438 27138504844584114 37510915395102345)) (.seq (.w4 347094044456715278 18790535740597926 138978482367700538 27091968694621646) (.seq (.w4 234123995490222230 333622337190963026 372050083978348778 330530055338393998) (.w4 41561864942063354 325183886262599682 116180933675388686 325318919922584790)))))) (.seq (.seq (.seq (.seq (.w4 114212425641955306 113087852713420426 369090636761861886 348153603105685902) (.w4 301817219855359881 321242394737449486 52144886826736854 353181615194410)) (.seq (.w4 204703946014654466 138978482675976082 162346050953224958 264239052039328598) (.w4 25273187766436238 73404781523049654 372043667297208554 196121986342560946))) (.seq (.seq (.w4 262970134004436198 74506964509386 283807322232004774 169241023846356414) (.w4 113086645795492662 369090636761861886 212379853197878 227617881204138602)) (.seq (.w4 215402211405139554 47791060198992122 48765554808259938 305335283397887814) (.seq (.w4 68193289865723906 57921501736017794 133208494437502798 309978349081661994) (.w4 262410959306169254 176282141847527722 163894137554539402 333627336639975326))))) (.seq (.seq (.seq (.w4 113085971434899494 215409534370517814 25266453060724986 258609251925566642) (.w4 294075120290139231 70304351983963398 68196429422206242 172901276678033478)) (.seq (.w4 25266453061767994 276484175484490598 179234528136598214 140953918335945906) (.w4 369090636967124310 66641061713252434 144049189675147482 104078561788759994))) (.seq (.seq (.w4 231587735541451286 195839859577791882 133208481682361490 172760444697121590) (.w4 170226070398505778 147003796405558962 264238935864842666 174448577242539186)) (.seq (.w4 369090636784930842 231554330341088438 295904213680982926 5427509369835590) (.seq (.w4 25266457413620966 176279075184382870 174873512771788466 72979442332929202) (.w4 110137171614830502 147039917085495354 0 0))))))))
def a17 : List (Nat × Nat) := [(324,1446831449546422026888989064248765425388648584778006773771),(1240,927851485341138974),(1877,6013967366539259928593),(50,389124629299900329038396873944897168552201048152940550),(2370,39881018545151113701986845297060487172),(2468,3151000168006768534338326556858173506365292433715306258438),(1868,631425892231509946151426326670),(791,76471015185217006063853613),(1044,343042014552076619590832508178515037225005)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 369090636784930897 83215527260921014 83960668626421706 144049077888682158) (.w4 147004410459259870 110129311685089706 174452180753649574 369090636763041818)) (.seq (.w4 111436798533379250 41308323347760293 142782573569580198 144224853757595566) (.w4 304494594866354821 227647085867503618 104078561804226250 263257071997882098))) (.seq (.seq (.w4 311532749349133602 276489015967944002 173041747879990122 172760444696728274) (.w4 133493585937765170 111394789640438478 135039847232769202 258616398605257786)) (.seq (.w4 119422598927257603 133212248559003186 41729926031933674 173037861063950342) (.w4 354171174564467502 34974036928433878 231165754945375410 215402086865504282)))) (.seq (.seq (.seq (.w4 57915234335303930 204569801388916742 237219275194568466 86205124077355890) (.w4 343894189671122914 169382727796725730 215402215712696146 135048832223881466)) (.seq (.w4 189645523474550502 53270906900518506 42582825062270443 53269145795625554) (.w4 31033571812639942 138133907280700158 215119812977561454 54826994885663946))) (.seq (.seq (.w4 367402280855080742 173604066631158670 231165724952823682 133641053546548402) (.w4 330522762473443062 137294614779210062 110131205762909154 231207772748061878)) (.seq (.w4 219630593769677541 34977455620427474 288028114464901030 72273620436250) (.seq (.w4 280702189980295154 34977455620427474 325006827169974182 291402078667088638) (.w4 63262813471975250 217934146128094231 21011722162345814 235384752979378186)))))) (.seq (.seq (.seq (.seq (.w4 168819975407473226 63270394048221842 244365384581982034 112811016143837886) (.w4 215402911576428302 345163090436499706 133500316287573194 34975368266321726)) (.seq (.w4 234121809416332311 354165952016745022 240917929123057362 235394682913751613) (.w4 163793785605134846 189510490699009061 70021897753267502 240876452705805434))) (.seq (.seq (.w4 70538449327722 245382096856612870 259314322133427222 143350875256458130) (.w4 54821652231692274 172760547753265062 137290190961583954 110131205762909154)) (.seq (.w4 328422192829504694 231165441480402514 370460655337546930 25266491629182762) (.seq (.w4 323914473315608146 5842003820877366 330522762692863826 177967980940133655) (.w4 2050312444516862 2076945582460610 205835373570756169 36947643128418270))))) (.seq (.seq (.seq (.w4 321379833724997362 178002018498057150 205835373570756169 36947965241135070) (.w4 12320661308641010 220324698019303314 141375022782283802 121248874802907494)) (.seq (.w4 113223530596207846 114213902914621294 67634956755472406 11752995471302442) (.w4 13303092148765866 110131252946468878 119419880234358762 372043830723678210))) (.seq (.seq (.w4 170227462021915766 330529174860930230 245808737341964495 89161118322599538) (.w4 169237205563672518 119421228668883766 347132500458278934 46373064951531394)) (.seq (.w4 493863267926394 110137618172544278 140254929586560182 372040617981972218) (.seq (.w4 215402847052702898 128855737365670138 7250126208567790 313362250647931990) (.w4 169239550901686030 177964093932376886 347131108959915182 46373064951531394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 111394789371740494 136587130461159802 135048883829279802 140255440687664450) (.w4 231171347276309682 134904774749524966 84663531486218727 135605606185768042)) (.seq (.w4 89162513906606818 347133436803617730 138986836126140318 46374439126630458) (.w4 8796451664364714 119417156881809594 328421462618738474 134908236642455442))) (.seq (.seq (.w4 135041019576128230 215406618032804838 262655739126163706 41738142142890578) (.w4 313317034273345234 115337844296453702 169240834908297542 369090636761862966)) (.seq (.w4 89442468648229191 231590230925577378 31174614368977950 67624563082727330) (.w4 137855142376836994 133208494752208746 263257072018722474 119425265908784418)))) (.seq (.seq (.seq (.w4 264244854481036586 164034875042897586 135040981104136194 169664202773435190) (.w4 215404011046114094 133493620260677882 170226109199745742 144224140691315894)) (.seq (.w4 262687937261273689 294110240340910158 146306817596136069 337848602291933170) (.w4 110975450278602834 70583138272872646 116745317964253130 335880360617512170))) (.seq (.seq (.w4 132087121699868430 332641061939514514 140529751814770550 264244854481036586) (.w4 164034875042897586 173182639982056286 25266453280004074 258610329741501618)) (.seq (.w4 174483701486257122 143344312561371873 130256185585370862 164737647628983362) (.seq (.w4 42856547517540258 633342373856766 21466519276027906 267199156125631070) (.w4 167267834253614378 169664202776711882 369090636989141722 175148871581109970)))))) (.seq (.seq (.seq (.seq (.w4 175295686427220514 919008151572494 133210603397906582 282396236678240410) (.w4 70020188362444150 119281947135512154 169523469550161526 169106436995486422)) (.seq (.w4 335875537308816186 54722962350476354 207379680601639669 138988360904280402) (.w4 72338288220738 52426305831239690 289577941622395486 219631856562807098))) (.seq (.seq (.w4 169660710942345090 215409534374056666 175008134197094650 234123995217985614) (.w4 25266792401802102 258615384960861398 134900282189484894 143313965455845710)) (.seq (.w4 360644094167681934 25273187507968098 235390593984958270 351075057335442859) (.seq (.w4 104924172155692150 134623561742486418 234116895793941598 174448530241819510) (.w4 296086577983852546 362896624011912385 354170306884208150 234122152798791930))))) (.seq (.seq (.seq (.w4 25271568242509422 223742767362939426 223702407667719465 43567441728700786) (.w4 175151203748348090 175295725425859070 330526108291108878 144193449135248406)) (.seq (.w4 267193302201049455 98025801772603607 330666914414663430 64538019203452782) (.w4 52426305698070530 299287106037027422 67631065787076498 354171165971649238))) (.seq (.seq (.w4 2749722158503914 175295686713872362 25263446593835890 211744294077907) (.w4 311561688628273814 54828326623454401 145172387968124838 143350608943580626)) (.seq (.w4 180927230380802590 258616398734501194 235392956186956654 175153153986468350) (.seq (.w4 134901282945044494 330522762452861922 143341705420906863 354176070800972646) (.w4 175008134197084878 310743922 0 0))))))))
def a18 : List (Nat × Nat) := [(791,6457094591710763687981),(378,86404687821273330140754611503777579048),(1642,62568368259657018234118189),(1548,340318592542188044908466427076306157387830),(325,5865379129228773465448227694367591742046322692),(87,117666382662552338897609888592223023412025223519427669269835595790),(46,6510962998612014244255942584664075),(1617,41377110018845943854498355555679281294),(1024,7637740266070406078509),(2089,309512213345803793009884872716),(1239,6457094591707341135917),(309,20280632466976700349760553784805889172608330637316),(1898,239470699160721161607085025642059276390893184836747268),(372,166138941169493546207294322308262492004213311982936068),(2213,5537407337636549596465735414145030),(2139,8043568635692016214061),(2370,222978674275919479950602869284790637512804822382203343649017782276)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 175295725390076413 179373225361608718 138953267830002482 282394144887349782) (.w4 130256185686559958 169243472224914498 170232800608981714 144613118884905038)) (.seq (.w4 107745811088346246 70302307584510990 172901233734257666 19071258201526982) (.w4 360643295303763410 145176983511304222 215409534370653450 258605905924008186))) (.seq (.seq (.w4 175010466269040446 175295686427220514 330527315149138254 179373229656705070) (.w4 172900121451107078 267164127584260098 34984074204488474 17072575695491950)) (.seq (.w4 10062891759896422 143346460102689302 267194551998417830 2753888213470962) (.w4 175153153858017826 34977666212761614 25273733031464030 198486398080717514)))) (.seq (.seq (.seq (.w4 5278920709309270 134756177317528734 260298999357149187 70413889905194) (.w4 2749730567819266 32448974228987111 221002025250919278 110412173913958358)) (.seq (.w4 71638159659026 163189359133663406 169244773412175922 141803106592430058) (.w4 33435961904146766 121252107722391838 70020269979929894 25690954753707954))) (.seq (.seq (.w4 142923899563999974 89020835971540086 134618588132871070 330526069817677802) (.w4 354170298576605118 70020599594848270 118433356161685642 215402894296419646)) (.seq (.w4 179339725749561594 70442405122874182 169099792486565830 358856674686341938) (.seq (.w4 113227658106443885 354170298573854698 239748456857901167 191765052188723846) (.w4 328414384507000942 138982365009874634 215404427535391894 354170298355624186)))))) (.seq (.seq (.seq (.seq (.w4 33435240239400870 170787379594166507 179375446023150586 83389322035927378) (.w4 70019050169634030 94508120451385294 169102751693867654 217655802266849998)) (.seq (.w4 71857751557737618 52996487390791790 95635437767036882 138136741865523882) (.w4 133208481566494574 137440965798727614 494460313077670 61612197201519086))) (.seq (.seq (.w4 122654857935915637 141375228805588790 94931651434972026 134193248963332434) (.w4 142920798735630478 8234257646555026 33434802416460006 215405368252895954)) (.seq (.w4 104638406507047162 45249205055986174 26111217453432846 354170298382094354) (.seq (.w4 36285174700773310 116462928210369349 215403903668652482 134199909342882042) (.w4 199074424998924118 70304790001556682 215402181354523274 354170298297035002))))) (.seq (.seq (.seq (.w4 236194514279272382 73678731853762086 70301057723862254 199077539013662770) (.w4 174586677597245270 171353409126864638 169239894273367942 134761322841051858)) (.seq (.w4 144473674122203070 143352395642251090 305056419523757731 138979341346870462) (.w4 175011260929869474 126877857653821454 138988360975324934 133208481565451382))) (.seq (.seq (.w4 36241185432733346 26107162756449574 144757833359097870 175295686522114590) (.w4 215404002429835306 372043877954693370 164701240459595786 173041790904116326)) (.seq (.w4 137293498305816402 164708051993298102 327853865435992674 137300228215342878) (.seq (.w4 17805158767830119 257765071462277958 239043012820534298 50184148269078702) (.w4 327847981283214534 214561888185159358 90003769271061242 335317350425627734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 246652964645701578 344458067274049046 169664207044027514 137435352303211226) (.w4 140255440720301822 26110259514909858 141804270319634342 114212120590750722)) (.seq (.w4 144478295549086778 351044993460938578 12879011639657870 41597520618522354) (.w4 354166909534936606 68891797587831034 143344312633951987 141804270319634162))) (.seq (.seq (.w4 140248392637812546 354170298332685474 50007506088171498 116885508975465406) (.w4 132791762441800834 142925570347303270 196962121434602698 169667935098051778)) (.seq (.w4 144478295549088474 143345411950585682 63263032211603822 217936361455193914) (.seq (.w4 165019784162771994 144471217513762574 35118283601028946 317156350875242474) (.w4 327566523770277810 277191268791423874 210199326871324622 135605605888369118))))) (.seq (.seq (.seq (.w4 144472304026587734 314345093851972890 206110075329914450 135041900070117466) (.w4 369090636765659878 68895241862844226 141335913792743250 317717626728678262)) (.seq (.w4 133632974765102318 119567760110193838 280141022278230495 12600427000300394) (.w4 94367361546259870 305050651434620758 259313183842833342 12879011611747046))) (.seq (.seq (.w4 133635427229438674 143344312424533950 114210381208948454 344459244062576382) (.w4 110137154319492690 369090636989141002 291432950792392514 31177668049176973)) (.seq (.w4 94227491652834358 70301014779170070 41595841419354590 104220205649821698) (.seq (.w4 68892909796401982 169382740650951398 135041814244561626 329963321705434286) (.w4 215409534347578426 344459244062583034 115618202553059059 112803719102926050)))))) (.seq (.seq (.seq (.seq (.w4 121678014881400786 130256159868521866 328421441067880466 179232552539720878) (.w4 369090636820581278 372043877772371122 294461204723208202 52150728009130926)) (.seq (.w4 211125571880218 41589201306058754 294531430513943471 67635622757867205) (.w4 107745118667899946 131243435339615626 244922420584847338 62135887025604454))) (.seq (.seq (.w4 262268658478813162 144890199920283478 41173933895519890 368666092059698094) (.w4 141797132083989002 135039683936594254 354170298332681190 330532525153523690)) (.seq (.w4 104642752981566506 62145194170951919 294529175535027126 138979341644537269) (.seq (.w4 368662647737493066 215403006184195114 144478385850624250 104642752913942354) (.w4 192186190046662398 245377587214491834 211121265515714 41729947384348674))))) (.seq (.seq (.seq (.w4 112666300716516510 98026686638655446 369090636817437398 198370419828886275) (.w4 70306950418993106 99151959481325366 72983196131988182 209105084996717454)) (.seq (.w4 210198360263953905 234792237523604278 135609918218772462 66785803192047918) (.w4 211439103706734 137154972610396182 37093324028581686 231584608810116662))) (.seq (.seq (.w4 143351656804192110 145172783098171126 369090636761861886 144749303557852870) (.w4 354170298354571578 64388673522339774 231584656167477970 368668785106289382)) (.seq (.w4 372043877954686678 145172783300153354 344043284179159966 15139787847307094) (.seq (.w4 215405793420584054 141803106373150970 104649131011942734 328422178885963518) (.w4 231625295123909810 0 0 0))))))))
def a19 : List (Nat × Nat) := [(2643,788219554651709485),(1024,47135033555588036225289021201353851613125885919238),(1849,882820702615406484323194881759911005581247305221891260427),(2091,1272640142232098699570323996698),(1159,631422265417157614117154218128),(2549,150217150591372092773785760),(1563,4056937534956847162293616565092404),(58,29232876393834847053472694321192388039041782104123),(437,23294979593969693695432339777255914921160964579345),(674,91056580373755721939127804047576367148),(1263,105789200138155115810603086),(743,5172509677843409005511635085303812),(2283,240215150854697775998014064363329246017794125529726980),(2621,190079798676545381618422273950097479986142635507294212),(932,338961284665881495388788954672827548696688),(2092,172884213875371352611581653791358861844494),(2094,1967903875486425881609997529020099036916003696706750488580),(704,41542573834679423907365867228930457654),(1611,5152356036975463003917657217499190),(1645,34397831306183711335728485451736555524)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 12849364598593973 354175766050439170 368698179790638910 142928568302637009) (.w4 98167561496496922 98729596720453322 172338318038861774 179380178948918274)) (.seq (.w4 169664202773173270 141797097750467290 67635171574491470 328412443396476906) (.w4 175295686427218786 145180806184898574 251009658222906270 169383324892204782))) (.seq (.seq (.w4 354170298362172118 210617699553418791 61019371349149330 74524237303830) (.w4 303367462363274590 116323238718547970 71145418226601070 70161295303976854)) (.seq (.w4 271555657480472518 173043225317673470 215403895078458066 141797132073642234) (.w4 354170298388654414 37511885896484738 328412443396476906 175295686427218786)))) (.seq (.seq (.seq (.w4 145180806184898574 295448432851618718 12886738237457982 212479937183552366) (.w4 138978276205467565 354169993380963030 226765897003763586 208786681948477386)) (.seq (.w4 41593187129559938 368666225368825858 174594876645901698 354170298576605118) (.w4 104642752913936190 234116895794074478 330529058905854838 144752091058574115))) (.seq (.seq (.w4 26107729787034726 204703933341568730 138978718607680282 86345337664378246) (.w4 180923566924957670 169529061734025162 134766231988671174 137300228310373094)) (.seq (.w4 144610962728486786 172336230744529334 346428615497656099 117448803544669534) (.seq (.w4 26111225890410514 186837019714064090 316171009003159970 352481143520693018) (.w4 141803106592430058 67635171574491470 231587950265045022 188801838470833955)))))) (.seq (.seq (.seq (.seq (.w4 70301057718228682 337986307603764982 112100980857574378 169382727739968610) (.w4 215404011046114006 170226319469783290 134337993856585738 111572820155111214)) (.seq (.w4 181208361868928329 136869193935428030 30752934550636226 346429483076882454) (.w4 137293828832694994 212972430364638 175153145113027286 61188528937701390))) (.seq (.seq (.w4 141371590912844573 67634450215274186 99998333114093582 107737242484937970) (.w4 144751876259515490 313774236735839962 138978718607671346 37088689915369394)) (.seq (.w4 169381666878859042 330533255154832086 354170298576605118 175010260213237634) (.w4 144613118884909938 295448432851622326 138978718823949366 169380228198764198)))) (.seq (.seq (.seq (.w4 144470646041940694 109398970775578450 267335100516599802 109854635699675562) (.w4 70019054577198998 118441353278196170 141804283270335554 234116895765506382)) (.seq (.w4 330529058905854838 323625856650773522 62141891089203542 67629622475686838) (.w4 137300228273279006 55811912506447587 67628780552914182 90430125502468978))) (.seq (.seq (.w4 72136171792162 143350703525920774 67631430658102050 330532799785144350) (.w4 104677697051365310 98024109587241689 143348053424148334 49329814799067126)) (.seq (.w4 134616539369901838 52152330003882022 144472213832795418 67628557318170450) (.seq (.w4 164597511463968450 303051452652655470 14708139412495438 67635627036315330) (.w4 306069198708740974 113225502056191861 110412934323965806 144470646355466218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109397553436370770 70019054577191986 71854053471881674 354171067187006610) (.w4 118441860203351106 306034787534805895 296885751065282422 11337333023121398)) (.seq (.w4 175015521413038234 164456718129238030 138979341358928454 141803827937745798) (.w4 37515874942420866 227230993739222698 67632817923624258 169664215661612866))) (.seq (.seq (.w4 133635530311668526 14718331285474370 354170298460999534 134624630238449598) (.w4 236091275092623362 132092589049973242 179239261077703670 163188839652069118)) (.seq (.w4 145177464605969726 247913327031819970 173040910301465894 172901276674888402) (.w4 133641508945728314 144478385674855602 277080123660904274 183314631010754793)))) (.seq (.seq (.seq (.w4 70161213608761050 143344312488757738 70383815695902 132088607704547494) (.w4 329969377418486902 173040863120919610 172760444696990418 369090636820583218)) (.seq (.w4 170233346043875030 104643341591318538 330530446180418278 223000704302884251) (.w4 135606207487740406 5140983781461674 296322925711263014 305612836926193678))) (.seq (.seq (.w4 338689179087868782 162492238725975766 104643345709601294 330530446180418278) (.w4 205269421565584795 289852965438557966 177541756814434266 55811379877580458)) (.seq (.w4 144613110361556230 26117612509662934 204676248940513190 188521930963883510) (.seq (.w4 70304137215417682 70020291458697658 62004426677495146 169382848055545614) (.w4 134760223332963030 26110993989046206 135042050470512550 144477084270269414)))))) (.seq (.seq (.seq (.seq (.w4 62041311744960338 204711539482105017 337006144456692602 164597687555789514) (.w4 41593397575615206 164462486119057002 343614818338178982 330526056602739830)) (.seq (.w4 144478295549086854 344881455741249362 335176814920670282 215409456903685278) (.w4 354170298362177786 68901087304946242 210166484150718482 212178045307066))) (.seq (.seq (.w4 89438787795879886 314763767451559498 37085447196184466 136455223550477354) (.w4 169523585509303690 173182755949449942 145175686519262934 354170298332679934)) (.seq (.w4 286895262289172458 162486449128804370 104643285684921754 203551912574396750) (.seq (.w4 290561390472791774 164453157498586978 343896267511009862 328411391106819634) (.w4 298574583913189066 135047672505640330 68901336523939802 369090636917313554))))) (.seq (.seq (.seq (.w4 144478385850617558 164456718129243986 343302374285054534 254665505267844838) (.w4 369094871510754874 164596686934314750 330526950093689410 68900112323118442)) (.seq (.w4 141801474245333010 257454559382677838 64387513902662674 37510593241487882) (.w4 138979341582532926 344321470306133578 298574583703864478 144471110211934186))) (.seq (.seq (.w4 133775949962487634 137438912795576230 141801474245333010 162627186617166158) (.w4 162808176483176970 138981759517271333 134766231844627574 215409534347578426)) (.seq (.w4 267616574625786106 132082238369367082 131529394157722694 41869520902622438) (.seq (.w4 327998279357106118 286897491185045262 215404006747737922 144477118651902202) (.w4 162204901112227666 164597511452299786 90005938222467998 286931314035722150))))))))
def a20 : List (Nat × Nat) := [(2619,221885207262418918664510141990561938259972),(1929,320296855061220440251809967421319578997861657426001951),(1509,699662752583253320374690687689280477978635),(609,10044521483193400902861409269679565317553496145755040305471492),(743,495228912233047405086007369732),(1761,8892253977670493429917),(2441,39881282216475960657463748422518972449),(2121,155351690758988598331785221),(1968,495229214907309745354167615553),(1809,792320013149611101335104913440),(2377,46773404919205301073903459453061880378183123476513),(2038,272255306256007569196063132057751549124652)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 372043877914058433 142922847468298203 351779633568221130 132794558431691262) (.w4 296463542843150998 5700188293505090 212171777411973294 104220141121772086)) (.seq (.w4 140253185829051342 110137154295237958 369090636863050726 162070026260910822) (.w4 133776005799154178 277859266072874930 116010518787072230 206397829658643558))) (.seq (.seq (.w4 299563775118741334 327997562102159042 45950968206001882 633342320248006) (.w4 42292893003612174 119557765559813294 218784704300387502 330533255154834382)) (.seq (.w4 162070026260910822 164456718129238530 141374889516798534 90428253706324478) (.w4 145182073116630722 97463052667953114 181205454277253790 77338228519277586)))) (.seq (.seq (.seq (.w4 70027150462355714 132090978644856590 501624267670822 305612836920427350) (.w4 113227722518106990 250867775127359318 14717089853411182 286897800422035146)) (.seq (.w4 90426583034695602 164456778365472474 169099285718438414 134766232174663658) (.w4 144472226906181566 229618942909327186 229197466062360162 125330283284991518))) (.seq (.seq (.w4 70441413036413974 216667500134598606 87752506278618390 58900831552604602) (.w4 15133521407055650 173040807133127798 170232079057752878 118582597691706510)) (.seq (.w4 354170298327568410 187785989612572606 122515864330115106 70300525134810602) (.seq (.w4 87893248291047366 208363649048971706 170227277283922742 215401296576187534) (.w4 58337463935281402 141379450898154666 208508505399690270 336579787406510114)))))) (.seq (.seq (.seq (.seq (.w4 78885898489367886 136597086326951638 133069376459440870 354170298542786098) (.w4 138982700170810058 194579982281254215 188942734638123854 87611390817274006)) (.seq (.w4 170929504588597190 181204986127126274 169101321549976602 113087766814462670) (.w4 144470225240001834 144900598139922258 369090636737744570 215830686086762171))) (.seq (.seq (.w4 42995854653332738 778099913065290 42301886665129998 79167382006727850) (.w4 30330734839799666 343895443797771294 335880248845338650 170226070398505674)) (.seq (.w4 215401296589686674 286059675052255482 41589201266868230 352196683479193274) (.w4 55805710585629430 169100505504879478 98766670717850418 327144293887972977)))) (.seq (.seq (.seq (.w4 280005876838106270 108720841506621074 72975400757569070 133635427229437806) (.w4 68198121527905422 369090636737744918 71849604005922843 132647309839243042)) (.seq (.w4 141804283270334810 145040790169921870 330522788332374942 107737859953102878) (.w4 208368184521593834 215409534374056646 62987569269418234 42156914347671570))) (.seq (.seq (.w4 134477739068297194 354170298365185166 37510782270642154 12887256686104606) (.w4 193163472272949250 37506826503652274 319827632529906895 43032516476736390)) (.seq (.w4 178108392071832025 189504340346344086 353246033151706 41869404933652502) (.seq (.w4 61749842217862322 31318439997542229 186830263511876446 88320691848677082) (.w4 330522788332375798 145036340578682770 141803827937741726 140246051889817934))))))) (.seq (.seq (.seq (.seq (.seq (.w4 66640468882853918 371905060067547846 217236772339781610 162626194328065910) (.w4 113086851863348954 330522788332375338 208366092925470610 372043877744316442)) (.seq (.w4 354170298332679934 263779122310617066 327007769827544706 174306929202368434) (.w4 70160298810872658 342777498247831238 169382530193227826 118574785106875094))) (.seq (.seq (.w4 68197399863171442 247350377167261726 372043877976707082 215402215686213658) (.w4 9647661875964154 62981943972143626 41875439362834442 33290663282672814)) (.seq (.w4 275680819197576210 93383638002640661 116321670955738898 137158245460806766) (.w4 343058183076251594 143344308111878322 169240890958093978 113087766817739574)))) (.seq (.seq (.seq (.w4 68197399863171442 110132554404663326 354170298460475246 104642748902477758) (.w4 93776813427070954 122093656032873462 34555148775265774 169804948867843210)) (.seq (.w4 369090636764614390 93143841338887466 167412342926022249 5842381912212678) (.w4 70375187088926 93099117748749482 141803827885448398 330522788246130714))) (.seq (.seq (.w4 140246051884304274 66647126106935326 175717001250276510 277186587290571606) (.w4 131941449217021982 61714533334848014 247350377383923602 113086693081549882)) (.seq (.w4 145033600603854826 141803827937741726 330522788332382542 277861447987300242) (.seq (.w4 76250706940442 304070488543012778 37511890070603314 293403993132564562) (.w4 65658129337360417 105915841385013822 70441266913155806 116182896214614874)))))) (.seq (.seq (.seq (.seq (.w4 340241298490985718 67347026380268962 19641935861057194 211129855180846) (.w4 13018627854504594 234117093398091982 133635530308129482 175010260213108470)) (.seq (.w4 2886263283323762 138981029313586354 140253860140227462 144474026285666334) (.w4 9264843737474898 141373485083204713 205129263726007810 5418739055140102))) (.seq (.seq (.w4 113087766814200518 2888311954541866 369090636762129586 144756072487782922) (.w4 144612199674486930 141803827937745266 164460213016176974 287069685129615278)) (.seq (.w4 9223268323629565 247913327285436418 2886632760479762 141803106379301930) (.seq (.w4 229201808206408014 37546155412231030 340235556129279209 169381941987841538) (.w4 113086568703658506 144759770525797442 352241557401046314 123642099211765897))))) (.seq (.seq (.seq (.w4 142503340760963990 125193681848568654 121669940323879342 122375075206334442) (.w4 70159787676600766 181203066156551422 62990276295332882 11195998463921934)) (.seq (.w4 134334948403912530 118575330490656538 372043976563166350 169382727799999390) (.w4 170227277283922646 14711124175159618 330522045217578262 354170298364922946))) (.seq (.seq (.w4 211284915327408106 133500316057144150 118582597691706510 116326335388616447) (.w4 195741925682516678 281264456903499461 353150863170798206 313354154677574986)) (.seq (.w4 258755229059190542 144470392769811146 17955293517653842 19210961366981819) (.seq (.w4 134201091662227622 167554226955554630 42017328058143378 1479043062244222) (.w4 70375187087370 5418562958327970 319724579037319882 0))))))))
def a21 : List (Nat × Nat) := [(1779,309519165665453816847714623500),(743,60452748075323169566163009),(1628,60452748075323166009335841),(942,43847881652164299054618756202527679076984947277889),(1480,626462344973817687024889733164),(305,5731637264177385926475161773942066692370153478),(1958,104500588088254701631750688369647095414044859179514016007136092172),(661,1961783632131280595942214140434158410995334669438049034257),(2435,5152244606956536510439578824933441),(2084,4178579990331066629374316359450655),(2039,10425391288651676354030964777795590),(266,5152242131076457939686727688454209),(2502,42041014038305229326758105062631342138),(642,5753872687125493343730157921537131406852071435),(447,9334989362731079196829),(1390,90392696606991247861502220635894734960),(1238,747749031476071092250808008708),(2271,278086869803705976929429233406252803149262565361725815736444079644698398981101360324280459276)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 354170298335437693 14711102789588970 369092058422903730 275784972126299007) (.w4 57076621434890398 174304068946960458 169519002686392070 137294369864748718)) (.seq (.w4 39900317110305914 175856531859636298 134338887035585738 1767826808209954) (.w4 241439488646391966 11330001365702102 26107390368481282 142075733630324542))) (.seq (.seq (.w4 110129165684909218 369090636989141002 43141406896361486 366798396658487950) (.w4 100278348951389006 124770335741118410 354170298388647914 1759370202026982)) (.seq (.w4 174309381598029982 352550248317526 162200752169092298 39900317084355726) (.w4 142074574151549474 110129165684909218 369090636989141002 17099764862914574)))) (.seq (.seq (.seq (.w4 643083646474786 187110492937715866 132224186996564362 40326244809638630) (.w4 214695624786248834 145180788921663562 354170298332678034 40642363185240042)) (.seq (.w4 634613670553761 209918890993319938 40607870115055150 329965593553993802) (.w4 26108885038731294 144611130248204802 369090636989141002 42433673782396015))) (.seq (.seq (.w4 321515507259867154 36380720248592206 26116873840693190 144611130248204802) (.w4 369090636989141002 212404424250002 37376401167558818 342767843091349578)) (.seq (.w4 167271613811724318 162200752169101138 167443644528660998 67068300446598537) (.seq (.w4 37376942156481946 132227300887826374 144611259069956838 178249383022499818) (.w4 126878394679268302 138982322226140886 259177965597824718 164739391404187198)))))) (.seq (.seq (.seq (.seq (.w4 54959752327790638 190628930124973238 19211777411981382 129558927781859270) (.w4 299846572783769870 162200752173159114 110130535772131846 144611259275874314)) (.seq (.w4 167408460365633514 57774772658149647 290732635014759038 323355544294855869) (.w4 54994283843224734 116323586492667605 365852789883082446 259177149565833070))) (.seq (.seq (.w4 32441921961792086 54957991391068202 329965593553993802 162345857644039778) (.w4 144470392713973566 215403139113232210 80128090155258 192185911657955874)) (.seq (.w4 142074574003700774 167129257218090510 167414129535029918 26110839338894446) (.seq (.w4 39938675527586310 57773325232972673 55944292114047046 342768233933373514) (.w4 26110839338897438 167130872125264390 132792424067401271 214557292640800622))))) (.seq (.seq (.seq (.w4 143344939475609778 169804957444936394 329963377323873082 215409534347578426) (.w4 85474027254524154 116041347018328458 279866943221075158 173041906724706906)) (.seq (.w4 172901186480575174 179232642554598202 215402211414445114 198483584679749882) (.w4 254383351870325602 36380934976119786 1759379926355946 141799352576704930))) (.seq (.seq (.w4 11330001359021030 215398758145130674 26110839337199866 354170298381308418) (.w4 126878394470072394 140248959621338838 313499938968377038 19218237169802102)) (.seq (.w4 113087526299439818 129559666450828346 144619033037442222 37231754331914314) (.seq (.w4 347984626331493494 330808506764697850 43839772750055174 354165968904060930) (.w4 144612723554193070 164316135264162466 137291127268119182 183314717008630335))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117305042334457682 70298377611971670 263541549073764330 247346211075858194) (.w4 372049620150194066 114213486306990450 173041842258644578 134761430218511150)) (.seq (.w4 137294614804762286 144611130263932046 369090636989141002 320955980441883279) (.w4 13019753294405598 214497218461698 1770443566946510 36521685447810370))) (.seq (.seq (.w4 141797299683262534 173043736633615522 134761430218511150 170226946561609390) (.w4 144470392775576718 114212425445746514 329998639243794410 302128901254488457)) (.seq (.w4 365988553628386509 366027977235961678 186413080539499753 320817373341355710) (.w4 1628048397113890 138978276423697634 297031908981019946 32864143049564490)))) (.seq (.seq (.seq (.w4 164879003797356558 302093020941718090 142074573969490954 26112084909827234) (.w4 113086761785299458 167136575841700922 215402211414445890 111087133443696890)) (.seq (.w4 98174630979505614 138982322146320154 366555068555007334 266350127193591258) (.w4 43980514711379142 13301232454535026 365003378277154822 178249473047335506))) (.seq (.seq (.w4 167134918003200890 173182661457284926 162200752389691370 354170298388648454) (.w4 133634619752256486 14714842500137034 84660313504580326 145140486233724906)) (.seq (.w4 369090636980496558 57185130865299466 45248814292473102 30189147203638130) (.seq (.w4 142501657038226290 34974324690718654 260717445106044654 68891797391871786) (.w4 132227296371085254 260753144683889822 107878834828415977 87611764478511050)))))) (.seq (.seq (.seq (.seq (.w4 169664202694661758 369090636764746546 118437044459374586 369090636989140034) (.w4 2182567268096375 83958392402153362 71850544602615498 26117612509663166)) (.seq (.w4 56085270285327638 368528699246481350 145175081085768726 37366926326964102) (.w4 261988016609496818 354170298388654330 213401883014139586 103833181677098798))) (.seq (.seq (.w4 286198163163257341 142922087093838966 22878507216208338 136306007725113346) (.w4 215402181490055030 354170298362169338 56083981577163638 132226063750341442)) (.seq (.w4 68895168840008966 281518715927600406 143314540796772782 36811205029856182) (.seq (.w4 334044790285603574 162202255373568706 3035547855556438 104638337756890282) (.w4 215402181293187566 136596540868593658 132227197584084702 45258366301962982))))) (.seq (.seq (.seq (.w4 281967581581582831 293369040688842370 144893674569926194 15130227166613090) (.w4 138140311203416306 117730695098863134 70159787646455018 88036816020382998)) (.seq (.w4 188102011996408254 169664211490115610 71853061358292674 135041788672544778) (.w4 26110839343745866 101719400884542742 268180397458398905 8802091163128394))) (.seq (.seq (.w4 492776669906562 6122258984796182 304073877261189278 138138124784566298) (.w4 101686900602112338 132933131528900302 261983631413022430 269551545169946874)) (.seq (.w4 70019041692158434 90007381288487358 169664211363368902 89055973266231306) (.seq (.w4 37233546262682109 175292821987336642 369092058317786798 71066728599254) (.w4 58476445744563818 207699685831647683 0 0))))))))
def a22 : List (Nat × Nat) := [(2271,1673674465972377083272009361666285876946155810540050587660),(1525,42374274327841545890908953924830969913),(2065,28913305336558885714528965696428523534),(283,344398989330310812404505148411960319156235),(2604,2966346241459724487292188473418532799729745931),(1988,347130055293690332104464669146598559842336),(1187,42040892252221303502699393869968187403),(2146,10425589373566473942428183863615502),(2344,347130055151609454035296221721436446924811),(18,242468695838485520931157300348139004758397303228866571),(1153,96718677764131257546154001),(1152,495231632685162005466383450164),(1852,702384680063569750076050486750400716472337),(1439,280426735867192723258445896561940438851628),(1629,596753597419643939175544225836),(15,27588876670783724314525343958019810331134425137169),(2017,34231718433434363492189123300968357935),(737,4178671610891992613970341432369206),(2000,82209907505603094853591054),(947,33234371414377065089715739386005757969),(632,2843625438717510709941084072501582738108022795),(2160,7484704369032737367920119896203281),(1475,618021570542670419634175488284645284429854)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108300033676089101 81137311733188658 143351223130458382 132931834276418250) (.w4 71857751557737618 230778357752074250 230740222679122557 2322351096013250)) (.seq (.w4 70375187219082 135039383214950014 261983631421935278 56083981575858426) (.w4 209919191781508735 3026605594575882 100702098003822138 142926051420739330))) (.seq (.seq (.w4 37366926329581598 162485646034670906 235391929691996590 83960003044511678) (.w4 354170298430721730 133634280440927094 45251270774817466 209914338430092858)) (.seq (.w4 234088760717679894 14715548131328050 94054152048677750 281969304071900902) (.w4 137432238587186098 49753586302658674 181064308693206982 164734576673756182)))) (.seq (.seq (.seq (.w4 67344157516044066 42574458221692406 774058333773042 134335042884403218) (.w4 23433511239484050 83957043812041358 169664211363368646 354170298430722778)) (.seq (.w4 135042965326728950 277891155194351278 58483541149421502 175295686427221402) (.w4 56095152905323238 92819243834377478 105485202413784802 326025266185308518))) (.seq (.seq (.w4 127162975978199642 128426507985291534 94508451201748302 70159783346899138) (.w4 88036824610441158 129551531729947074 188102011996408662 292529511713545458)) (.seq (.w4 140253860040085534 56085673885635106 169382740681363158 134761430215627478) (.seq (.w4 132226991494075110 113227366002790186 131952203752871914 369092058552275482) (.w4 234116895879270334 80401275648414582 216810170371745246 129556479582214022)))))) (.seq (.seq (.seq (.seq (.w4 135042814874814946 102111621354688194 98589018116133638 70161187817195462) (.w4 87892706884651454 188098339754543374 261987170440384538 144472209502972154)) (.seq (.w4 88071652463552338 138136591453196209 130680773163161382 88033861111582306) (.w4 70019041609583850 208364525208933398 142077687937963234 266631198353068578))) (.seq (.seq (.w4 169382848156729482 354170298430722774 26110972478820094 2745762198658326) (.w4 142470004237605374 310821043026199466 102106793954059542 145032062958374186)) (.seq (.w4 165020797634282886 67347915706926310 318842147863201450 41589222791120334) (.w4 211125560606730 23433511239745538 233695709944414862 58478619207342562)))) (.seq (.seq (.seq (.w4 175153145175543742 45247899349880574 354170298430721170 133213382328123470) (.w4 15133495814455694 277893165244155450 58515646249245974 233730486067206641)) (.seq (.w4 33148714480507397 309979989760344102 10626318213129062 18514111512117294) (.w4 229195335610604066 169245310173258870 26110839374817106 2748437963283734))) (.seq (.seq (.w4 309947615380445694 292672628631077990 5559137395743266 289567474638454802) (.w4 58617960668666338 175149185095893014 6016692983498186 164460721136930845)) (.seq (.w4 321521447350899214 70025565664906818 62982699824780010 5985670609835810) (.seq (.w4 145039445804388118 233136024160772134 133630337587418958 144473605402202830) (.w4 136589853633095506 45258366301962982 5418395497726602 296358152936031874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 140249337525510005 162486449257390238 113224690238164734 116325892993128426) (.w4 141798759823509450 354170298388130126 369092058390925338 266319749899030190)) (.seq (.w4 57218394272891922 49755076621312858 88036334939342474 175293882756436554) (.w4 353224577191722 66500277918302370 58617333551400122 42010327105865206))) (.seq (.seq (.w4 71853482165075982 144471359170352150 372042743910573906 369092058569445318) (.w4 175156641205128878 5735218006787530 310115229688603033 135042965433419306)) (.seq (.w4 5418395497727238 145135710162325446 137572975860981622 175293564952582654) (.w4 215402181271159526 71846674637194882 70161187929658386 372043877822040510)))) (.seq (.seq (.seq (.w4 145040790169916118 261991877759404958 164632846119938298 104923996169768989) (.w4 83960995164393202 177540429865226130 5701562766000206 70161187888898086)) (.seq (.w4 208364525208930246 372043976563168482 52152282621610910 169664211210534914) (.w4 144478295592474602 175293886996358994 142048354373144318 198932596770013270))) (.seq (.seq (.w4 296331262296396302 369092058317786798 128567558137939206 129559799681321714) (.w4 210167197333264362 68196171543675934 104086314203158218 113086190434455530)) (.seq (.w4 145034309056010006 164457847900807846 142078774580941326 3025944304623874) (.seq (.w4 132082216738689978 175017875189602282 26110839337456502 5418395497726370) (.w4 58617333551399238 138984594095931414 2790829190750438 134479044671380453)))))) (.seq (.seq (.seq (.seq (.w4 278457850233692550 289852046475467262 266065727254897326 259595427766674030) (.w4 37508286604321518 169241023846352434 175017875213193942 132226991494206322)) (.seq (.w4 14708448389435178 52144641747648518 58617329256302434 42010327105865206) (.w4 138984594095669262 2755644818661606 358676659758335479 225254282220738390))) (.seq (.seq (.w4 233131991037578930 234121839453995058 222158263579118502 307723534318636946) (.w4 217661467304206274 113086190453461022 104649676473307070 144473605405479622)) (.seq (.w4 175293882663905106 45247899345817342 5418395491959202 212405470822582) (.w4 6122104420368542 207236129844823210 369092058569445230 194856078818902094)))) (.seq (.seq (.seq (.w4 166603037844902506 301531587107038129 289576846378078846 142076206322096610) (.w4 42574879083921574 775587390357830 5559317621178374 138978718767972506)) (.seq (.w4 169237626505863398 175018330565584722 26146023709545330 372043976759119805) (.w4 352242012777024414 138952898340135857 145034309178689278 104649676373174042))) (.seq (.seq (.w4 261987939441512390 354170298364922946 32444185445210090 26816519650975151) (.w4 126735089798946850 65937654366668682 10350177675580498 62984125619447774)) (.seq (.w4 352199015725469322 372040695211167678 175153145294031774 26111221566607022) (.seq (.w4 32444185445210090 338967746151777946 354170298387599118 141339723462151934) (.w4 67908632277221842 87755409655928050 195706032505556794 322152678))))))))
def a23 : List (Nat × Nat) := [(1491,91278068700885269698961425),(1472,82212969881313006158323729),(2547,631425893301488663018866057379),(1183,53839494419884048834824841815793074205),(185,7379431778350791196689),(2502,4178671607264477222302662227722298),(2284,10425473006296086765476122965688324),(1899,384639281956976102437874036010217621674041790974484484),(954,699653780639169391256823612548302571184139),(2457,7892298832667467546624545204182581802198436640539086030652351281637739626860823051612162320895686607990832995566760289992743)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113086568454235749 175153145208050382 137436730929254142 143352395685626918) (.w4 354170298362170662 67633619976687634 351214682219286554 361907591797612346)) (.seq (.w4 49338834222387142 66506621813460750 169096485269735066 144478295592473402) (.w4 135042965326735186 234121005938970286 35115254309294966 186232912037480322))) (.seq (.seq (.w4 92679306244857762 332361961943140306 145030503698730634 235391856690004118) (.w4 133634357785726674 41595922925424450 144751876298444542 215409534347576038)) (.seq (.w4 3032116132522234 40996054635315354 145036430706544366 141796633791629306) (.w4 26111221566609094 144473605349641974 369092058328278866 31036929600095390)))) (.seq (.seq (.seq (.w4 261987784711933782 141803827937749242 126700988830125798 118155093842528202) (.w4 369090636764614030 30050325082574223 225115816936279986 70583155500845710)) (.seq (.w4 169521863213123538 261988111098909382 144478295549086790 335843240185112402) (.w4 85219957437568038 85262997323582534 86064695818783137 141374391288929182))) (.seq (.seq (.w4 275496234186900338 261988003724463846 144478295549086790 188099979549321042) (.w4 34552103592464238 122095743432984522 134475767622732942 261989408178901710)) (.seq (.w4 137581703287089402 269450937780113426 140254268183091710 84517077397216978) (.seq (.w4 196261028240623870 175293702258103738 369090636762255102 215274828140554) (.w4 41587929968477346 172195862605889903 204005356881381318 278453362096671086)))))) (.seq (.seq (.seq (.seq (.w4 141801504495575818 87753150543893882 52143877250287562 41589201266868230) (.w4 169245237259469978 134761322841051958 135042969621830934 144478295549086790)) (.seq (.w4 12916832950495058 259878139656867045 215402099703748262 3175962127476986) (.w4 175296537046231026 135048428496689194 210167235987970026 313916232769799190))) (.seq (.seq (.w4 359659880747050994 121671499482732798 70441266913414150 169099650748058862) (.w4 135045615284065074 144478295549086790 141797445609006930 190355967975663603)) (.seq (.w4 113087766817739566 121075234718423018 82688864427509818 261986899772641170) (.seq (.w4 144478295549086790 359765795709200210 359658987432116902 70442400832620874) (.w4 181203074746879014 335880399264753014 190348516121054682 193448005165977454))))) (.seq (.seq (.seq (.w4 109004532772179474 195697618681006278 145034412114253866 144891338121610110) (.w4 169664211366646474 215402099750411542 137581703287089402 71710729321156394)) (.seq (.w4 263679254445625286 354170298573856022 14712657740864839 337426175211280554) (.w4 69735432050380482 137150806263661466 181203929499637802 70442825994675530))) (.seq (.seq (.w4 117026509442845938 340236432249923538 109431392394088426 169242110511094370) (.w4 129554830248447022 215402095434993450 354170298340157690 289569102587796807)) (.seq (.w4 201190327852407334 330526318605576526 263675925780563710 237646194914037414) (.seq (.w4 116463598168377294 340236604146255818 173041906765731258 118152490981465366) (.w4 52143937697681418 211744099991554 137434338594326462 369090636779949886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20938509014863658 31039700856145049 128849386214729330 70306907494091246) (.w4 133775047999950054 328839904033442902 335317522286447986 179232676897432266)) (.seq (.w4 173182760241139454 113087766900444918 215402095456882274 354170298340157690) (.w4 29768850105863343 261988016609365734 291543480665614586 104782232044507114))) (.seq (.seq (.w4 222021846016426634 69594690160502830 175290669903053606 140245321739831231) (.w4 69739800110373826 134757410239614942 144470482930834710 215402679573227346)) (.seq (.w4 42293739112179962 69633980565094422 23865091187740605 29768102773064378) (.seq (.w4 227928277386465062 95072114149235886 87753691673337594 122091912358202614) (.w4 195705727813232070 169382727773526058 113090567136416470 354170298340150338))))) (.seq (.seq (.seq (.w4 137293614053787574 136596996201188962 114210608664452859 144472312616657610) (.w4 20908030826096466 69876186630130862 137434347247175606 136596996201188962)) (.seq (.w4 24569646164381495 110412728124509914 144470637765531626 163189444188153682) (.w4 144478295592479054 221598692746700626 136591008977065394 118160385226640450))) (.seq (.seq (.w4 82263624205899187 215403890749937858 138949891996985594 33144694399505634) (.w4 369092058451481294 307688346785222666 260293987118813762 140254929483141122)) (.seq (.w4 195417896164989122 69458286481309782 131945770091358170 208649135531953626) (.seq (.w4 73820414085761354 79027447752494610 107736684147706302 116462412963055570) (.w4 67909396620840166 118153302941832634 261987995134266510 217654724206728054)))))) (.seq (.seq (.seq (.seq (.w4 369090636762124074 118195114266142026 202317284190526693 223002791709835530) (.w4 222863772286257406 116181049425598294 70019050188244942 128426894582156878)) (.seq (.w4 175296536985803086 215402095532379970 169106437000472826 143346417177006090) (.w4 144612105362407510 71637945585235 134055329115606758 169521541070523318))) (.seq (.seq (.w4 369092058418975450 64397168850735046 234122131197723278 80998665837418102) (.w4 107738118808868270 175295115324623814 261983932106346310 142074586970007802)) (.seq (.w4 163050202364150027 71363163399318 19211369408954374 369092058511512410) (.seq (.w4 32616005391291254 144194256276357769 3026850436030846 175159068053933742) (.w4 134201562940019574 287458473930460626 120408130522647798 354170298430721318))))) (.seq (.seq (.seq (.w4 136456258756218614 142922117036679147 35962802831298222 128951010738380054) (.w4 70300791469578538 330526026532984662 119279357418340718 137575308107386662)) (.seq (.w4 338972814254086186 335875533006770886 144890341955801098 261986440333559710) (.w4 128818759895165178 9362945149177294 137581703287082670 369092058326961986))) (.seq (.seq (.w4 269969973858996202 70159791988084310 173182760191855862 284508570311888335) (.w4 3026141779923874 69458325090799558 12879952246017902 124348780272096686)) (.seq (.w4 217654724206731242 169106436888267842 144477281904563002 145032075681670994) (.seq (.w4 287502768133573918 77061525233669529 77100222998975174 203439378866838281) (.w4 74287322 0 0 0))))))))
def a24 : List (Nat × Nat) := [(714,157164467863637038655737773969837843936226130999451200918768680999),(422,5731563769001503450653462552583870869355479044),(472,792320013149394926902985359389),(1457,702376039331058837529370035343066967310353),(1501,702376039331133128439095356039083891884049),(480,34231677838897038352740801430428221484),(605,1188499818153826803111817322641),(1957,42540346781867050358727312330965188665),(867,41377008532517291740211181212161081405),(91,2776770848635057126988005330424177859481698336),(1352,84416119571045757661298110066450866339),(482,5030634340138552607490487337214024),(211,1084509830731331219197163675701),(973,5172640921855578944074523033477192),(493,631422265417135096118346121288),(1388,82422034188453139958078808965437259939),(1584,68795865119518165440479410977596760206),(235,129364397652076159230779451),(839,5172640919436878700574678516244552),(753,229560692541973719137823748865341807515426267016660172761152749600),(939,130217148308412100027605179076375896496680551477149713),(883,9756472921734886856081500838510755),(2042,2843673081240007791974129332604068027070545952),(547,2501326075304552420658416455426019725855883321159036567576),(566,7650185203891730158059917717938815124038119517927966524021981910807213057386348716108)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113225660946647257 15131807715888982 328417760236339598 172760427516994738) (.w4 110413754621694778 369090636989141002 62426779503529674 141802732804579918)) (.seq (.w4 208647662269306234 73820611613624650 87753172030523370 107736684209311038) (.w4 124343712068732886 116604571886750950 287460385334168810 175293719487386422))) (.seq (.seq (.w4 110415201909805070 173182640140130282 144477281904956434 145032075681670994) (.w4 143352395685629214 70302307687374827 134616518194958278 144478295592474602)) (.seq (.w4 269980633963505490 70159774808215106 236234619563609462 173182760194608590) (.w4 369090636762124074 87753696015584575 141376710595779486 23855745465913278)))) (.seq (.seq (.seq (.w4 133774622798840506 110416554854388430 369090636989141002 143352077881741019) (.w4 145032075681664730 335875532955524374 217655810856265122 369090636989141002)) (.seq (.w4 187260064412307270 52152162290706126 12033057402585130 234116865576468802) (.w4 3028366531696246 138982455504345306 186413759152589154 83390894100649390))) (.seq (.seq (.w4 140247052590712878 142075617663326038 175293887077356234 110415201909673998) (.w4 169106437031401450 144477281904956218 73715367797401426 261986027966631229)) (.seq (.w4 145040790169921786 35959650261568035 145032075681664730 180780909502471446) (.seq (.w4 173182640140133706 215409534347581482 203403366655797498 124486086129420890) (.w4 70159791983365526 236231424103615950 369090636820583214 93244793556931302)))))) (.seq (.seq (.seq (.seq (.w4 173182751608872562 124485858306100630 22838333012641750 41455773851518822) (.w4 30086750595121618 30051815399954261 136448669414395826 261986388774684622)) (.seq (.w4 354170298388654330 91272597102857946 274229841665627767 172759005840870846) (.w4 18517903008437050 198092342333872638 117449172867026302 140249268713361330))) (.seq (.seq (.w4 170229987344583562 144470401325798262 144900508014159698 318003498640048214) (.w4 198128548775142162 122375028033129917 94648845054838726 141373858655180166)) (.seq (.w4 188807413100776806 227928548021571518 169380249555897934 261988119691596502) (.seq (.w4 215402095457669862 3030277803550970 136455803380241150 117446351139672831) (.w4 171068562546169686 369092058420546442 144896453489005286 142074587166347274))))) (.seq (.seq (.seq (.w4 30051767144122914 121251760925254434 128847307401005638 134759317052657218) (.w4 110412728008514838 236231956914575338 3036664419389462 103972604941116594)) (.seq (.w4 220123527062581 4996346198032386 56374046580736050 138983490380436386) (.w4 202316940773361918 175288935043891286 35963958245788738 236230659623030490))) (.seq (.seq (.w4 261987260601143318 144471230295648506 17668787893413714 317997053129195522) (.w4 227924862882881338 336858363219744598 138982596943089554 141371234592167290)) (.seq (.w4 129129027203307306 122373421594643922 87752235715857490 70019045920017674) (.seq (.w4 70159787641998326 116182350838566238 196261986000637182 236228971692627374) (.w4 358672274492164386 145032075681664730 338971757758057758 169101373078840650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 261988119688712910 137575308109484774 110412728083222338 369090636989141002) (.w4 234117377000639775 141797299582342238 169383470895401326 110412088093643478)) (.seq (.w4 369090636989141002 106049732778040087 140246043289391082 22837895160995094) (.w4 283097819500316518 125049585842723362 110413909095291778 171354465849905162))) (.seq (.seq (.w4 140246043472756822 351037718005619990 125045264979657074 177401324325773554) (.w4 135604764164689702 140246043472756822 175295686768401686 7951687427723075)) (.seq (.w4 141372071921648814 142925162187915458 169522047902879150 369092058418975438) (.w4 312054331164266250 162521573369516610 70020832627333253 162484731089061838)))) (.seq (.seq (.seq (.w4 169101321507902442 135044262402396978 26111221585087554 144473605349647538) (.w4 369092058599335762 316168668264566595 134757397375951518 107744810288317583)) (.seq (.w4 108299646991535118 41028583640208362 3030136240407586 144759315402398998) (.w4 135042896752083686 95075412677563078 71004693650803814 70300512245452014))) (.seq (.seq (.w4 179373229691702282 68613131333210886 217655802266322062 130255914877521662) (.w4 113233396136874002 328421737496909802 369092058424083490 141795212312355959)) (.seq (.w4 113231304588723170 354170298573854698 19352394816456699 41307722285514754) (.seq (.w4 132223297794020898 142922971836518182 171353409073909738 134618592427706674) (.w4 223848449374623378 78041490845411442 73820117735639694 70020248497752042)))))) (.seq (.seq (.seq (.seq (.w4 70159787641998326 116604571886750950 133072984002333930 169101257024021622) (.w4 137297415097750322 110412637811972138 144752482095534090 369090636967117542)) (.seq (.w4 316171786544915575 354169495139849406 130256666656968510 14713641004896274) (.w4 73722523321828326 301812228825612945 364447192914662314 261993643016258570))) (.seq (.seq (.w4 133635590443182330 263538478303979639 70159783282944118 162484726794361342) (.w4 171352030378660842 328415170371061806 3030273476333174 172901165155549926)) (.seq (.w4 175293736753499894 354170298355882026 110447822402033642 74786156780617) (.seq (.w4 19214994614195578 169378677770617106 35124811764404950 234116908859596054) (.w4 68900648406193014 243941028836613194 112805235320491638 354170298573854698))))) (.seq (.seq (.seq (.w4 116463568066775486 171353366109161422 108197104702133042 143342268138590097) (.w4 369092058579409994 110419368034505446 172901478480938954 303052367503494910)) (.seq (.w4 306462128179315722 134766953671365186 68892072268075886 135605799496785174) (.w4 22447640151630359 289849447990625570 175012085715637470 296922026358935254))) (.seq (.seq (.w4 363038181630870157 143342242415450622 307019245442112358 179373225361607102) (.w4 172901165007310606 175299350166311654 68892712127106814 363002642193784086)) (.seq (.w4 212401224883682 191060123387887618 164698341035803170 775355468158294) (.seq (.w4 136586434697953286 73819980423266959 70443474583881810 141374365448602090) (.w4 180782825075838174 113225901457610366 66815990 0))))))))
def a25 : List (Nat × Nat) := [(847,2854842515301851056090855250687994888193433763),(855,79925026167423646194915637351102570616),(213,18278203452189531399044323906739765262),(870,90725003633176087662259069715880370296),(839,631422265859883989229034807368),(1154,3320769744028708249605),(291,11693407002763988583046778207932666261265715437582),(510,72845160063583950910062653),(2589,14890787510948838546280884806782102451350021439499),(784,5172509674215930484799264910606383),(1810,170159960408408241005908520326702794252292),(768,347128061695073181807820362623973849432111),(2109,2535581002109083118594750746583045),(1274,347124405932627371770905142999522392530973),(68,95792390512308229102702891794433499778934698871447556),(163,6145887056712726261960036575477764),(509,36805334740357707918758631057631390843077214686527573412432621415323505577680973196484644)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 142506956966012081 26111178646163310 215409534370648074 195523905551542522) (.seq (.w4 79589435693930030 125610864989505766 70304863073668294 111114920781876526) (.w4 184440810097805254 169945982803715506 134475741750169554 492592234693118))) (.seq (.w4 167553844719060594 283094052958442146 165015407492931386 169664211366645518) (.seq (.w4 137295993667916602 136589853633090414 369092058357630522 169418101207531610) (.w4 192186057695102569 140354629729063570 141938135855080618 369090636989141726)))) (.seq (.seq (.w4 140248074817545387 330244890982027118 35123785258042390 362621187553829798) (.seq (.w4 164456804095305806 52152256989438606 57913478605899034 175153145379882602) (.w4 68895168941462390 262019730833743126 138982549782466525 330244637580398526))) (.seq (.w4 134619511485704362 57809059395077130 100419365605681321 140249148460175338) (.seq (.w4 100452505580667938 137156037595832665 137293541106194386 103833443706939218) (.w4 111819480071346645 328559197855877066 103798310907874362 114492508818575294))))) (.seq (.seq (.seq (.w4 330667090588667026 143345373305311122 54397141658832906 369090636989138478) (.seq (.w4 36803993552621298 300372050109072418 214558486667790182 143486115084179550) (.w4 100421384454874282 68891754444555882 215409534264870410 37226176044411130))) (.seq (.w4 31316185250170415 303086683189743654 135605820751939930 130259316691635410) (.seq (.w4 175012549462789826 369090636765931666 246785326992133354 140390023512003554) (.w4 35118193415099102 31320750634602303 221918643182702310 327429986688112977)))) (.seq (.seq (.w4 132937366160867738 369090636765926110 316313880995472475 68900696574072994) (.seq (.w4 35118193220589622 114501098826305270 119981597532166122 83249774457589322) (.w4 170086720253134794 169944801552175086 18517890121181010 132790152031967742))) (.seq (.seq (.w4 98034275653979886 84519487052256958 145599410777954370 83249774457589074) (.w4 246788535319463882 143486316947640290 170086715895654546 133635431533188078)) (.seq (.w4 215409534371173078 37366913532766458 169976837614273158 338968386159971897) (.w4 124769790011971386 169804957441265250 215402220042261306 30762253517826298)))))) (.seq (.seq (.seq (.seq (.w4 215262173976142570 93523795621121582 137574861472729190 94651920403597258) (.seq (.w4 83390627725117742 180782833743367406 209216582529910734 132931842869891782) (.w4 169663468282778342 143345562281776942 84523670177123398 180823751916851090))) (.seq (.w4 180780604641841169 208789241693277250 22733212630060798 36385015493890058) (.seq (.w4 37229345639698462 135073927741247454 78639470474234625 84550625325156649) (.w4 31316966753898517 142924101460758246 144759074675397339 369090636723455902)))) (.seq (.seq (.w4 219011415836583 134757388532127538 169806439176113911 134725057186303718) (.seq (.w4 70161565775890342 145175132484344678 143351940309652198 327291769130946450) (.w4 113086525527104842 70020995791261722 116323461946483402 110134615928539778))) (.seq (.w4 169240950903084006 143341825652495158 170223115432821770 140248401431826442) (.seq (.w4 145181982990861346 169629139611095774 129554508128393006 215402099731270798) (.w4 171354305637886202 116462412720708454 335838386905615594 215404685302631558))))) (.seq (.seq (.seq (.w4 311247145801328890 70722179238137778 64679267572711438 133919475051071262) (.seq (.w4 137151665457539182 93523447707797654 70159774810310758 94648845205837878) (.w4 83390627725119250 338968386293798278 56089363240265086 130256512009965590))) (.seq (.w4 133634658435405230 132931842869891782 145174273430590182 144478295549086790) (.seq (.w4 142923135005960018 83355152384069522 72838034769512398 75931326076881082) (.w4 14707508075106134 22733212629664882 36807214778093546 114500755196809958)))) (.seq (.seq (.w4 369090636693966738 133244357572497438 124774974158739365 35115066484133822) (.seq (.w4 142922984772538094 144471406356139922 36384749205918430 169976837614273574) (.w4 145037513229143105 208790392767449034 170226353866084366 116471535366376630))) (.seq (.seq (.w4 144471406356139922 111822154817840978 189794993569992302 110134680593700118) (.w4 113225871438319582 145174999481389798 354170298363613038 36384749219813354)) (.seq (.w4 37226188825101350 303510496509792990 145322462632412694 34979105187237702) (.w4 114492087953853674 175153153764304294 145737953651659630 4143)))))))
def a26 : List (Nat × Nat) := [(1203,221884874712023631667364610937507121848324),(970,38689795687280282337665072),(2346,60755532932501753710231580),(1861,61316766996885783350422587564506873903),(1576,8884326817480698344682077408403510),(852,23294923828497230461660777681609236441305264144413),(1205,40376826420678992873072968404084647739537484103734),(558,347124406074708245607541963195274255351862),(600,8397474716032490773067652299628574),(957,11693418215748543361811025648516069606875572977693),(1387,1188499817157711630883330744480),(1207,6013962862940840648733),(264,7379431755809863229487),(1035,416899924582505176442817473667181393671974082046079886781068624189296408749391900)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 46 then (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x28004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f50ea81d4c3a887360e421a522a3c5470a7314e229bc5320a6314c4296c51e0a3a146e28c04f189b612f6246447686b20cb4194832406000a741428226830005980b2c16282b2056209900f881e7 else 0x288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca011401) else (if page < 3 then 0x290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441 else (if page < 4 then 0x298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481 else 0x2a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1))) else (if page < 8 then (if page < 6 then 0x2a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca811501 else (if page < 7 then 0x2b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa21543 else 0x2b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac21583)) else (if page < 9 then 0x2c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c3 else (if page < 10 then 0x2c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b021603 else 0x2d065a08b4096802cfe59f8b3e967c2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b221643)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b429684 else (if page < 13 then 0x2e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cc2d965b28b6496c82d8e5b18b6296c4 else 0x2e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb831705)) else (if page < 15 then 0x2f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba31745 else (if page < 16 then 0x2f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc31785 else 0x3008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c5))) else (if page < 20 then (if page < 18 then 0x308c6114c22184230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc031805 else (if page < 19 then 0x3118622cc4518893110621cc42988431066208c40988030fe61f8c3e987c30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2b985630a86144c28184f309c6134c26184b30946124c241847 else 0x31a0633cc6718cd3198632cc6518c93190631cc6318c531886308c6098c0317e62f8c5e98bc317662e8c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c4998923120623cc47188d)) else (if page < 21 then 0x3228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863a8c7498e831ce6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6b18d531a8634cc6918d1 else (if page < 22 then 0x32aa6550ca9995232a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b1915 else 0x332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab9956))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0x33ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996 else 0x3430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d7) else (if page < 26 then 0x34b46964d2c1a5734ac6954d2a1a5334a4693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a19 else (if page < 27 then 0x35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b else 0x35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b))) else (if page < 31 then (if page < 29 then 0x36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb else (if page < 30 then 0x36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b else 0x37386e6cdcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c)) else (if page < 32 then 0x37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d else (if page < 33 then 0x383e7078e0e1c1b38347064e0c1c17382c7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd else 0x38be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c60 else (if page < 36 then 0x39be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0 else 0x3a407478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce0)) else (if page < 38 then 0x3ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d21 else (if page < 39 then 0x3b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8b3b147624ec41d873b0c7614ec21d833b047600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d62 else 0x3bc8778cef11de13bc0777ceef1ddd3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da4))) else (if page < 43 then (if page < 41 then 0x3c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77acef51de93bd0779cef31de5 else (if page < 42 then 0x3cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e26 else 0x3d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e66)) else (if page < 44 then 0x3dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea6 else (if page < 45 then 0x3e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee6 else 0x3ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f27)))))) else (if page < 69 then (if page < 57 then (if page < 51 then (if page < 48 then (if page < 47 then 0x3f507e9cfd31fa53f487e8cfd11fa13f407e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f68 else 0x3fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa9) else (if page < 49 then 0x4050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe9 else (if page < 50 then 0x40d481a5034206740cc8195032206340c48185030205f40bc817102da05a40b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad0152029 else 0x415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d2099412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b))) else (if page < 54 then (if page < 52 then 0x41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad else (if page < 53 then 0x425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee else 0x42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a221434284850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e)) else (if page < 55 then 0x435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d50ba217342e485c50b8216f else (if page < 56 then 0x43de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0 else 0x445e88b9116a22c445688a9114a228444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f0)))) else (if page < 63 then (if page < 60 then (if page < 58 then 0x44e089b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230 else (if page < 59 then 0x45608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd1392271 else 0x45e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b1)) else (if page < 61 then 0x46608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f1 else (if page < 62 then 0x46e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd1992331 else 0x47608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b92371))) else (if page < 66 then (if page < 64 then 0x47e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b1 else (if page < 65 then 0x486290c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fdd1fb23f547e88fcd1f923f1 else 0x48ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233246548c8918d231246148c0917d22f245d48b8916d22d245948b0915d22b245548a8914d229245148a0913d227244d489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486a90d1219a432)) else (if page < 67 then 0x497092dd25b24b5496892cd25924b1496092bd25724ad495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c4936926524c2497492c925524a249349249245248248f491c9235246248b49149221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba476 else (if page < 68 then 0x49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9 else 0x4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa))))) else (if page < 80 then (if page < 74 then (if page < 71 then (if page < 70 then 0x4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c4ab695652ac25574aac95552aa25534aa495452a8254f4a9c95352a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a else 0x4b7a96f12dda5b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c) else (if page < 72 then 0x4c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f6a5ec4bd697a92f4a5e84bce97992f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d24ba297412e7a5cd4b9897212e3a5c64b8a97112e1a5c24b8297012dfa5be else (if page < 73 then 0x4c9e9939326a64c4c969929324a6484c8e9919322a6444c86990931fa63e4c7a98f131d26384c6c98d531a26334c6498c5318262f4c5c98b131526284c4e9899312a6244c449885310261f4c3c987530e261b4c34986130ba6164c2a9851309a6124c229841307a60e4c18982d30526094c10981d3032605 else 0x4d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c26774cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc999533226634cc4998532fa65e4cba997132da65a4cb0995d32b26554ca89949328a650))) else (if page < 77 then (if page < 75 then 0x4da49b4536826cf4d9c9b3536626cb4d949b2536426c74d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b34d649ac535826af4d5c9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a2693 else (if page < 76 then 0x4e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b9137126e14dc09b7d36f26dd4db89b6d36d26d94db09b5d36b26d3 else 0x4eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a7424e829d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e4e5a9cb1395a72a4e529ca1393a7264e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a4e329c6138ba716)) else (if page < 78 then 0x4f2a9e513c9a7924f229e413c7a78e4f1a9e313c5a78a4f129e213c3a7864f0a9e113c1a7824f029e013bfa77e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba756 else (if page < 79 then 0x4faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f929f213e3a7c64f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa4f529ea13d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e713cda79a4f329e613cba796 else 0x5030a05d40b28155028a04d4092811501ea039406a80c5016a029404a808500ea019402a8045006a009400a8004ffe9ff93fea7fc4ff69fe93fca7f84fee9fd93faa7f44fe69fc93f8a7f04fde9fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7df4fba9f713eda7da4fb29f613eba7d6)))) else (if page < 86 then (if page < 83 then (if page < 81 then 0x50c0a17d42f285d50b8a16d42d285950b0a15d42a285350a4a145428284f509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541e283b5072a0e141ba836506aa0d1419a8325062a0c1417a82e505aa0b1415a82a504ea095411a8225040a07d40f281d5038a06d40d2819 else (if page < 82 then 0x5152a2a1453a8a6514aa291451a8a25142a28144fa89e513aa27144da89a5132a25d44b28925122a241447a88e5118a22d44528895110a21944228835104a205440287f50faa1f143da87a50f2a1e143ba87650eaa1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d4312861 else 0x51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de51baa37146da8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8ca5192a31d46328c55188a30d46128c15180a2f945ea8bc5176a2e945ca8b8516ea2d945aa8b45166a2c9458a8af515ca2b5455a8aa)) else (if page < 84 then 0x525ea4b9496a92c5256a4a9494a928524ca491491a9225242a48148fa91e523aa47148da91a5232a46148ba916522aa451489a9125222a441487a90e521aa431485a90a5212a421483a906520aa411481a9025202a40147fa8fe51faa3f147da8fa51f2a3e147ba8f651eaa3d1479a8f251e2a3c1477a8ee else (if page < 85 then 0x52e8a5cd4b9297152dea5b14b5a96a52d2a5a14b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aea5594aaa95452a6a5494a8a950529ea5394a6a94c5296a5294a4a948528ea5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949aa9345266a4c9498a930 else 0x539ca7354e5a9ca5392a7214e2a9c45386a7094e0a9c0537ea6f94dea9bc5374a6e54dc29b7536ca6cd4d929b15360a6b94d6a9ac5356a6a94d429a6534aa6914d129a1533ea6794cea99b5332a6594caa9945324a6414c5a98a5310a61d4c329845306a6054c0297e52faa5f14bda97a52f2a5dd4bb2975))) else (if page < 89 then (if page < 87 then 0x5450a89d5132a255448a88d510aa20543ea87950eaa1c5436a86950caa18542ca85550a2a125422a841507aa0e541aa829504aa07540ca8155022a0353fea7f14fc29f753eca7d54f9a9f253e2a7c14f7a9ee53daa7b14f5a9ea53d2a7954f229e353c4a7854f029df53baa7654eba9d653aaa74d4e8a9d0 else (if page < 88 then 0x54eca9d1539aa7254e2a9c1537aa6e54daa9b15352a6954d0a99d5332a6454c6a989530aa6054bca97552e2a5b54b4a96552c2a5754aaa9515292a4f549aa931525aa4a5490a91d5232a455488a90d5212a415480a8fd51eaa3b5474a8e551c2a37546aa8d1519aa325462a8c1517aa2d5458a8ad5152a29 else 0x66d2ad858233343694cccad9aa310f5d50d24da01307065d2d049837304f6388cb2d851b27b5550aa955522aa35544aa8154faa9e553aaa7154daa9a5532aa6154baa96552aaa51549aa925522aa41547aa8e551aaa31545aa8a5512aa21543aa865508aa0d5412a815500a9fd53eaa7b54f4a9e553c2a77)) else (if page < 90 then 0x6676bacdaa633fa5ffcb6c55a4b12a6a08be5999d32485e1ed5899da333862c0acf55b32c5462f2b225713325b5682c9917f3ac536894cca5947316a65decd65a90b5486570c5dd76834a0606cc8f1a67aecd6952b0a5852b127697cc43981a2b885f3aaf5d83a342f665ec4ed9663060604cc25daa6b2bc else (if page < 91 then 0x59f8bb715f12cf160aeada973932b45ad8c3b18602ce7596ab765764b3fb69aaaf217d73502619ec38996fb16c615cc92d7c7af905642d0dd9b8afb265a6d4ed61533206208cfb97f2b07d599cb64560cb3066666d2496d232b55880c35d8b5adf66404d16191033586930c7c16b830f46530d5296e7b33d else 0x178d2c175f8cc1e97662d675a7abf11731b13764a8d0e576cafc25764ad4d9a62e0f6442b87da962d0d5864be4572b2e7557c8b99972f2d325d04afe989fb07b)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11023 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-11023)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 34, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5858) : wantedMask i=outRhs i := by
  by_cases he0_46 : i<2944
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
    · by_cases he23_34 : i<2176
      · by_cases he23_28 : i<1792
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
        · by_cases he28_31 : i<1984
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
      · by_cases he34_40 : i<2560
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
  · by_cases he46_69 : i<4416
    · by_cases he46_57 : i<3648
      · by_cases he46_51 : i<3264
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
        · by_cases he51_54 : i<3456
          · by_cases he51_52 : i<3328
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
      · by_cases he57_63 : i<4032
        · by_cases he57_60 : i<3840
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
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
        · by_cases he63_66 : i<4224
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
    · by_cases he69_80 : i<5120
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
          · by_cases he71_72 : i<4608
            · have h := outPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · by_cases he72_73 : i<4672
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_77 : i<4928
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
      · by_cases he80_86 : i<5504
        · by_cases he80_83 : i<5312
          · by_cases he80_81 : i<5184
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
        · by_cases he86_89 : i<5696
          · by_cases he86_87 : i<5568
            · have h := outPg86 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
          · by_cases he89_90 : i<5760
            · have h := outPg89 ⟨i-5696,by omega⟩
              rw [show 5696+(i-5696)=i by omega] at h
              exact h
            · by_cases he90_91 : i<5824
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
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
