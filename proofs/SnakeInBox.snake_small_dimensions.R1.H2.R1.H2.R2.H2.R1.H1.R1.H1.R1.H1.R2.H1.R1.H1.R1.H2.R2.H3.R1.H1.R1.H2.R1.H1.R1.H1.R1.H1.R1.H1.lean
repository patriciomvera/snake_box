import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3500cf03380cc032c0c6030c0bf02e80b202c40af02b80ad029c0a202840a0026809502500930244090022c08a0224088021c062018405c016c059015c055015004c012c04a012404701180450110043010804100fc03e00f403c00ec02e00ac0280094024006c01a00640180058014 else 0x668199065c19606501930648191062c1850608181060017b05cc16e05ac16a059015f0578157053414c052c1450510143050414004f813b04e813804d413104c012f04b812d04b012a0498124048c122043410c042c10a04241080410103040410003a00e703740db03680d8035c0d5) else (if page < 3 then 0x8f823c08ec23908e023508d023208c022f087c21d086c218084420f083820c082c2050810203080820007fc1fe07f41fc07ec1fa07e41f807dc1f607d01f307c81f107c01ef07b81ed07b01eb07a81e5078c1e207801dd07681ca07241c707181c4070c1c207041c006fc1be06941a3 else 0xb282c90b202c70b182c50b102bf0af82b80adc2b60ad42b40acc2b20ac42b00abc2ad0ab02ab0aa82a90aa02a70a982a50a902a30a842a00a7c29e0a7429b0a682980a542940a4c2910a4028e0a342880a1c28209bc26e09b026b09a826909a0263098825d096c257095824d0920243)) else (if page < 6 then (if page < 5 then 0xdd83750dc436e0db036b0da43680d943630d883610d8035f0d783510d3c34e0d3433e0cf43360cd43330cc03270c983250c903180c5c3150c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be42e20b802df0b6c2d70b582d50b502d30b482d10b402cf0b382cd0b302cb else 0x10cc43210bc42d10b042b106c416103440c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f30fc43ef0fa03e70f943e40f7c3de0f703d90f603d60f543d00f283c90f183c20f003b80edc3b60ec83b10ec03ad0eb03aa0e7839d0e703990e5038b0e283890e203870e18378) else (if page < 7 then 0x13284c913084c113004bf12f84bd12f04bb12e84b912e04b612d44b312c84b012bc4ab12884a01250492123848c120c47e11f447c11ec47a11e447811d0462117c45e117045b11604551144450113c44e113444c112c44a1124443110844010f843c10ec43a10e443810dc43610d4434 else (if page < 8 then 0x1670595164c591164058f163858b162458015fc57b15e857815dc57615b456c15ac56a1538546150053e14f053a14e052a14a05231488520147c51d146c519145c515144850f143850d143050b142850914205071418505141050013b44ec13ac4ea13a44e813904e2134c4cd13304cb else 0x195c6561954654194c652194464d192c64a192464818f863218c463018bc62e18a8628189c626189462218846171854612184460d183060b17f45fa17e45f617d45f417cc5f217bc5ea17a45e317545d117405c817145c4170c5c216ec5b616d45b416cc5b216c45ae16b45aa16a45a8)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1d707591d407331ca87291ca07271c987251c907231c847201c7c71e1c7471c1c6c71a1c647181c5c7161c547141c4c7121c4470e1c2c70a1c1c7061bf06f21bc46f01bbc6ee1bb46eb1ba46e81b9c6e51b8c6b61ad46b41acc6b21ac46ac1aac6aa199c6641988661197865c1964658 else 0x1fe47f81fdc7f61fd07f31fc87f11fc07ef1fb87ed1fb07eb1fa87dc1f687d91f607d71f587d51f507d31f487d11f407cc1f2c7ca1f247c81f1c7c61f147c41f0c7be1ef47ba1ee47b41eb87961e547941e4078f1e3878a1e247881e107821dfc77e1dec7791dd87631d887611d8075f) else (if page < 12 then 0x23c48f023bc8e5238c8db235c8d623408cf23388cd23308cb22ec8ad22b08ab22a88a922a089c2260892223c889222088421d487421cc87121bc8642188861218085f213c84a2120847211884520ac82a20a4828209c8262094824208c8222084820207c81020208021ff47fc1fec7fa else (if page < 13 then 0x27cc9f027b49ec27ac9e9278c9dd27709d927609d727589d527509ba26e49b726d89b526c09af26b09ab26a89a5268099f267899d267099b2668997265899526509932614981260097f25f497c25ec97a25e497825b89692598965259095d257095b256894024f893d24e08fa23e48f3 else 0x2a0ca8029fca7e29f4a7829dca7429cca7229c4a7029bca6e29b0a6b29a8a682990a632988a612980a5f2978a5c296ca5a2960a46290ca4128fca3d28eca3928e0a3628d4a3428cca3228c4a3028bca2e28b0a2a28a4a282884a1d2850a122844a102838a0d2830a092820a0727f09f5))) else (if page < 16 then (if page < 15 then 0x3900e3e38e4e3738d4e2b38a4e273894e21387ce1d386ce133844e0f3834e0b3824e05380ce0137dcdf537ccdf137a8de83680d9e3650d923640d8e3630d863610d8234dcd3534acd29349cd25348cd1d346cd123308cc032f8cbc32d4cb32a3ca8e2a34a8c2a2ca8a2a24a872a18a85 else 0x44c913144bd12d4491123445d116442910843f90fd43c90f043990e4433d0cd43150c342f50bc42e90b842d50b342bd0ad42a90a942990a53b50eb63ad0eb23aa8ea83a98ea23a70e9a3a60e943a40e8e3a30e8a3a20e8039f8e7c39e0e6e39b0e6a39a0e5a3960e563950e483910e42) else (if page < 17 then 0x47f51fa47d91f247c11ee47ad1e347851df476d1d5474d1d147391c9471d1c547091bc46e91b846dd1b446cd1af46a51a746951a3468919b46651974659195463918b4625188461d18545f917c45e917745d516c45ad16a457d15e457115a4561150453914d452d149450113e44f1134 else (if page < 18 then 0x4b2d2c84b192c44afd2b94ad92b44ac92b04a9d2a44a8d2a24a8529a4a612964a5128d4a1d2854a0d28249f127649d127349c926e49a92654991261497d25e4961254494124e4929244490924148fd23b48e523848d92254889221487d21c48652164849210483d20b482120348091fe else 0x4e5d3944e4d3914e3538a4e2137f4df537b4dcd3724dc536f4da93664d953644d8d3624d713594d613564d553524d3934a4d253454d1133f4cf53394cdd3354cc132e4ca93284c953224c8131e4c753184c513124c293064c112fc4be12f64bad2e74b992e54b752db4b5d2d64b512d3))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x50c14255091420507941d507141a5065418505d4165055414504d412504540f503540b50294075019405501140350094004ffd3fe4ff53fc4fe93f94fe13f74fcd3f04fbd3ee4fb53e94fa13e74f993e54f913e34f893e14f813df4f693d94ee93b64ec53ac4ead3a84e913a24e7139a else 0x53694d953614d753314cb53294c953214c252fd4be52c14af52b94ad52b14aa52a54a8529d4a652914a352894a1528149f526949952614975259495525148f523548c522d48a522547f51f547c51e94795195464518945f516d452512d4475111442510544050dd43550d143350c9431) else (if page < 22 then 0x58b1628589d624588d61e585160d582d5ee57995e557915dd57715da57655d6574d5d257015bf56f55bc56e95b956e15b756d55af56a959f567559a56655925625588561d584560557455a9563556954a5511535549951d546d50654014fa53e14f553d14f253c54ef53a54e753894e0 else (if page < 23 then 0x5ed97ae5eb57a45e8179b5e657985e3578a5e257865e057795da57535d3974d5d317465d117415ca57255c9171c5c6d7195c5d7165c5170d5c257025bfd6fe5bdd6ed5b756d75b2d6bf5ae56b75ad16b15aa56975a2968659c166859856605961653594564e5935649591964558e9634 else 0x623988d6229889622188061fd87e61e587461c987061bd86c61ad86a61a5868619d865619185d616d85a61658566151853613184a61218476119844610d84060f583c60e983960e183560d182660958226081819606181660518136049810603d7fc5fe57f25f917d45f4d7d15f217c1))) else (if page < 26 then (if page < 25 then 0x653194b6529949651d942650594064ed93864c192e64b1925649191a641590364018fe63f58f363c98ef63b58eb63958e363798d863558d263418ce63318ca63218c763158c163018bf62f58bb62e98b962dd8b562c98b162bd8ac62ad8aa62a58a7628d8a06269899624d8926245890 else 0x6991a606979a596961a526931a4668f9a3d68eda3a68d5a1d6859a0e6835a0a6825a04680da0067e59f367c99f167c19ee67a59e567819dd67619d267399c566f99bd66f19ba66e59b766cd9b066bd9a2667998c65ed97665c996b65a99696589961657d95e6565957654d952654194d) else (if page < 27 then 0x7071c1b7065c177059c157045c0c702dbfc6fc1bde6f75bc56f0dbaa6e81b9c6e65b856df5b6d6d99b636d85b5d6d71b5b6d65b516d3db456d09b3c6c89b1d6c4db026c01afa6bc9af06bbdaee6ba5ae76b89ae06b75adc6b55acd6b29ab36ac9ab16abda9a6a61a8a6a25a7369a1a65 else (if page < 28 then 0x7485d167449d107419d0273fdcfe73edcf573b1ce87395ce47379cda7365cd87349ccd7321cbf72e1cb772b5cac72a1ca37285c9f7275c9b7269c997259c8b7229c857201c7271a9c617179c597161c51712dc3e70e9c3970ddc3570cdc3070b5c2c709dc267095c237089c21707dc1d else 0x78d5e3478c1e2d78b1e1b785de147831e0a7811e037809dfd77c9de77785ddd7765dd87759dd37745dc97721dba76e5db876dddb376c9db1769dda6767dd9e766dd94764dd91762dd877611d7d75edd7a75ddd7675d1d7375c1d6e75b5d6a75a5d64758dd567549d4c751dd3f74c1d29)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x7d8df627d81f5f7d71f5b7d61f567d55f537d3df4d7d19f417d01f3c7ce5f367cd5f347ccdf327cb9f2c7cadf287c99f257c89f1d7c71f197c3df0c7c29f087bd9ee97b6ded97b5dec77af9eb97addeb57ac5e9f7a55e937a3de8a7a25e877a15e7a79c9e6d79a5e68796de537921e36 else 0x82f20b582d20b182be0ae82ae0a4828e0a0827609b826a091822208681fe07d81be063815e05581520508126048810203f80de03380c202a808201f806e01280420037fd9fed7f99fe27f81fdf7f71fd57f21fc37f09fbb7e95fa17e71f9a7e65f977e45f8c7e29f887df5f747da5f66) else (if page < 32 then 0x87d61f487ca1f187be1ec87ae1e587921e387861e0877e1cd87221c4870e1b786da1b586d21b286c21ad86aa19e865e1958652190863e18e863617e85de17385ca17085b2165858215f857a15584fa13784d212a84861198452111842e0f883b60eb83820df833e0cd83260c483060bd else (if page < 33 then 0x8d4e34a8d2232e8ca63288c5e3168c3a3078c0e2fd8bd62f38bca2ee8bb22de8b5e2d68b562cb8b122c38b062a98a462908a3e2828a0627e89ee27889da27489ca2638966253894a2498922246891624388f623b88de23288b622a88a6227888a20e883620c882220087fe1fd87ea1f6 else 0x921647f91fa45f917244d912e43390ca4228fea3f88fde3f68fd63ed8f9e3e48f8a3e18f7a3db8f6a3d68f463d08f3a3cc8f2e3ca8f263c58f123c38f0a3c18efa3b98ed23b38ebe3ae8eb63ac8eae3a28e8639f8e7639c8e3a38d8e1a37b8de63788daa3688d7a35d8d7235a8d5e355))) else (if page < 36 then (if page < 35 then 0x98e663198be62e98b662c97e65db974e5d296b65a89656594964e591963a58d963258b96225869612583960a57c95ea57695d657395c656c95aa566958e561958255a953a54d951254394fe53e94f653994de53394ba527945650b941250193f64fc938a4d4933e4cc932e4c7931249e else 0x9e1e7579d5674b9cde7349cbe72c9cae7279c4e70b9bba6ec9ba26de9b366cb9b266c09af66ba9ae66b79ada6b19abe6a59a6a6979a526909a1a6859a1268299ea67999d667199c266f99ba66d99b266a99a66689996663998a660996a6569956654994e6529946650993e64a9926647) else (if page < 37 then 0xa4fa939a4e2933a4b292aa4a2926a44a911a44290ea43690ca42e908a41a905a40a900a3fe8fea3de8f5a3d28eea3ae8eaa3a68e3a38a8d9a35a8d4a3368c9a30e8c2a2fe8b8a28689aa262893a24688aa20e86ba18e862a18285da172835a0b682ba0aa81ca0128039ee279f9e4a789 else (if page < 38 then 0xa7be9eea7b69eba7aa9e8a79a9e4a78e9e2a7869e0a77e9dea7769daa7629d6a7529cca72a9c9a70a9c1a7029b9a6e29b6a6d29b3a6ca9b0a6be9aea6ae9a9a68e9a0a67a99ca66e998a65a995a64e992a646985a612972a5b2969a5a2966a592959a55e955a53294ba52a948a51e943 else 0xa962a52a86aa03))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2436 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 4, refAt (2432+i.val)<10841 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2436) : refAt i<10841 := by
  by_cases he0_19 : i<1216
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
    · by_cases he9_14 : i<896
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
          · by_cases he12_13 : i<832
            · have h := inPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases he14_16 : i<1024
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases he21_22 : i<1408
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
          · by_cases he27_28 : i<1792
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := inPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases he34_36 : i<2304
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5787, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2436) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5787, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 342807086249879053 21607033736865289 82967968690149510 341506200813241374) (.w4 89449048517971658 264245086231273350 342671043298923354 109989733918252745)) (.seq (.w4 89449130011593862 182476605496827782 174313629513618494 342209888171136210) (.w4 63940457278678506 61723750496927746 266068471724576258 180079184990643726))) (.seq (.seq (.w4 264239962456527878 217370182607250762 88604670861841242 342213654941208158) (.w4 110974952301073618 296045135982929419 184157526825043862 213719370406372622)) (.seq (.w4 227508753556120914 96336041334998650 337147015093485570 283939233586415170) (.w4 72272430563534346 182471644836468922 125191568780104702 188526024104940382)))) (.seq (.seq (.seq (.w4 37086817229280482 123789042950674466 217232262543378902 339957126484928006) (.w4 342665919402941782 192890917765063305 66922395868144006 174590178181186794)) (.seq (.w4 301992785268251990 291262324562659153 340380219370578094 72320866264158) (.w4 61714400424568054 126459675196720998 220891317212750214 68612057554688774))) (.seq (.seq (.w4 217232262543386122 180074748393490902 267336187200345094 127302781574126934) (.w4 342209888214915106 190181984333407722 84374256937798282 125191500060365818)) (.seq (.w4 126181601841587646 318563433748730770 252556315602521974 182469020807533666) (.seq (.w4 335878079931159558 97330347865871194 123217352844286987 84377443703531018) (.w4 68331132436287350 342488846296226826 339957126484927978 68753654199788775)))))) (.seq (.seq (.seq (.seq (.w4 233419173986639562 301994150929699906 187538220430069509 136029871458395399) (.w4 339529536437034542 63967161995034642 333478524537734930 234683483551242958)) (.seq (.w4 301956230706301578 332355308974573414 113652099796766582 72834401252609150) (.w4 252555508154304562 125191568779709962 335878079923688286 174310012981022242))) (.seq (.seq (.w4 136596154505697362 252598981893891590 58482067851386945 47790635880227466) (.w4 136589552942786058 66922026654836230 222720805553904982 82690702575470614)) (.seq (.w4 342209888214915106 252562088266769898 125477174294455626 336999135215032454) (.w4 198231627953145758 222720805522184682 219064534451030038 342488846496507390)))) (.seq (.seq (.seq (.w4 66922026796782802 335878079996305286 3597465701684058 94931385247796938) (.w4 283662010782390682 283938563572828782 264240207277136906 136588702581073226)) (.seq (.w4 341509890162370054 236370052920550919 220798115717966 58337473752399874) (.w4 54959340032296514 133216697947727210 342487381677902306 174447937352570914))) (.seq (.seq (.w4 174313629513620910 341509958911202514 315324117874353598 337032369442590182) (.w4 53974504247987889 187536489329665386 339961825179146322 56229958971759166)) (.seq (.w4 264243299545982470 72798187222279498 132373428457637782 304494698011495830) (.seq (.w4 264240121375432946 187679193992865098 339957126334584034 258325491740745783) (.w4 285628173636673922 45670730211067738 315331961417302030 174447937460045310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127307432885558702 48485402792365466 174731224862885022 264243299545974334) (.w4 335562211922355530 300410690924645782 54958086133195094 56226668907405366)) (.seq (.w4 188101406412185478 339958088352994514 43850149679532302 174313629513614690) (.w4 174731224862885022 122381692611700230 300265160255808726 127302781377913166))) (.seq (.seq (.w4 339961825179146322 332492412928722274 174736043767962174 290170836246404438) (.w4 112521715839999369 321806053271079862 126172822886747630 179797709966614582)) (.seq (.w4 187538220293755974 342495052724246610 290175959882074606 112521715839999369) (.w4 321806053271079862 182612378131698682 335629448567657686 122371394620165873)))) (.seq (.seq (.seq (.w4 54255695478333542 335592370222997430 127302386286792194 184306115812857938) (.w4 335878079806244062 184584429414323034 56368093856994150 217232351913027070)) (.seq (.w4 291827422004055626 219063228648588482 43850102434244094 174313629513614690) (.w4 174731224862885022 290175135466071558 299992052067409069 342769883182468646))) (.seq (.seq (.w4 72833744227862534 321806053271079862 51589006235206974 290130347319428390) (.w4 41589648026706686 184578553905486398 219060389877585014 341503280351743386)) (.seq (.w4 182612378129337890 264239958115685222 187679193992865098 341545074528163042) (.seq (.w4 300408281443277093 89446806484230486 335878079877680650 188382851382711130) (.w4 112521844699768298 179938365982705558 320673586359502830 182617265809331218)))))) (.seq (.seq (.seq (.seq (.w4 299983663958631935 255794458107547110 299561657429855930 266489138007183026) (.w4 342488408094743082 94225928468504454 68331269742331806 125468912130007962)) (.seq (.w4 179934272623026102 264239958169162742 180783031293650250 122522405668066514) (.w4 174731224862889078 134625279903311359 112664398908957930 128707162763630622))) (.seq (.seq (.w4 55944889199955702 270006183787826694 493889067353558 125191568779716094) (.w4 188382851382711138 184440217576744382 174313629513614558 174731224862885022)) (.seq (.w4 182051352367638015 322925227487725782 120403195547819902 68331265474104510) (.seq (.w4 73396822886647718 89445410619066394 188528115761484866 339956920182969558) (.w4 81560374650676714 493889278216263 285629062679432778 80158656241803990))))) (.seq (.seq (.seq (.w4 174447937359909954 264235972441089470 236369881017951562 341503628088120446) (.w4 14992624022031986 134478778277109002 131388592534130214 89020501106169342)) (.seq (.w4 115055102412918214 283945074743248918 315331497458862150 173604968379125362) (.w4 122371394305725618 187538443632840166 184299480088389054 174313629513614558))) (.seq (.seq (.w4 174731224862885022 124062606515935787 68469353076820274 53276361631269706) (.w4 332492851273338610 217230643419480154 182471644889550410 188382881440011266)) (.seq (.w4 187683222793422182 270005462136067142 186134616216765626 41591748499018962) (.seq (.w4 174731224862885086 45669330053693502 285628122039386398 264241826628568414) (.w4 184301064775607626 156715958694743791 17405014 0))))))))
def a0 : List (Nat × Nat) := [(2435,11115394364876911288525962305888401),(2369,8844130916495762326479481562841140),(2394,326705302461420623474304179388498368135179),(2384,596758433602596301399836180643),(2426,106113811865677),(2433,4178456185445698824602349186695180),(2431,3914935905907520895675441137426446),(529,5172611194366796662525002324221982),(1674,477897449451601671834374348815),(955,5172492346380627559778383452282926),(132,17450945)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 158123294925324817 159671355759071518 160937950205776106 162626765707612362) (.w4 163752618371387562 164597000352632954 165722857310589010 167130193540747310)) (.seq (.w4 168678280144162830 169944887476031470 170789295227211742 171633702978392014) (.w4 172196644342408106 189507333935665078 121390368096980894 209214941691973518))) (.seq (.seq (.w4 162063781264434606 153615589355491314 49752216155652954 333344023551869778) (.w4 285491503591924970 174589898860467270 188382872857941050 161365952305893846)) (.seq (.w4 182331044873573590 139969172433998258 182751891551883142 71990133981222) (.w4 21181058608210378 353770056253454 174445592403707150 236369155142653046)))) (.seq (.seq (.seq (.w4 186134620674397310 187538022863281494 238659472254510526 147288410935594593) (.w4 150382565553934446 152634446974619842 154323339786260726 183315215144521966)) (.seq (.w4 156293583021084878 157700910661046446 159248980084854910 160515574531690582) (.w4 161922915056685106 162063618186743822 149535099694551026 29626162608804110))) (.seq (.seq (.w4 188241899131962194 159390529342738902 125194236103431394 30228695254113622) (.w4 82271217596173969 183453555960777022 143482790956174738 142360322553876454)) (.seq (.w4 141515872020008902 144752791134343082 179939263586439054 188382881440011266) (.seq (.w4 339957130611461530 139687444143607690 164316019296506954 166567879241306698) (.w4 167272069212213870 170086432417845926 165301753059284226 41591748433876026)))))) (.seq (.seq (.seq (.seq (.w4 17807765487420638 353770278949894 294215595932845326 174731224862888802) (.w4 48352043928715278 174449436446235990 129518800946140278 180080245710981810)) (.seq (.w4 271697794128516102 84515264947359302 122236107194435482 167976512424322214) (.w4 320540051634986910 1342523194938582 71668223246766 43840996902117834))) (.seq (.seq (.w4 353770033446974 186134620528248078 294215595931407570 174731224862888802) (.w4 48352043928715278 174449436446235990 168007865827660918 247772396458544717)) (.seq (.w4 122236107194435482 182471279887063802 42581330290611414 41591748465852418) (.w4 45669330053694686 184301064658296758 174731224862884346 335878079934439886)))) (.seq (.seq (.seq (.w4 98315510284358490 127446249431599374 336865462801075918 20485969774444982) (.w4 124062799750433250 98307624771981990 315326180327499242 52566098409882782)) (.seq (.w4 187538383611298298 134483648870950334 174731224862888802 48352043928715278) (.w4 335878079980578302 182471778074825562 106474522141825663 82263589595712366))) (.seq (.seq (.w4 265789423401242218 123082155581836786 217228362708094574 127022865477346770) (.w4 179936982720127146 174590349883282498 48628639955490030 182612618778452430)) (.seq (.w4 42581330140271634 187538383611166722 43840996902118846 2186763443313214) (.seq (.w4 352150853582862 342204678523258126 174313629513620010 342731276852859742) (.w4 82264779315154130 124060768270753670 284783212025157706 3176740658679678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294218348807130838 10066842969375226 360083617679106 45529168080601102) (.w4 304353535204590866 342208883075260878 43846941058996778 182471644940014718)) (.seq (.w4 125191328261673986 335878079923688286 188382851383104346 283909891699320254) (.w4 139265764388576654 266493759452423146 73115305001556294 68470881946635314))) (.seq (.seq (.w4 182471644845508918 264238454930609210 339957126328558922 308823678225681818) (.w4 317724584717522110 328559910871571222 318144198544135474 283801395251317430)) (.seq (.w4 125191482880368518 123782360090352982 342210631102042926 187543125101445210) (.w4 81984906486425022 288443443056247071 243972290805962182 179942905715041498)))) (.seq (.seq (.seq (.w4 217372789696304118 187543125101450074 68471873255613886 96485721198893530) (.w4 341503769972118598 333374427676742866 340241947209832121 125468877533152994)) (.seq (.w4 136595759166328274 100422024270385010 95918416099483422 135328812511595450) (.w4 220607467140089762 126456338007002998 335878079837438238 243406145548914110))) (.seq (.seq (.w4 341503769662268926 174310013221672146 123077907918528767 61997743645724458) (.w4 220615193553605618 180360582561465298 127019360827020298 341503769772359770)) (.seq (.w4 268008780306781394 9219308657513458 68335177316401242 179797632577117694) (.seq (.w4 122522358281473510 318568721734210547 93665048458895234 136588706881018646) (.w4 21612273406518070 179932975817759494 335878079929193478 235669178578442274)))))) (.seq (.seq (.seq (.seq (.w4 123788995676677610 76275674746394 18516160229348330 193623377191179098) (.w4 32863253877690229 342210631102043518 217373000154546278 341506707546772314)) (.seq (.w4 184862468695069906 174734660872770698 243978304002892355 125191482880364330) (.w4 187543125101448602 298724047607670206 177682992496188662 287607247264089406))) (.seq (.seq (.w4 283903595121804098 68477448980602382 135462807100919670 21609112217390890) (.w4 264239958317800198 139405801735398730 339957126484269610 275077066897165758)) (.seq (.w4 193629016483373310 62001450042724213 290978925704842718 255228094682440978) (.w4 83254881095454190 68893085844179782 72974627605514138 81985494808335454)))) (.seq (.seq (.seq (.w4 182475222732317250 335875348331959302 235669178578442274 297212765702530538) (.w4 71431600635058669 69878257012640374 320672452522477590 290977731556352954)) (.seq (.w4 17100131095879306 179797632766378466 174731164681311238 122517500673592806) (.w4 235669178578442274 123788995676677610 299427713725206042 359804501566274))) (.seq (.seq (.w4 285204522348381370 288583660999480250 17248737108104330 174590186522477030) (.w4 187538022863281494 244778203947541950 105486696808647286 177682378574863926)) (.seq (.w4 288591151257161198 174590427192955910 187678760351636822 139403456599102482) (.seq (.w4 260902493706855914 239613418942175505 113649118975694958 110834266147458094) (.w4 183594143124753210 225852176051282998 0 0))))))))
def a1 : List (Nat × Nat) := [(1674,58337090997509969706344525),(2431,70620409726330075039871582621466468364),(71,2676352151057483191633173007813211146812506123),(2368,12706331382559860835763211563232981115189079247143129206325259),(2253,187856305611484122707185963116456833040395),(1276,1096868073963151613651810656333),(2111,32071195533253740876370375357986349070),(122,27085576302295125717535026167675199531),(1853,262729061273703299002173249070721873059847),(1604,7040633984895912475072881941886256514755725681972903927237625600151912512)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3175254499856245 182469128160483902 264238454923269190 174310013073429718) (.w4 339957126484266874 335878681174805950 117875491485031671 125757154812070958)) (.seq (.w4 220051401833653370 68331428699774846 336296061846624530 179935947912323918) (.w4 96475645074412610 341503769771975506 123787256214916982 335878681258958166))) (.seq (.seq (.w4 317753885024260954 340242303578743421 136032809299551602 317718691836791530) (.w4 179932975794425438 139408546179519334 335878681072569882 136596154349328418)) (.seq (.w4 317197489048984822 58057282816639445 258326741606795958 68332042881273438) (.w4 294919656972164506 51159857580810178 62136114397119778 47222845609936630)))) (.seq (.seq (.seq (.w4 288591151257161198 317160324693562482 44262466464190250 89018679999794854) (.w4 179941947801274862 174590178079478774 180783031444118870 235669178578442274)) (.seq (.w4 297212765702530538 115060904899972889 353929057075798 58337289098304922) (.w4 292663609448009198 179938524865569414 187678768796210242 187543125101450258))) (.seq (.seq (.w4 44268573680543166 288622723874495830 125191383972520833 319862477589255002) (.w4 58476450083185533 238198205486006866 242710335030894598 269023701254867754)) (.seq (.w4 234401824059888826 115056494005000466 78604019799887006 182471644862416946) (.seq (.w4 187678764450387014 139404173756142610 96475645200508394 264238412074389366) (.w4 187538022863282054 56091380866852286 273245645731341162 283663123069477702)))))) (.seq (.seq (.seq (.seq (.w4 279717843415928138 125613557783400030 120973631850751318 236368708593061750) (.w4 72699577954934794 179936664959257058 264239966759097410 139405801735398730)) (.seq (.w4 339957126484269610 308962607694286270 319829891806070094 187540767037522206) (.w4 174310571453261246 335878681320033726 321799924366082335 292672413982202630))) (.seq (.seq (.w4 179941543968185994 187683690824012790 235671558144594962 297211026342875994) (.w4 71009190463347161 265930762136001190 72833782777317278 335590626288143158)) (.seq (.w4 182471645068075930 335873836503471094 339957126334584022 242846170782600602) (.w4 114352862336977118 68331153785686094 226520447208852302 20481253895768186)))) (.seq (.seq (.seq (.w4 107875883992029886 45673307143866638 290983473927095322 174449736953308434) (.w4 188382868562191690 126457952806699490 297167513869290874 235669178531389290)) (.seq (.w4 184200562553202154 268041571000591481 135322189616450214 33012662741836134) (.w4 179943051622029438 123788871194055522 282958039857824226 139409551152451082))) (.seq (.seq (.w4 339957126484269610 174731211977982042 268039891926819071 47780658795971494) (.w4 236368708606299742 264239966756607090 123788995676677450 174310571453252066)) (.seq (.w4 73115305144652915 82975192662347154 282958340323220230 174310013019165690) (.seq (.w4 187543125191102330 71432407050724798 342205296846374942 124060755489392950) (.w4 217372789850444794 125476401498264410 323350880193815574 101128404524144630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 326164732112078742 275075370289269390 122235883791122534 125191328264033274) (.w4 187678760351636910 341503769750082578 139231062178862290 215830806344703874)) (.seq (.w4 326161218859245310 182612382333078158 174313629513616870 139403456649172182) (.w4 325078788396885482 105489462958168197 72694295134019326 94229231043413918))) (.seq (.seq (.w4 95216356306265142 283946543688125806 335878079931159546 97464488278168790) (.w4 213016108170809210 187536871661574178 318563433702204862 243975005346138758)) (.seq (.w4 126455362748355570 335878080063807614 341503769750080958 339957126293428134) (.w4 318534040983246882 94790948403486594 68330934838041366 182609036542281638)))) (.seq (.seq (.seq (.w4 123783940638317910 341503769786518226 100523897784308946 120971183647039214) (.w4 257063737926684534 113649119083044742 110834266147458094 183594143124753210)) (.seq (.w4 198512729232188470 97467211421779918 179936656549547818 264238454930609218) (.w4 217374567825089866 341506707546772314 117559623570887890 119283523572798514))) (.seq (.seq (.w4 116045371424577954 220049576479886702 174313629516500454 101122589383267538) (.w4 68472449651117134 109710599680238646 183594138875923614 182617265725311626)) (.seq (.w4 178247858232531611 10774546290507778 6405649769892790 93670975513232334) (.seq (.w4 180501332926996206 335878079881610574 326161218871694170 90144614176723986) (.w4 97466313534540958 187536871817285498 213045172066526654 333484954363170673)))))) (.seq (.seq (.seq (.seq (.w4 188241710305058134 187536953224140010 124207608025425342 213016498888185850) (.w4 123499652264698882 215829620798989434 121393125519727046 90145829555870362)) (.seq (.w4 112663874937751602 183594143124753210 136588706802115638 182612451144176638) (.w4 188382645224281302 88599972281651066 235670243769653278 309276554717668798))) (.seq (.seq (.w4 128282497695688094 123499635041838202 174313629513614670 339957126295913390) (.w4 338834941415694231 47790403906241562 33148998137486678 339957126286741366)) (.seq (.w4 215965466396632479 90286571487041294 213046945887619126 101126987326102181) (.seq (.w4 188101406361978906 13169294438012114 174313629513622650 338871062255701598) (.w4 60870344729632693 333057218255716354 127019828878449150 188241714516794162))))) (.seq (.seq (.seq (.w4 335878079805592810 187536953134486362 178252783447287230 271834787571367938) (.w4 212447153547837622 124488809193872178 341503769827677398 174313629513614670)) (.seq (.w4 187536652585599918 220891317021116470 309101210623740850 13722100788823326) (.w4 322641574732959294 333483412270944114 129409578859566310 335878080077698258))) (.seq (.seq (.w4 118856048705770330 122940400232504046 215969752821867522 333765454378243854) (.w4 114352862228974798 68330144470469770 101404442093356962 125469745268335578)) (.seq (.w4 113792871643159458 105345259276799026 68471045174266734 182471644881426902) (.seq (.w4 182612451144307710 180787553980845542 139260756367840486 98308900275560342) (.w4 174310013107381662 107498678689009530 0 0))))))))
def a2 : List (Nat × Nat) := [(1604,6021549694788901852582056962318173460352966780),(2272,39879132053257057120298656503995400203),(2431,631402014322988809429056888877),(2010,477897449451601671834239868942),(1702,3914935905907520895666093879033868),(2021,2810156620088407721426398324832715052689891340),(1653,740496804450886165403204805562397199835274),(2407,41873988291226449724742206234082795532),(1740,1718903946462143446986199712535223220017620130202163851788598932578333),(763,188590803420645089386615215133989699754592127951527948)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107498631399541741 286868475370874221 10774546084860874 128282639401164334) (.w4 100279259579881366 114352862266071162 68330148794010442 112523068715109198)) (.seq (.w4 125470763066133654 83531829262489230 283941587266243234 284511172935624046) (.w4 187679009276625838 341503769861755922 217232262543378902 264245009055291946))) (.seq (.seq (.w4 328523211495777610 100423243950400858 120970500643949014 96340534141194106) (.w4 180362133190673642 335878079928804798 220046702186435418 68752348371684682)) (.seq (.w4 217376646508907318 341503769771971418 339956907337782482 13169221438641150) (.w4 174313629513622650 115907176694850907 98310652671760518 230747777296311642)))) (.seq (.seq (.seq (.w4 335878079928800262 174310013107375710 339957126484266874 101123491106429859) (.w4 336435966163098530 230742052328113386 264240138555428206 139405801735398730)) (.seq (.w4 187539332636026346 178252783450957246 271834787571367938 212447153547837622) (.w4 100279289532455730 283660537584624602 101545600502009182 68330973419867298))) (.seq (.seq (.w4 121389362977769382 283940109765773334 33153967193397434 139268427319548026) (.w4 182190247324228514 217374567825085510 47783081296596858 235671532260494942)) (.seq (.w4 335878080077698258 58900276556174170 290983474037064978 232150316123103454) (.seq (.w4 68331755111260030 73396823087318950 336437215990981998 174449689706437538) (.w4 188382868700208470 341503769821648930 187539332636019158 84344025691399614)))))) (.seq (.seq (.seq (.seq (.w4 94930002309614926 275078505666251474 122235866772078678 88600878322227866) (.w4 182612395309340682 235669178578441062 239651132965201386 169070484661281493)) (.seq (.w4 168538251326981690 166286434331595422 164034561500975714 161501217989530154) (.w4 160094062147080894 158827454815474398 157139184774353654 216673865357005566))) (.seq (.seq (.w4 257060168701254150 117869740448748030 184723646547692702 320534601217543094) (.w4 156439294236238746 154605712412971342 151649288852410642 148975199262019782)) (.seq (.w4 146160363592814710 144049228250550314 142784897251086314 142499157341834422) (.w4 96479888395799338 129412452318520146 141656115332457390 141374498711086422)))) (.seq (.seq (.seq (.w4 159389455728713922 44270601187168166 140249380618964890 173743429485267014) (.w4 130819766774202854 184021505322195518 123789064485014934 158688151827454618)) (.seq (.w4 179797709966613034 182615603652006918 182190006736850406 264239966759227266) (.w4 188101380688127306 180782206672901330 235710530523702718 196681071651005273))) (.seq (.seq (.w4 44413052244269738 237499831229422934 78431968679760742 73819894375064638) (.w4 47648398393444538 124766727874613110 133213352358124886 251401099550856402)) (.seq (.w4 251465187777382582 341922159633703769 123080935946789030 267336346218994666) (.seq (.w4 237499831162701038 231867535586038630 3450201083547110 81278899785633482) (.w4 320111121767540042 108447879444893562 105908067465890030 68612401271213866))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187678957905972150 339957126286742598 316731158777333839 275077062602335126) (.w4 68611705478383694 179797632788270006 187678764496524358 244117237394773010)) (.seq (.w4 3453387984144686 81278899785633482 320111121767540042 187536652773953402) (.w4 74844351650014654 296322809765370001 14148144205207578 135328812500191910))) (.seq (.seq (.w4 139265764420949646 231865117361774122 98307616185585354 125191555897168890) (.w4 126462883472803054 341503769957436794 187536652618635870 109707004697447222)) (.seq (.w4 316028553622523006 339956722641738282 284219815403227215 280426659193100910) (.w4 139266786450538594 34983245247219574 45257318100173354 139119009386922006)))) (.seq (.seq (.seq (.w4 273101270105129138 337418538627964786 115060346420929658 125191500060363054) (.w4 335878079802446690 187543125101454218 174310013126256062 74844351650009958)) (.seq (.w4 283244410956087457 337454667778688026 327042730813498069 174311962994483257) (.w4 290274800187908155 335029840978713378 51161012842203034 244109175901456690))) (.seq (.seq (.w4 337428344027153006 136595711817876506 283663264812309590 68330221777128046) (.w4 182471644888893518 182612395309339638 335878079802445286 187543125101454218)) (.seq (.w4 174310013126256062 74844351650009958 78466947162037 234961243261699506) (.seq (.w4 296326610915632510 230741197494886270 21892129261685038 180360586907952506) (.w4 44408001304663110 237504886267782026 3308789232505702 174313629513613706)))))) (.seq (.seq (.seq (.seq (.w4 82827617825891707 283240803349629578 180783031301380350 174313629513614574) (.w4 139403456643537502 244154732592571882 275079519417999285 40472333724615862)) (.seq (.w4 41026358736127166 70375187350702 244109347503931570 3307754345008938) (.w4 174732225439794510 339957126328684006 264241826604188910 101227722510771530))) (.seq (.seq (.w4 82269615448329426 132090042125716142 180079116271160930 188382881585107974) (.w4 232815092435330494 133491988367215286 3311409167535726 225116237875842502)) (.seq (.w4 204985670373940998 5701167712509434 302102182067504486 187538031302872550) (.seq (.w4 264235989767366078 4575237696726346 74807608130601038 336616079990920038) (.w4 2191303296618097 45670768818196210 125471557796176070 68330922046331990))))) (.seq (.seq (.seq (.w4 179935406527547290 174449689704469570 299987580730418622 174731224862883918) (.w4 264238454980027158 134758428037686602 320502235672159582 323354131344336042)) (.seq (.w4 174449689657673990 184306115663172822 184584429378150734 125193188109128550) (.w4 74807294690663766 3352937400045302 217091361878380181 188523361230462726))) (.seq (.seq (.w4 264235989765919978 2744520771708234 316031362475694654 42719860263390871) (.w4 5840607914427654 184301064729854114 285626734806729919 125194236094907578)) (.seq (.w4 330839920085767006 68613354634814361 217651919546163126 295487193697685214) (.seq (.w4 130111909041603914 128712222146494846 299992227883459770 184584429379846222) (.w4 316027385233740918 235705440995056170 0 0))))))))
def a3 : List (Nat × Nat) := [(2395,4746393366420045648059061512822813),(2390,403616208328739122369136025629),(1768,5131927527173693234897097331417147),(2229,8397548991527636887231121878794270),(557,27119568461210319660053712989640970280189550211790137138348060),(2397,240183641620323354262487834638),(303,10072408706336787374092),(2350,2190765185682190437698386272567307),(1674,35561149263220346873739357466617610317)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 264239958115686953 180783031293650250 328139058940585406 283939976635419030) (.w4 300414620795604486 182610720149414810 174313629513616870 339957126334584022)) (.seq (.w4 4577707360062914 44443194322000446 132226901207750733 49757327197283570) (.w4 85783354074533366 188523369820263426 264235972384855274 236368751441552714))) (.seq (.seq (.w4 106611282554328190 187536523702900750 49761152932488638 124062782751055750) (.w4 43846919862031570 174313629513614526 493889233289346 174445472144622866)) (.seq (.w4 174731224862889078 77620347879858035 321940245289965490 81278229846235966) (.w4 180782876680459258 70160045368609126 216668719906491350 110410816736660338)))) (.seq (.seq (.seq (.w4 339957126269572158 244358821917560326 200062293334231730 179941544207911990) (.w4 320529769429798374 339956920177857750 202736189594470758 45669330044259846)) (.seq (.w4 236374236114919350 264235972432172158 139509393085244746 109992207753354310) (.w4 49757327361510822 82827866694030978 112803379771807042 180360591127284118))) (.seq (.seq (.w4 264235972384859626 4577707302921546 320534962103065150 339956920177857750) (.w4 285628126334485718 98027494069441374 100418287537260623 81279591139451882)) (.seq (.w4 82271217517006506 335875588847768578 341509890163152110 224831855071765747) (.seq (.w4 342488532910283114 332780416249569626 98025943478503734 235675346305750226) (.w4 299982096323904702 42860821030569182 44411394254766094 41591748354052958)))))) (.seq (.seq (.seq (.seq (.w4 264239966760933950 74845803216971082 131107422432731013 335878079773607302) (.w4 341509890162365274 42861331929438762 44411394254766094 184584429547230046)) (.seq (.w4 227758597124592486 216669055051303058 128426954680900386 84516003625110338) (.w4 68754100660145774 242290038255716250 243549219603029490 123925081708762114))) (.seq (.seq (.w4 330807205188016682 320530967890952322 339956920177857750 45669330043606722) (.w4 184301064654626742 184584429414321638 174313629513618278 332819131108106098)) (.seq (.w4 342488532896259973 48632823371080926 74812130633125758 42855894687489906) (.w4 285628126334484542 179933018756809966 341509890162365278 236369880896443510)))) (.seq (.seq (.seq (.w4 125195150777586814 44443181578001750 285626803521520921 268889105785756974) (.w4 332496171237052286 48628880577996294 179936836796749854 184306162914104158)) (.seq (.w4 316028712625576018 299992051969492206 174731224862887398 174313629513614558) (.w4 120973580302460127 217229612694965898 48634090213146626 243554889014380086))) (.seq (.seq (.w4 43845450974700766 174731224862885022 335878079877685582 44412322129187674) (.w4 269979822403295786 217228328428438722 191482069753070866 131100945486652586)) (.seq (.w4 332073838252860898 44412322129185218 174447937357422926 235668706287756734) (.seq (.w4 335878079801922678 184584429414323034 308711603127685990 84375206113256674) (.w4 125469358806599574 53560701315909098 55944472323884298 179797709966613266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 180783031293775334 122231777971082450 173182755791372378 219068296638695874) (.w4 184584429378151190 174311443170530150 339958595271860102 101826804031530314)) (.seq (.w4 125471325900578538 98174794372555214 182612395309470714 187678760351636822) (.w4 219063177167049746 236369966757520150 339958595207763070 129696224925885907))) (.seq (.seq (.w4 2744473659057618 184584429416939610 44448284002947942 139263599482314605) (.w4 83255645452835590 73396702658365854 180218084313860098 123925098896233478)) (.seq (.w4 264243299524872934 219067927308084554 217232378539348826 139407914954859286) (.w4 339957126385706474 318146512660038894 317582803405049198 264238454962851530)))) (.seq (.seq (.seq (.w4 316036280305783642 341503769886139270 339957126207576618 317862087948280643) (.w4 240458303300375534 70959341831802 336300623215141274 44267263862440594)) (.seq (.w4 319976324328924282 3592583673218382 243554889008353142 129415312783511418) (.w4 174313629513622338 336337787465303278 128291096247082645 125477153903149314))) (.seq (.seq (.w4 283663853219940638 68330921994165702 82967272742520734 139270007778642226) (.w4 179936656598958182 174590178086818882 219067927308083078 139407914954859286)) (.seq (.w4 317578091992655338 174313629513614574 336056312488598058 244398373094626625) (.seq (.w4 68612104795392406 123921886162388890 3626930312121062 259312952201777009) (.w4 338966556636676282 70697331918458 125473078219443718 243975177262006530)))))) (.seq (.seq (.seq (.seq (.w4 70019771740527394 174447937357416802 283939233615515074 316032715524475330) (.w4 318279288283800454 335878080056856158 341503769771973162 216527566056395986)) (.seq (.w4 122372601349481806 259318522607869295 58343065782390534 290834021843796662) (.w4 283663853222822146 128288944470821486 253120227616688122 68471418846513542))) (.seq (.seq (.w4 180219922378071406 174447937359909894 283939233615515074 316032715524475330) (.w4 341503769886139270 264244326101361494 339957126385706314 174313633764149938)) (.seq (.w4 259319019867702510 274799646389374834 51165453870632710 174725920372228574) (.w4 47789042434380642 3596234345096022 129418533818138882 124488993872880450)))) (.seq (.seq (.seq (.w4 128285912473082714 68331132471281950 123927448246094222 216527565821643494) (.w4 319976324287243598 235675346118974218 341263599557739758 285626739107372405)) (.seq (.w4 341218042707125710 68472003073609198 174452206565656978 283939233615515074) (.w4 316032715524475330 341503769886139270 317578091992646990 174313629513614574))) (.seq (.seq (.w4 265124618357512746 58766184399963317 300967133903258818 265083309250126138) (.w4 44265721968922086 316032715524480902 341503769886139270 317578091992646990)) (.seq (.w4 174313629513614574 336021128116509226 36670570486340975 115903646262169078) (.seq (.w4 139263990314507030 127439851089100810 126320612687807758 85783328138659450) (.w4 86063841284128770 275073506369282458 256219254 0))))))))
def a4 : List (Nat × Nat) := [(1674,869290396533751885),(315,869284345528574029),(2256,869284348817145933),(2387,869284345528557613),(25,1052326111748495458518137331857),(1883,869284345528557580),(1954,353556344698292301869382060802517393576013620945327278313210023493804402664796501052648325542764347424351466966920400018683119878148)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 265082789499182729 129417833924204554 219060583138140994 283947647406252822) (.w4 44406931968035558 180219922483580354 125191328264033286 174313629513618270)) (.seq (.w4 235710530677839058 283939560238815241 182613524847860490 339957126479024986) (.w4 319164631258047978 296754286412899053 325459519112447486 44443348936494770))) (.seq (.seq (.w4 44404342155060437 4724307523738014 184442111384558142 174731095961445230) (.w4 174313629513618274 176284126219801810 119847790744803882 296755063864888446)) (.seq (.w4 174311443296621562 283948257418745046 281271315037529418 68619170196818550) (.w4 335591760176810478 179938267015619482 180783031293645894 237216818561093122)))) (.seq (.seq (.seq (.w4 341503769822037226 221561380470199506 265370178917180926 5841243617171710) (.w4 291263445549122022 139409598448476238 174590177967547554 339957126328556886)) (.seq (.w4 175997591619184106 44269179370543658 335878681169957734 314477924212708251) (.w4 236374081500291234 216530250266256546 283941600265966490 264240138555429882))) (.seq (.seq (.w4 339957126328558922 237220228709028754 338514233139594474 217235909053319890) (.w4 319969619975277014 54967131170475722 123924746651108862 335878079877678314)) (.seq (.w4 341509890162365274 44300889218158082 187536768622333533 129696224925881243) (.seq (.w4 236231669051758870 127016491744433614 258327325737688690 68611627961230542) (.w4 7671612719695470 12596067501802806 642610957585342 320680325377359882)))))) (.seq (.seq (.seq (.seq (.w4 9642117876744326 296753698168573422 184301369727852866 179934526033433498) (.w4 174449449188398142 335878080010064738 187538220293755738 175434658999510462)) (.seq (.w4 123363600630092674 44404342183199239 122378571307098990 70019144643976582) (.w4 112663819088366414 121815337853717610 12183437108780934 44262350269383034))) (.seq (.seq (.w4 180360586905587122 188100972816702806 341509890163152082 44304316546747906) (.w4 316036434729575937 329966254960607362 176284078821282942 335878681169954026)) (.seq (.w4 222692296801715726 70026772507596298 112663819088366414 182612382340025450) (.w4 126176907299458534 283944924469205546 139405977794585930 187534054122530282)))) (.seq (.seq (.seq (.w4 13872955962664382 323492330608987742 68477668007025438 329118054757107614) (.w4 264240207211341122 180783044190999386 54539494149395690 243547574487947818)) (.seq (.w4 283943606118846330 316033278175814986 340946304541853766 236369034985904903) (.w4 244259783296093790 335878079923688518 187538220293755738 237499874029675966))) (.seq (.seq (.w4 221599878320460646 236369245249012198 125195739307769858 175721129017938786) (.w4 174732839601247114 65795365587747438 32441105627554362 14992710902284770)) (.seq (.w4 128291938300533202 123497569099255390 244252000612721522 21892107668229798) (.seq (.w4 243548498078407262 139410221332500102 125191328144762330 187538022796563298) (.w4 44269132174665194 180365341531249054 297423903066629566 132654864607936790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 13866566356771706 174447937359908278 175716271271910742 44265906614506378) (.w4 4865513070726594 44408009949911614 174313784088012266 180083991012120990)) (.seq (.w4 176283954368941446 82939317924469290 131247751748978590 319552995170520518) (.w4 188382881440140698 4859225231134210 236377830840139938 44408400782759038))) (.seq (.seq (.w4 174451308902819306 283944924673284106 264240130114393094 319584979752133962) (.w4 323487361290016953 113366136466638790 316028759657745538 340940643733283706)) (.seq (.w4 179941544072255902 125191568780104702 339957152111207754 44269132128003562) (.w4 299566429204162011 335878079962746478 44272314755912538 235675328860456446)))) (.seq (.seq (.seq (.w4 130817984576786031 283660237019877242 84374222424181570 88600878279894102) (.w4 180079184896789170 335873836503471110 126181580365305042 340938242775778538)) (.seq (.w4 127025699003669034 133918418180705554 127722962445080890 315609622366195446) (.w4 182190182844271282 176277554921278950 14153259536028538 52424725193499374))) (.seq (.seq (.w4 113647826161961310 179801961880292630 105484841406632954 182612618648298394) (.w4 304487323676380694 236368751557284702 175996058314413182 46519102444471646)) (.seq (.w4 184445182289969170 126453984348808074 340938212977349842 335878079923690026) (.seq (.w4 127025699139588954 132651780785507602 120971677434321210 190210793703411242) (.w4 68617409073450518 57915780814015766 13863074290926890 642610922982326)))))) (.seq (.seq (.seq (.seq (.w4 320679968895074314 52426322881881018 285211733666497886 320113045990744306) (.w4 53974504010228502 179936759682764298 174731164682884086 335878079923688286)) (.seq (.w4 187538220293755738 175433129991153086 340978941999518594 235666592896978641) (.w4 237504580117964250 133496115553568262 341509890150044518 283948287534633874))) (.seq (.seq (.w4 329930466270708970 55102976686627422 243549928209843726 176284078833210214) (.w4 44270605501798954 284086528555459914 264241242500173526 341509890150049098)) (.seq (.w4 216570214984520594 125475595075789941 68330140362280066 283940591027692942) (.seq (.w4 182612459617060358 339961653224082918 123785813048763882 112633845815908362) (.w4 88745309609854874 235668775005785574 139550864255028670 259213691234099082))))) (.seq (.seq (.seq (.w4 87055957102109449 299568800028233198 139267654174311934 179942523413012362) (.w4 335878079877682166 187538220293755738 340943757581034942 4715107732330507)) (.seq (.w4 134616883137154698 184586358092274238 53974495508762210 174313629513618278) (.w4 340943757780128978 58907659503769610 94936152659133714 134622436442701962))) (.seq (.seq (.w4 243549928228332866 139545173393347710 180360586905587574 341505238700594022) (.w4 123789025786269186 217232310007957974 129594292659230730 299704482219105765)) (.seq (.w4 123929290812753106 125469071056633866 184586272182180414 174731078781441146) (.seq (.w4 187538022796563298 88599602713929194 216531255238664070 129550514053785022) (.w4 339111128367733290 100279195046709814 180852110 0))))))))
def a5 : List (Nat × Nat) := [(1674,106113811710029),(2235,34229913073647044849713205088413138955),(2344,633874567973812094394538508300),(1254,60755643613014027005165596),(2422,139101174259789),(314,869289297022165069),(1538,106113812004941),(930,869284348750078029),(920,869289846778069069),(1246,869289846777700429),(1379,3738266606289421172969647433950559150618029568048208998630099691029769136487852454421846936354827)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81560374717388929 9228491008442674 83394175248180570 286897538372798506) (.w4 124766680477278286 217376079584366062 243549928256120130 54259655567545242)) (.seq (.w4 217232310007959138 180079107581610454 335875335439717382 339957126341399790) (.w4 175716133775681002 216528364823188362 133209714337682307 340943757780128978))) (.seq (.seq (.w4 125477711268647810 54258380108798730 126181580365301278 44270605267573290) (.w4 133214640848311170 335592370222958111 139545293707609614 283940612332652062)) (.seq (.w4 340943173511611626 335880437917617666 120827331327927742 43839876106362618) (.w4 332496510277977246 264239966760933950 43419192606790490 54544480537739274)))) (.seq (.seq (.seq (.w4 187543125099353210 235705436842829246 13866622125280849 174313629513613694) (.w4 77345172617012714 265503473159706438 340946209971969478 8523682693058334)) (.seq (.w4 207948849730489782 134058524418444650 86345324695329322 51441774744242078) (.w4 351858816912310 52426318882349978 296753698065286494 175993906423865222))) (.seq (.seq (.w4 179797709966609922 267336187200345158 180783044190999790 332496510315861114) (.w4 137154315472015038 264239966905636050 267376465553986394 285626803521520921)) (.seq (.w4 98872241258044354 283940573666416886 137581020571700742 179943257655149926) (.seq (.w4 137431426713457502 125194154461832426 132785917062356310 137154014776072766) (.w4 335880390628156906 126320457944311235 224974718518758158 41593431977432058)))))) (.seq (.seq (.seq (.seq (.w4 130395437001412034 45669330053703106 125195150922424246 174311443252838490) (.w4 267336191504751166 341503701111477086 280605617664496850 276488667966408937)) (.seq (.w4 88180701826977606 270008807822794534 493889075742198 330250298479805714) (.w4 187678764503864386 41589265862956050 299982491462471490 174311443245768110))) (.seq (.seq (.w4 184584429499252826 174735966461300538 341509765750394490 73819563879997223) (.w4 183596170349317274 198091822380289854 86208482749121038 247778216000687698)) (.seq (.w4 137435674439259206 98731129816294634 340096120159145758 41589635352699650) (.w4 132785917148995918 125191315455149278 137154315472016502 335880390628156906)))) (.seq (.seq (.seq (.w4 224975645372420966 123929733106963450 340096119963585946 341509765694951198) (.w4 110834141561263615 68470495628560786 124062787076300678 280564338509157886)) (.seq (.w4 182476532562593750 174449681114534914 267340013870060662 3171913051082214) (.w4 137154315472015038 335880390628156906 265617204876219238 123640316911618422))) (.seq (.seq (.w4 124060252930641334 267445997633211826 110274009291228550 43567836945387014) (.w4 107877614886649870 320538346365455582 80293367857614162 68477797086339106)) (.seq (.w4 99581641000029982 174449689704469506 137435781807019222 137574676625827050) (.seq (.w4 4584063812314606 125195150931600150 184584429499252826 187536888719938406) (.w4 174311443378152894 82939644545934666 126321501569877918 217096743511330458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130393693175881478 340101784963982506 125191491470560706 42715165773599982) (.w4 236372663997373870 341503701102564478 335878080077698258 82265074556703578)) (.seq (.w4 29633352548289990 82824078743119014 45673470415929358 137574831506007018) (.w4 330813115144675254 4856927304484194 17523120947667286 3170787772539214))) (.seq (.seq (.w4 182471644892046570 125191568779842562 188382881434899294 174311443170006134) (.w4 174731224862885022 339957126484266810 82265074640594250 283939972457498930)) (.seq (.w4 96901959369565162 56932508120450434 299988212328891574 188523438539740162) (.w4 58339741340210410 42576910852361810 174448208054124546 174311443170005858)))) (.seq (.seq (.seq (.w4 174731224862885022 335880390628151098 58900276372547050 285628470157706514) (.w4 137433986469142770 84522944457283522 72974610421581718 173187123845862882)) (.seq (.w4 270008807786741838 187677261265310786 132789597725725814 134061676805817530) (.w4 184584429538051294 339957126484266810 174313629513618278 295623248637039458))) (.seq (.seq (.w4 283942076792906950 285628379787625746 69317042098479346 105352333065918598) (.w4 180360586905586018 137154306824408550 335880390628156906 295658129224306110)) (.seq (.w4 283941308241223469 187538443770074178 299534643418305770 110834210508834302) (.seq (.w4 42436203452630938 134052605997161814 137154014776072766 335880390628156906) (.w4 295654817949189303 295623249763440585 68609948715257426 137579985263862550)))))) (.seq (.seq (.seq (.seq (.w4 57072940919622110 329962870457442182 296753698227429838 174590178086818810) (.w4 180783031293648214 132787089597863030 174731224862883978 339957126484266810)) (.seq (.w4 332532871632332106 288023408155107889 76213548519989262 174590178033345510) (.w4 41593247372084446 174731224862883978 339957126484266810 76356836145210698))) (.seq (.seq (.w4 135610351946501622 217937878640825986 330521997864404174 80297594267045662) (.w4 182612378129336298 41593552237040854 137435618596818354 123502525657449990)) (.seq (.w4 14148019570413138 302093020907511558 124065424054617310 174731224862883978) (.w4 316036404770049850 332493963623860702 264235929443438306 127905442800407386)))) (.seq (.seq (.seq (.w4 48494177293770853 323495169483804446 128988865281722266 88885368505696650) (.w4 53974482758602562 41593552238748906 70542694878910 174445454823596426)) (.seq (.w4 341503701111740990 264239966905636050 124065424054494538 127441434926482614) (.w4 88884389047113838 68478432537152850 137430207072370766 294219134786143058))) (.seq (.seq (.w4 45669330005722614 124913237679607286 20344785747117254 291959926055044302) (.w4 184301313891308538 124061876253691582 332500556254348470 302093020941848038)) (.seq (.w4 264235972432040798 236369155044873050 137150419879269502 335874107232949458) (.seq (.w4 2750635841005034 323354530779570966 125194235906952894 41593247372084446) (.w4 137154014776072766 341509765750265042 127897905079164391 0))))))))
def a6 : List (Nat × Nat) := [(2426,12953346125),(943,11544059981),(2347,1228185830017475571396784291917),(301,792729202868871245),(2100,58987291498432022720306118642427330571),(2362,783715956031332429),(2074,6420201111808541040699),(1913,100350251709754564559077453),(908,6530926614448645734464)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 341648712039736085 302093020956528318 184584429538051294 339957126484266810) (.w4 174313629513618278 315999305857176418 299559827980618206 269305339620696398)) (.seq (.w4 42442499857518406 71668095454694 174445454823596426 341503701111740990) (.w4 264239966905636050 42472865180493130 208652043239757909 136163526554223882))) (.seq (.seq (.w4 36944911458438926 272548129967899686 88884389271904018 4859495821544902) (.w4 42581330242373242 174590178198093826 316031315097879774 48628893462757454)) (.seq (.w4 174311443168693882 137154315472014822 335880390628156906 353167925941094) (.w4 285628469973820138 314518726524215538 266494893420252997 300267161587753750)))) (.seq (.seq (.seq (.w4 68330273287376358 71429766623470522 125477257049999262 4856738402345706) (.w4 184584429414321890 187543125099352934 180782623422225750 300304188814857430)) (.seq (.w4 88884814207197973 329967706853281318 126176538034118978 110980672924877074) (.w4 68331269779294110 314481746993030042 4856738402338150 182612378129338082))) (.seq (.seq (.w4 264235972437808342 184584429414323034 187543125099352934 134091694644995518) (.w4 155590101738656085 155027199054516630 153056912845115838 151649580909531618)) (.seq (.w4 150523728246280714 152775553828590126 156997691363889422 148830810938999622) (.seq (.w4 148136323491238482 288160306003776102 136165613935333470 96900979966283850) (.w4 166708015373165542 47080669262193562 125468946243852246 492991391535786)))))) (.seq (.seq (.seq (.seq (.w4 285213812441809046 137579422680817906 53974495659499722 283948313207439490) (.w4 87189539144278806 180501397408386502 189226743719727810 165300000616816562)) (.seq (.w4 160657591941010274 161360244288459794 184441544578372726 264235972417885246) (.w4 236369881030792026 143064031471276038 141938097203515354 140952909014442926))) (.seq (.seq (.w4 139826966156611482 187543125099353214 139687444326196670 134056510122824778) (.w4 43527370921284498 285628044772181642 283662831020609030 316035661570312086)) (.seq (.w4 174447937359909954 174311443170006134 174731224862885022 339957126484266810) (.w4 134056239500830026 230283513970232834 65099036320009690 126174935902262270)))) (.seq (.seq (.seq (.w4 31460294160224166 173460343820191574 43840996952179910 137576227241138750) (.w4 331229834400310022 264235963988381306 45669330005726042 134058082080595894)) (.seq (.w4 53981492004456074 137157738391342914 341509765750265042 341081192339641319) (.w4 86063059403738238 128991377834842038 130402910330228550 492647821812946))) (.seq (.seq (.w4 54255695742308162 180082672555197950 188523185215050590 236369881027253474) (.w4 341503701102564478 132796070519313618 58902377777008354 249177877180622035)) (.seq (.w4 125191487122768246 134062832314293590 249221329556147794 52152012073148329) (.seq (.w4 249176038823231490 334325711196717322 84374346979674450 331651720572372886) (.w4 180079103338940042 180783031293907974 137154315472016506 335880390628156906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134056510075376486 140953965608635906 283944426267512743 137572542037822222) (.w4 48626282126577274 264238935970354346 341503701115016026 132796070519313618)) (.seq (.w4 131488301104303554 266915168689260834 204149371414971778 283939972326426930) (.w4 242987467974845418 269302822624756222 45673251348480014 285630931255754754))) (.seq (.seq (.w4 304495179214294650 186126812306146658 180079116226204846 188523189380518982) (.w4 43845352057804002 236369881017949526 341503701102564478 132796070519313618)) (.seq (.w4 330636829295578850 128985992123845038 264235972577535494 137154315472016218) (.w4 174735966461306346 134056239500823998 335878681339826086 125468851966746087)))) (.seq (.seq (.seq (.w4 105343309467287554 86205648018939386 316028691141174454 174447937440645250) (.w4 174311443170006134 174731224862885022 339957126484266810 123923410913797450)) (.seq (.w4 338235588514877154 109848244822546358 82826543844099998 213713662203726114) (.w4 269305378066212202 188523361230457614 132789597727823082 283939590300045026))) (.seq (.seq (.w4 184584429414322086 125196417757942630 187538022863281494 47790682247767486) (.w4 317434154577362950 341642295533837858 55952774746279750 264235972386037638)) (.seq (.w4 184584429414323034 187543125099352934 132789597999801790 315361828566797762) (.seq (.w4 46804335299208397 42859858751455246 47788617499477178 41589265853779430) (.w4 242983288727831887 136167714327953918 180079184990377938 188101406457929046)))))) (.seq (.seq (.seq (.seq (.w4 184584429414323318 315331626355594086 187543125099349578 136135752259282366) (.w4 496775553426630 270006329591007078 184299561601011282 41593247372084446)) (.seq (.w4 137154014776072766 335880390628156906 315331626363195070 125476745970752251) (.w4 72838391482227626 68470873356700594 224830768395259430 137573933659399322))) (.seq (.seq (.w4 43845351996463866 339957126484266810 304209400709848406 134062080614010378) (.w4 312230272449744574 110272016206340294 316036456263131910 125195618847628026)) (.seq (.w4 174311443170006242 341503701111740990 174735842049201362 315361828566798014) (.w4 314196852922719673 43875055917006926 120826468885404049 137574672459043838)))) (.seq (.seq (.seq (.w4 174731224862892790 315326322229317202 137154001965359558 341509765750265042) (.w4 314235679551850930 125467477353504693 68328413785424226 202879950779256286)) (.seq (.w4 204990497764871718 182612459605788078 41593552231140838 126452777451982758) (.w4 134055822888995250 315326322240589638 137154014776072766 137431611542017234))) (.seq (.seq (.w4 335878080079143650 125476186470847322 184301064655413698 196966004105585091) (.w4 61997429968932314 73398755636873126 279159029716420506 72320846466486)) (.seq (.w4 314200636833210818 110269160303036338 180079107584100786 123784193896682502) (.seq (.w4 140952685659623102 184584429668863814 130402523703481190 174311443412493058) (.w4 335880390628151098 125476126583662058 293308310 0))))))))
def a7 : List (Nat × Nat) := [(2234,4178416565923611344817123127189518),(952,11678277709),(1001,10939637837),(2161,10939523149),(339,21270224066005708559013317074535817227),(2240,89620868849741),(2160,1272640142785636140216999993355),(2151,132502090768461),(2237,2436580455019520091)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45394564059176885 43286422018525614 342492119057367118 130393427124625286) (.w4 125191568782074626 184301060564390750 174731224862885022 339957126484266810)) (.seq (.w4 140952685667886410 297035614271807942 220331068635811614 321798927920335198) (.w4 125477115337974222 176133050431378226 41597082808159634 134056239508431302))) (.seq (.seq (.w4 184584429499256254 187543125099353210 264245009055421458 125191315371664714) (.w4 174766263153529702 174729768817069877 199495391950704103 292984095404400774)) (.seq (.w4 91692563250219545 122797584209874710 34273742501643310 254952628103613914) (.w4 211108391624990 292391072303751210 8938292959191714 217232301273972870)))) (.seq (.seq (.seq (.w4 180501328635435090 184441746506060870 304770808625566934 174731104512968550) (.w4 68471418981489743 325606133120961634 129271547330366178 13866450120412802)) (.seq (.w4 203020134297829758 125332306268591106 66641908881495254 179797632792727406) (.w4 125191500107550570 174731104551378046 111544472469341978 76492914646911378))) (.seq (.seq (.w4 97189172421665846 182612399604306938 123922066642113750 14150355251464878) (.w4 264099714551320422 256638630506599270 128141915041077947 78745191191612818)) (.seq (.w4 240734559829559650 180076607866472710 88738845551432710 174729536810192322) (.seq (.w4 334857841657449958 267757059485664290 61721242021990146 47925060017917734) (.w4 12457220087287282 291124335853371394 125332357810168726 4575315012162774)))))) (.seq (.seq (.seq (.seq (.w4 254955604797497462 325459683385739110 230743349311247354 180642061831312390) (.w4 172619861908721146 111544472469345402 130677693763750294 129270464987334558)) (.seq (.w4 68331269789516158 321806053396521094 187679013558748482 292385913859544082) (.w4 66646981363835622 179942811103601110 180362133055542262 256638652032422910))) (.seq (.seq (.w4 315644630724318054 292391763688629345 66646981363835622 179942811103601110) (.w4 184441746384294902 125191500107550570 174731104551378046 78330374520872015)) (.seq (.w4 78608744379914858 74663687945521202 183594143124752362 123358888977703990) (.seq (.w4 187679013609346042 76494585253401618 130675911339710979 13868837054813030) (.w4 234258701714031954 279020357965909798 492591987230550 45670704691749130))))) (.seq (.seq (.seq (.w4 182612730411418946 180783031248032886 44125302150203866 237920669109396198) (.w4 230743349205869334 180081448340100102 136410965029098342 358992755498534)) (.seq (.w4 281687528242094998 187677265561850950 66643300365177874 125191500107550570) (.w4 174731104551378046 320536778829367127 206679089823286130 37788425914484566))) (.seq (.seq (.w4 178527456262950490 314345995934302210 125895256348230886 125332362106704682) (.w4 4858151493506262 304774811491829334 180362133055539046 180642061953732070)) (.seq (.w4 334044552888947558 126178526519428046 213153048694558090 112662612222741662) (.seq (.w4 68470873385667662 94930406169318498 65937465610014502 291124335853371394) (.w4 256640382905816130 180783044190997994 134336640729814250 129268845552799266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 180362133055543326 81562706872046590 176423381900102775 254772056027894570) (.w4 215094121267454 47923131543260278 66640354137280090 180362133055542058)) (.seq (.w4 4860938997927398 174731104621104874 286477245935682611 63967114986988194) (.w4 70379493197234 291124336127442950 184442102910098558 269027360602490711))) (.seq (.seq (.w4 320819237340383558 68612401125459950 335590626288142358 125468748921250714) (.w4 130675030680602454 182612399604044794 4858151493506262 47924853683457770)) (.seq (.w4 230743349346111066 174731104551375878 230178711482435415 335590626283948054) (.w4 187678927710135226 55354808830071826 247734855138350034 33150780363179930)))) (.seq (.seq (.seq (.w4 63966878719610330 125476312059020846 179934895425397662 180783031292075134) (.w4 47925356182965694 230743349346111066 174731104551375878 100699758218872663)) (.seq (.w4 136447818992260194 124764829282406146 269060406116553798 122234496522060069) (.w4 232717569730481590 179935054331185978 217232258318010842 75752270029329254))) (.seq (.seq (.w4 92959402518056146 10207378587722350 234961518244594054 220891218390880038) (.w4 84515733041121622 188242143793579930 129275592928988606 230743349256853534)) (.seq (.w4 174731104551375878 10387221755660762 68611782649127889 322678962454988698) (.seq (.w4 124907508288392981 92958071284370210 294497104951576862 17670777512074466) (.w4 94930358747991810 10767648426885414 134339561361445674 217232258454455634)))))) (.seq (.seq (.seq (.seq (.w4 180362133055540602 88740318778168318 208334891165617638 136447870557424266) (.w4 289147263634841262 331510373020667418 125467756782756766 71797088395306)) (.seq (.w4 66078301758889450 182613520543450450 180783031303083126 125191500107550570) (.w4 254950059869674622 174731104418860910 196964200264664919 288867523930301370))) (.seq (.seq (.w4 125332220368724010 276377101954258134 10772377133717053 46099737395500463) (.w4 13870530561775022 174729536765231174 180644398293519866 323731651376390934)) (.seq (.w4 280281708165274114 13441377299926822 191338922764340662 230743349312164934) (.seq (.w4 51167721528955918 180362120158840602 256638630502402522 284888809032586238) (.w4 283376781904904974 196935579743360118 84516716554292354 122235798116435142))))) (.seq (.seq (.seq (.w4 283376468297194674 212435573868198 281687476702347278 292387584685310834) (.w4 125893916086703622 125332362106704682 7953521418112522 316027376831496194)) (.seq (.w4 37792257016661846 138845312720896138 180642061882694046 256638630471996262) (.w4 68472226389590899 244391960720248326 126456458069480254 280284959506204119))) (.seq (.seq (.w4 68619466369339174 82263589609211802 217087741267083486 180501328772666702) (.w4 188382881389548614 180362133055539674 180642061953732070 313745298609083238)) (.seq (.w4 71567459076741362 101404442063079318 123497556322885406 182612378131698682) (.seq (.w4 180644398293521254 125476126348518166 82683280914849874 131806909246275938) (.w4 204884098548832282 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1241,1335373),(889,105564055601216),(2081,343025896080414066538892430585973795168267),(1710,184314188215940295289548767381700087332730870086607481646290042897),(1811,328065602115028831950273191423109669322763),(1690,871548477895258300936165236753),(268,328065602074439243061851766438054611910667),(2279,42374030966161286273469390211788300433),(393,13429734148749316948012),(1911,348491517920224332322167849768818578006045),(73,25944497746597623976423530168399641503809447395339),(2292,135709339671621054321885337),(1914,386140336028841707850484102095546644641857861990219787),(469,328065602074439248502017954703885898088459),(1963,5731640005213167754088711979675037357270220811),(1387,5753804621345829562306945848989246417428160523),(56,3163262381584726649198513141080841927351060722246280658955),(2013,4193049218568040042565024918938964092854665295),(220,2765620470220175969707226810715331250677612555),(373,249951858710393755369239551322434687665308056357543947),(357,23295369865183759208735984955224991937053436936225),(1455,108368444666266452380861075349911658591864635684565723726252184959813500899398971433455601828302399571006137837928460)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188382881442371261 44129438363748826 180362133055546134 180642061953732070) (.w4 283627475923964774 213191710281198 52572910151731550 126876381393915282)) (.seq (.w4 125332306270421874 7953229355745442 316027376831496194 37792257016661846) (.w4 138845312720896138 180642061882694046 256638630471996262 276338060540578478))) (.seq (.seq (.w4 121388100487939302 134334080846729070 230743349226445902 180081448340100102) (.w4 100248057650811918 128145295017583570 61995144953660262 95774796563025498)) (.seq (.w4 125191328210160266 37826968997534846 37788331350360289 198377725499215718) (.w4 216447053534110 43277106271815086 125898911111118850 138840240356135722)))) (.seq (.seq (.seq (.w4 178108787092298142 17803440566371498 125193428458079826 254951292525812862) (.w4 9224591416394803 136448725197325230 68471367443482966 50454791371558530)) (.seq (.w4 172622361508253110 230743349312165078 217232258430735302 230320750299911014) (.w4 180077320842580998 245942924014751166 84097390357322850 179935458077772722))) (.seq (.seq (.w4 129271160646079486 222828915365188454 230179892505936126 71285764886699414) (.w4 179939980782536602 42015575637826686 243550323161759882 44130847150771802)) (.seq (.w4 138668713372488550 311948175612780114 125469710971897766 36531168820399894) (.seq (.w4 51307144785890946 122230888760672954 179941290784784390 123784245429080874) (.w4 4860878712016394 243550323198198266 316032659504301394 180362133055538406)))))) (.seq (.seq (.seq (.seq (.w4 94931599982662654 125193776260520406 273001055790505086 135884852068682529) (.w4 20900266683859982 128145471024859882 50454808346959122 95776025050811830)) (.seq (.w4 129274484898990730 37789362389981214 134334080828114514 123783889012723066) (.w4 230743349226442250 180081448340100102 37830980491482126 271560974628095825))) (.seq (.seq (.w4 271590202059719598 126175305136414153 84375205986245066 94930406036539286) (.w4 134334476201430822 13162865850652754 180080245753053574 123783888955970566)) (.seq (.w4 66641075542230186 123502478401933166 51167669989580327 4583196108850298) (.seq (.w4 172622361457919206 51552195193277930 291863272269742094 338546826485897177) (.w4 126175305228553986 124912022191932366 305197212871367838 65663064251237502))))) (.seq (.seq (.seq (.w4 51159642532806662 123782441553695862 174729536850038634 40323298578701567) (.w4 298157709989445898 129268845733946018 232296869081849382 138979998532437862)) (.seq (.w4 138845312761660466 180360586952903130 184442102910096230 254986657357303270) (.w4 61855356701581289 298157709989445898 178108920239952682 58758049817461811))) (.seq (.seq (.w4 70384058172094 37794069427455418 316032659504301394 174727646985132490) (.w4 256638630506073594 55944493913805838 134307032418688902 4714854157981778)) (.seq (.w4 174973758392963942 71599299958278 232296868936753554 172622361457922918) (.seq (.w4 317828721457434090 322650155184524746 316029940752124498 174729536733512070) (.w4 123502658861338086 212726803244817567 130678668597208042 217237957638029714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174731164628229278 125193965293605902 176697468427148414 40322851797406626) (.w4 315997403310132730 138944961210025682 66927232109714590 271557220766915786)) (.seq (.w4 178104999015948690 180640391133205350 43988297100494546 101233722655186822) (.w4 98173857870580946 23859103945269938 180642319575483014 92966956479124714))) (.seq (.seq (.w4 9225682212948254 84098455509208870 101121974963604082 96338588370932734) (.w4 217232258447118082 25656785101067110 190914567040730014 322681208754477714)) (.seq (.w4 68328370685417589 136451976745256338 25688738446115014 8659154525555258) (.w4 135178553010880818 8695872229543514 135883039315264221 100700647274254118)))) (.seq (.seq (.seq (.w4 81561362387370230 310118966164661202 315047497085819606 204006168524431762) (.w4 257767266356892630 26388607896064810 135182070654240378 180644398293523710)) (.seq (.w4 198378411839296358 256638651926519246 58337250184860794 198376312664662639) (.w4 43986093904694778 138802544439526830 259310877565723026 310119296912130230))) (.seq (.seq (.w4 172622310065511970 128115527749145614 315043369728803062 92965449904231382) (.w4 214842401132580646 96342617111727326 138701032002624670 172618418802198394)) (.seq (.w4 100982019085901702 220890127295122778 312510223624244146 122236257625901358) (.seq (.w4 85782125588715638 87049132455302150 125191328262196970 278593445810904190) (.w4 120971389814115550 191336852521290418 129271370943766246 23864618762836050)))))) (.seq (.seq (.seq (.seq (.w4 257766763951496478 114634354520695474 113789860759406894 68330144457100210) (.w4 86063609172264858 87049132367350162 302378348517199594 51159857569927022)) (.seq (.w4 174731164681180162 188523494367366650 125187870820733966 254954625293163646) (.w4 115477743365889570 87049132367350710 56228726442889070 288870599126093318))) (.seq (.seq (.w4 71685419245610 283939225186935186 182612395309472846 187678953429078886) (.w4 256638630446568466 312930104052718671 278455806121941586 125477257050393422)) (.seq (.w4 134342773954775782 179939783074317886 174731164681180162 187678953429078830) (.seq (.w4 43136093925217298 294607031535607782 255797620085293334 226524389971796758) (.w4 105486095554119582 125477291610146710 134334454526713898 182471644995194234))))) (.seq (.seq (.seq (.w4 172760599328134134 180783044190999566 226556026670355690 68331398628318921) (.w4 134337761680499642 138979998735081514 126320178907781414 179797709966614546)) (.seq (.w4 61437430727380458 254950021286268390 287316899047609358 121810798214684195) (.w4 219908723121529798 182612459733716774 11863845437379430 37225355850352026))) (.seq (.seq (.w4 219874055179534686 68612401125461238 320672452522478390 182612378129343418) (.w4 97185920994317526 219943022680543014 129267471109529757 225536062188102694)) (.seq (.w4 219906154788356594 219061888713166630 125332306270426106 133075127229417170) (.seq (.w4 185571146621983822 43989130248659734 174731104513105442 93945930735851815) (.w4 131772512065100334 136446126877247778 225941914 0))))))))
def a9 : List (Nat × Nat) := [(1463,3322641164613283564408609592734048366070618579534075772939),(1650,2596420808418401364349156830879755),(2073,174245675386434727978669875294956861784078),(268,20771357884727437021768806364862455819),(1929,273619093936182547014674404709169460011019),(1855,9335174008118120456355),(1526,1277584347267094542075455340548),(436,7416460401974821642251),(1717,41016556750546710636118635929441578750647321493515),(2203,10466037826410305976104352855195652),(45,85737802156364039465791809538381938692),(1811,497704187848496672096771375115),(1928,10425656237440057561808185871302667),(1562,42207877466688171789360912430113751098),(1609,85408050958924964669763765636197515275),(1638,42540427857023106583207057569768267840),(1723,6435650270775952227166608990985985334263644328923129925464751880704656105131527716878)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81559468375743213 138841249874650638 180218183072160734 20764528521712638) (.w4 138987914183247342 251045827223949034 68616803508758029 335590626288143406)) (.seq (.w4 17107265209050010 182471644979334890 180783031301379062 180644346761250514) (.w4 89444337031779174 256638630430450454 226560454765387654 240034913978096013))) (.seq (.seq (.w4 68617641136031726 100981370605603886 320680608630770614 179797709966615482) (.w4 180783031299544134 251047927589046766 240033844531239309 70159817853050262)) (.seq (.w4 89444186534643742 230178251800872907 298437789074793450 182609380289351462) (.w4 61437426418389862 242600066038958574 239043283325619873 130683002365873958)))) (.seq (.seq (.seq (.w4 70159731818961646 180079103339205626 133069170168632558 243550323439503854) (.w4 125193656128967694 123081579236527594 97468972142628442 289148049696034598)) (.seq (.w4 220614948740468250 289713555342167914 121390183486524910 283940612419558154) (.w4 185563724909716246 1759852379708962 184301249464833018 125187870762013818))) (.seq (.seq (.w4 180644346761256062 2892657505440614 93383268567420330 97468972163865698) (.w4 174731100256669478 255687926581367594 73537526175041541 72307623586764014)) (.seq (.w4 111256444363152777 131773594350324794 174731087371634978 226557920861951214) (.seq (.w4 230182143036428033 72275720508348710 266067329213073730 298434851347695898) (.w4 220608111182945378 172620098060488554 251009014909044434 17102334403612058)))))) (.seq (.seq (.seq (.seq (.w4 180640627422465770 247489168097252198 13303440118058554 101831327571447082) (.w4 107171616777240942 129268033818266294 298434971495241158 126318808675844710)) (.seq (.w4 75789669468675174 68613513701958874 127159857699953390 89442773412027490) (.w4 179940311416249310 172620102357554166 188241907736317418 133075127229417170))) (.seq (.seq (.w4 75701114313806 246614697599376930 130675159637756902 67347125271207510) (.w4 214841116950990374 56506773941983774 256638652026916290 58337250181451242)) (.seq (.w4 318146512618751202 331968242300949518 100987126056160045 93945857691030578) (.w4 136451577086548654 115907451461378338 172620102306303342 174731104507594450)))) (.seq (.seq (.seq (.w4 240348266203647522 312510219377117485 262268164304865670 67348942212110546) (.w4 134336928598658922 220895332848311894 114071241263222114 182469385718139994)) (.seq (.w4 172618371484029954 188525697641419894 180644346761254122 72149055771494) (.w4 243554888736382498 267896646029577387 138700563620367734 126319075034208218))) (.seq (.seq (.w4 98171083503767170 174731095961572346 23154420002657294 100419142270885311) (.w4 138702848643499898 71849488037516142 240029511061018122 226525163103264150)) (.seq (.w4 70441301285346694 114070841815533610 125332001275057146 254950021286268390) (.seq (.w4 51159307688023054 122520266457810554 114110351389426914 28788841629942173) (.w4 32448072070794642 71713556547182882 172620020651985538 14992281395465706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 273214731487219458 118575012784577674 101826804890537050 67347125406473574) (.w4 138702200155346438 259456030351364974 134337954887960134 114070416586770914)) (.seq (.w4 182473586358027490 188101406456352250 133075127229417170 14853137391623246) (.w4 51159307549868582 243589690815481466 217512096908118533 138700920176843066))) (.seq (.seq (.w4 133074826527703466 114108431437336122 227224800295982529 323489281019283558) (.w4 130678239138227174 13450023066734170 5142259117916554 21890552986140822)) (.seq (.w4 256638652034253286 40321880977117994 133076939809818030 114108190919169038) (.w4 314343672326197093 175010758384100178 17388336338374506 128145428196696766)))) (.seq (.seq (.seq (.w4 123497577688924542 283938602413004122 114071834161384166 243555867989056082) (.w4 172618371483505658 256638630446568238 174731104621104838 51159307543314594)) (.seq (.w4 18901441579122690 135178888007713690 138706731424223014 127439838024900486) (.w4 256638630559421434 114108251054214854 17384797409316645 175015259599216518))) (.seq (.seq (.w4 182612382362965510 19355229477998074 138980050062476410 13866587551898378) (.w4 254950021268051994 256638630446568238 44129485443891362 100947445835830118)) (.seq (.w4 135183960574330774 124764825038556966 192464732555510254 66645254655647182) (.seq (.w4 130677749488881514 123497569098600026 125895256075343898 256638630446568234) (.w4 51159307543314594 138986552595383930 133074530153470730 172760599326301262)))))) (.seq (.seq (.seq (.seq (.w4 135181173000012431 174163202449146826 178525510461490374 175015951134561242) (.w4 198797756274642314 182470390860023654 125895256222012414 61435738496244862)) (.seq (.w4 180640627416433894 128113577832158054 129267814824483130 224273144310203290) (.w4 170507042862734574 172056817386590970 189508287418274582 127161833482294054))) (.seq (.seq (.w4 285628122039387906 170649429618267254 100700651660808947 66784171001321678) (.w4 169242011783860978 166145701138338482 164034561500975710 161641959772721706)) (.seq (.w4 158967865886970334 156012284139475346 153901166003556674 151227063501918466) (.w4 148552973911527610 146441164259266666 174167098004800010 43566831883194406)))) (.seq (.seq (.seq (.w4 166703570124472770 178386160342078102 285632189539488710 180079116205888366) (.w4 125332001423692806 180782868094325358 187678365048837350 40321881029022838)) (.seq (.w4 271412248488379734 133074530339196782 44126066810756174 101264645189997794) (.w4 75931364705896350 125470007110995158 312510116249935742 180640666025919118))) (.seq (.seq (.w4 182612459741582182 126178990300007814 129275154919360623 176697469273702782) (.w4 121811708593771426 143486261116869242 142360322553876454 141515872020008902)) (.seq (.w4 125471325733064622 112809753619405246 90286451107892030 68611611044284358) (.seq (.w4 82967272700708762 312513462047279410 179936978430004898 140530224141112386) (.w4 179796408554295186 125332001328009090 61437662656009454 170233318))))))))
def a10 : List (Nat × Nat) := [(1783,5172611201924169644284348330172432),(498,6110751314453374035518015811199542754389606416),(1723,23295503717297472788035868987435144395854025433099),(1928,1272663114921882026587846082571),(513,11318094650888834146499193145008266),(1890,93051071468922060021177965243167785132),(1609,1909636754736177192),(1816,5753939391110730553398510815418355540879278091),(2358,42374274409545891822075712724236738705),(1730,631410174572055044190099734539),(1298,64160040436650140759026443971226036617897671825562773792666307789826468923809171171794950)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40321881210819657 138986552595383726 316033265015397130 174731104621104838) (.w4 68331131332039470 136447965101361962 261142535141917594 138841765042653778)) (.seq (.w4 130678647092873066 13450023066734170 175007103392088458 192464384403636370) (.w4 237077876165509742 125895256348230886 125187870806184746 5707648735583358))) (.seq (.seq (.w4 71930002342438 180643998874410530 230602537737491302 105488728294496390) (.w4 341366747381567234 283942115530450446 50878644359597494 256638630506599942)) (.seq (.w4 174731104513101510 123924750993001882 135179347737743235 65092911707135230) (.w4 52286006581600350 21040260952293386 37084948823868002 105489488688254758)))) (.seq (.seq (.seq (.w4 342776570396477710 139683299634383342 125191624618345062 174870068174462078) (.w4 180640807637421506 66926728525747046 226490701351552226 342770415708342582)) (.seq (.w4 133069170108596710 283940612226620494 180643998874411102 271412248488383334) (.w4 139722718818799078 226523054266718281 101403458528939146 136452543381701530))) (.seq (.seq (.w4 128144427650845266 135178759157124698 66783707187584254 182612382441473446) (.w4 256638630506599270 283943275253011470 113367154373723811 81982531352206198)) (.seq (.w4 25688536669818322 176982797003069514 180640691634118534 325600123343704934) (.seq (.w4 193163192789307174 50458622508863234 174731164680783722 283943395586412006) (.w4 66507819894740339 2322230835609610 325600343315520450 182612382496656986)))))) (.seq (.seq (.seq (.seq (.w4 61435738507252854 176701313493962438 243550465150623622 130683040782419374) (.w4 182755460618852434 129240061856388110 173885331137042654 174731164680782318)) (.seq (.w4 34028800517018410 68613376116463121 312508333852139134 257621512211862898) (.w4 130676581324362898 125330996260575314 254950021222700270 26389024261472562))) (.seq (.seq (.w4 283940612371451290 180643998874411102 271412248488383334 139722718818799078) (.w4 182047529858828453 101549178201770782 78746097325777886 73396689743054902)) (.seq (.w4 81982531234236442 139685687374450266 291546372307881350 188525697641419846) (.seq (.w4 133072812300637398 271412248488385614 174731104610488174 139721022237904282) (.w4 182047529858828453 101549178201770782 78746097325777886 73396689743054902))))) (.seq (.seq (.seq (.w4 81982531234236442 182610621322825306 323101969508799334 232042971943344329) (.w4 18401957061132809 136447960836154853 138704764211888650 124485089568168386)) (.seq (.w4 122516224986778406 121818155435234266 180782636118247918 188523378417276130) (.w4 256638630479202586 122799662789596215 66785932024028322 138697084917318690))) (.seq (.seq (.w4 317859605339242554 135185042682085386 18374813108740274 75791301554408942) (.w4 329399482477518718 68470886240028574 101122980001286974 179935380770591798)) (.seq (.w4 184299583019619394 61437662597551226 178808832281477670 121818155435234246) (.seq (.w4 175015259684407790 138979500419780482 271412248495069962 174733372250330186) (.w4 180642293818135570 323105920881202414 70019136172132353 101122979971008418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241304840324222362 188523356937197550 89442412794024974 37651424021810566) (.w4 12459393046612526 101119891919543658 326162958290591826 128141755968460906)) (.seq (.w4 81559880737039846 136447900675411382 121818155389362010 178111484428225006) (.w4 172620102317970286 61437430727382138 254950021286268390 72149045674290))) (.seq (.seq (.w4 180643998874410530 139722718693888870 233556711700105837 127019571232443086) (.w4 136451310947735722 2892619703715154 180501332983877210 66643261788593278)) (.seq (.w4 233594378667888490 233421244167817857 128116159116548178 125610581610537994) (.w4 77797979012010998 25403969463982349 6966911835210451 135885955609860546)))) (.seq (.seq (.seq (.w4 34132966327650882 77764843335915258 216668664134569426 279156529813199166) (.w4 75508812930681862 325599145189772086 270147694168704922 179935745840843378)) (.seq (.w4 125895256221881334 133073039933510894 138982506798189978 323066892485331226) (.w4 180644398293520166 97187354574558054 101684924933154194 174729755933870906))) (.seq (.seq (.w4 101825777317811214 77798215281089930 77760428191717481 136447896511783974) (.w4 125188497878750054 33009255998266494 271562446740752090 172619861710669374)) (.seq (.w4 89448610474139175 66641573958590342 138983846896013162 51159930355129098) (.seq (.w4 271412248450761850 180638441294728902 125189820721206118 234544759256489086) (.w4 68752352658524394 97322822996396658 123501022361357738 270292662373652650)))))) (.seq (.seq (.seq (.seq (.w4 129126733644891474 182330924627858422 127158693825413426 172616563172378394) (.w4 198342099995661158 59607667170808986 121952832687118786 125895015629261618)) (.seq (.w4 40329122415578598 127969284006544814 123499643566227654 130534164366036362) (.w4 181768228106609654 102107446639269086 68470873355389754 244823188330449526))) (.seq (.seq (.w4 182330924627858422 255371073999410246 77761622108737002 127157551429914138) (.w4 213118436312858 66644825156690402 184441810748772190 118151991699807358)) (.seq (.w4 123081528719903026 27375260414578518 207095830503165598 130534542292616790) (.seq (.w4 97182205805661926 65939234999962310 214982452118098 180501333100533498) (.w4 77761622163919990 66640431303953950 138423113178354474 125334565369874130))))) (.seq (.seq (.seq (.w4 126884735092034955 254245015226489050 78745380062307346 95073746272195582) (.w4 226343822019070526 68470963553770150 131669564802927110 289005053153313390)) (.seq (.w4 134193716989855318 179936690736270030 125189820732216438 135041500742618954) (.w4 82545038961183239 180218371866823474 125194055565906934 237072730980911923))) (.seq (.seq (.w4 82582993405935746 69457143887890433 123644671792849686 101127945008646962) (.w4 68470899129256242 34132962031379858 136312050778836362 125332001325254818)) (.seq (.w4 5705200608546278 66643081298773114 255405231985069918 208364138783774109) (.seq (.w4 222437754351196478 211465074970271534 182469892519168282 76633690655362570) (.w4 222472895797201518 0 0 0))))))))
def a11 : List (Nat × Nat) := [(2071,106390158108042180115996751),(1648,113643713061760951407542327),(130,6085148765112189382109947806973963),(1293,2832539046015783743952364605349370040870379584),(2295,2810221961448268434205575848755895701555355793),(180,1322155627556122269861307383830),(768,5006863065830487006785029419155095845854273594),(552,517283036565139924715466812763372278620164),(436,60754536511103991546380299),(716,40926774136843356087858659354699714814836432437288),(586,5517219009965427303186197957976075),(1814,5753938028152255924712162786154889230672044043),(1580,67644126350955016492346893256778080535917454986343044806744919445162448936420702667546758)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108863533244815537 79026678903147650 187960462727776162 234823074217397074) (.w4 222476271708214278 126313637488037605 206960564786766350 211602973452338906)) (.seq (.w4 137717136524121890 63966655226385254 256639034178342430 57075474776622103) (.w4 306709111208480262 256641125951145282 127158272836437114 13447702777136998))) (.seq (.seq (.w4 130537776410070758 327432211257297610 61574534769741602 36806665200145958) (.w4 316035623074337734 51159307642540902 86068806131058534 187960462861339246)) (.seq (.w4 179795966212115282 182470034264101958 37093147915879447 185566538197303798) (.w4 130535577592600594 24140695047308574 122375019454991926 229338525587807802)))) (.seq (.seq (.seq (.w4 122519858533304602 181768228122067990 72974915475543818 93945385289455458) (.w4 68330140162001126 234823074232469862 182469913986140094 182612455439143926)) (.seq (.w4 184442102910094842 174729794535230954 127157881972395530 255372229346264934) (.w4 215364287863528574 212304586675128942 69597881388304734 245807667888592434))) (.seq (.seq (.w4 109424142493358698 180360586975841986 137715452889861626 63966749715665766) (.w4 256639034178342430 192463855281866450 134200430311965158 88737673204403906)) (.seq (.w4 66646994069948910 172760534850802534 61439745668877798 255404918250996262) (.seq (.w4 76076139450404133 181768223684630970 116467394992346890 179797709886524242) (.w4 195945383621497918 113508944160162714 117870715470023374 92960725337312054)))))) (.seq (.seq (.seq (.seq (.w4 96478823242338134 175011007523922662 192462284172624254 17106229941439886) (.w4 44128437548679318 131663977078004482 89159906931974934 172618371431598574)) (.seq (.w4 5704092495450926 109143483477721638 138278299766034250 256638630446570586) (.w4 128001177308142339 310400626049483374 182612451051903414 256639012809936358))) (.seq (.seq (.w4 248158991745356646 122093789166770062 130534430873032730 113649119100341542) (.w4 180217435555040274 121811627087172606 107316155334198502 118471113264009034)) (.seq (.w4 211164500530989 313496914998919438 97605260048404242 5137586317366594) (.w4 179936862510449022 256638630506075126 44124941373736658 71148072656765058)))) (.seq (.seq (.seq (.w4 1200173916064142 112379045517793542 310400626005836398 109004631537162678) (.w4 118293477536631630 81283022944279394 116466007712139230 68330917582146634)) (.seq (.w4 182469097952709926 125332306270295030 137714963108138506 255372392539558758) (.w4 243272580611638994 237072438762081690 66786175701324590 101263694909246970))) (.seq (.seq (.w4 216105245977806750 134196160883920726 258467303032554094 13866802481004690) (.w4 237075917764763938 138420592030585702 138278299650949282 256638630446570586)) (.seq (.w4 4575314957900546 66786533275503915 256641435243712158 200660212839284898) (.seq (.w4 238342748564426469 231734159565854774 107312350121099626 2464218278986966) (.w4 182472276289983286 44124920063661058 227364966621446274 82828236224007578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118292270665500570 188804887657908130 84374209570608350 125189614525815710) (.w4 180360586900737866 61439745777799002 200661960960054334 247490148401220877)) (.seq (.w4 128004686413241214 14144540646509342 181768228096380342 113930606918702858) (.w4 68753374873848634 84796422004475806 96337385690827110 182469772286434206))) (.seq (.seq (.w4 182190182844273654 180921866119222334 138278299766034250 256638630446570586) (.w4 85363790452202242 104642039976237346 13165764953413191 112103171360493142)) (.seq (.w4 112668406242941154 80293823135812686 182330903154984986 104642039988030986) (.w4 174733423794266902 32869742517915062 2890386304860422 80156616224183879)))) (.seq (.seq (.seq (.w4 68752348371684490 101404442174887166 136311260635931574 182466555353699910) (.w4 125190215810878494 174733423794260894 242704853683899830 69456327986059142)) (.seq (.w4 235809602461699050 113789860864003778 68471367281608894 180923614115863878) (.w4 125190215810878494 256639012935764894 24981695776396134 93242707183469466))) (.seq (.seq (.w4 234401871123909110 26005049986453338 68331218331044733 174729201822926754) (.w4 25972545683491719 100137504082561926 249463664255637418 107314454513653634)) (.seq (.w4 121811627038935734 137714825780465498 246227306699920230 212167555568706502) (.seq (.w4 180501397408389926 219452392387187782 324335497125633378 85359793016741086) (.w4 244538904450894538 118296698802474090 112662620812938406 69174702561365014)))))) (.seq (.seq (.seq (.seq (.w4 76634429403237614 68330140162000802 215119830157822314 248756450637980282) (.w4 180360586907946690 180923614170518538 138278299704954378 174729794516094438)) (.seq (.w4 264946398640644731 130536526682203138 90567668481329950 180923549744039998) (.w4 123219388512014154 338652088658758290 224128232015075490 215158003828460618))) (.seq (.seq (.w4 68331016365476653 112948399366150370 109147490721138594 174729794516094342) (.w4 125190155656564142 324337627495042187 130540899037285942 112523090326916202)) (.seq (.w4 100981400689249298 121811627036447766 123221003385244574 216106430447717010) (.seq (.w4 17101346573063934 134197337858843262 97182016909285170 338684909616827870) (.w4 101685380305587838 68334615559605070 95212357699574022 310537356289707810))))) (.seq (.seq (.seq (.w4 104646369445744046 121815720132944662 60736019572263966 184301008788718318) (.w4 174729794535230954 255405231985069918 4714978706659393 101689413200717210)) (.seq (.w4 125333298343512910 104642039988031326 129129375180459850 208329771441659006) (.w4 331511296435230570 218503916532204590 229476458349920510 68331132345325550))) (.seq (.seq (.w4 137715452896676682 46795590816699238 184304655324356582 2892911729509638) (.w4 101719894701051478 191476447536679321 134195684171651510 122371390010887806)) (.seq (.w4 174728695033962786 125188725457228586 101719894701051478 102252242942760157) (.seq (.w4 134196174016939934 4714854162697854 17381361410187874 95211842314505982) (.w4 182330903105309514 137715452845822762 101725851710591846 0))))))))
def a12 : List (Nat × Nat) := [(1580,23204126413844333645441532148046887132308008312977),(1615,10912431595979063190393466621911112),(841,3310393925947023337264495489873079515260462927558071140364),(503,5999602830456384773313613380344534183784357899),(474,871548175516229444689262280729),(1425,155954234959677979172773899),(737,153844518400070634379174028),(1772,51180166393662955623875554901525790748),(2206,2832522706646778732840292286746121409554546732),(583,3383962691374645763535053705087774172131231157874059354123),(1528,27019686531842498565334013558027523511242851000211301458911290),(1814,10466352301868013619186713712132107),(722,234985899390279561487438412435309256074252040769216523)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71320136649545 32446288656440410 91131644858142482 100137461124762202) (.w4 234401871120635818 77901367415871366 107314454513653634 89441777078438582)) (.seq (.w4 71320208346014 137714963221257306 125189713348986578 124910371829292158) (.w4 130540495125291670 180920985718036998 121813628501691422 254707501540510150))) (.seq (.seq (.w4 136308133768793353 292109764568360142 227929896693993046 112523090235952242) (.w4 227363497738701842 285213361424241514 279015925450346214 316027376578404370)) (.seq (.w4 127159651589622602 125332362106704682 126457965617417702 43137915173146462) (.w4 287317173806368006 130501940502921218 123502907906530174 191342431575805730)))) (.seq (.seq (.seq (.w4 125477587890671190 285213361615086038 44121342454859338 174729794535230954) (.w4 281688116877788466 61439745668751390 52144620439409782 189088372721883471)) (.seq (.w4 321655823968310518 125330562652510974 225504061509799754 243095710536894026) (.w4 289717059874130202 227934006950567850 138276616238473246 184442102919269194))) (.seq (.seq (.w4 61439745668877798 53411468159812870 101725812927045606 65517112638645685) (.w4 243132852376772822 116328852264388890 187961837134746670 116466699132799882)) (.seq (.w4 68752365533072210 84374712065918870 316029223596263354 66647797382715726) (.seq (.w4 180079103341301278 125895256223716358 180921866120926326 52144667554418526) (.w4 255368175035811658 132929897205271002 256636684897422154 107318237291844454)))))) (.seq (.seq (.seq (.seq (.w4 210616359398089338 68894172461860758 125190215929104750 180360586900737866) (.w4 227370227073912514 310546912446185602 138282173742385046 101686892015978342)) (.seq (.w4 180077840688807938 137715452845822982 255408689433741010 98309119210889753) (.w4 56931949999361502 127297434296061446 226802115358557414 187960677628186342))) (.seq (.seq (.w4 121391587876866898 180218178623970394 307202584637674486 324478227355861973) (.w4 213487868117882 334884928715034198 13448940624483634 234402270641592206)) (.seq (.w4 181344130070153962 263956795204899878 179936733768653854 127300917414007594) (.w4 119699572571177090 68472226307574586 68613002418260322 210198360272079206)))) (.seq (.seq (.seq (.w4 96337398561049890 248053918494034974 182328528043185398 179797641196277114) (.w4 255371039749639970 68337424362701790 137715452960770398 138280086477411174)) (.seq (.w4 42961182455831678 211121550853334 253296119347478890 112414479002049589) (.w4 252702713883992997 34840257266257534 188806910633515250 187961248823578402))) (.seq (.seq (.w4 101967396357610598 71145139047959150 84796422004475810 248756450651736418) (.w4 180079103339205626 121389908544656390 138277913172843610 174733423723220810)) (.seq (.w4 34877357093356774 101971167437067485 118432681723889894 5140687171685974) (.seq (.w4 256360905044066926 179797641247132394 137715457193874438 256638630502404966) (.w4 135715923482576102 339813468220367562 258468415416765862 70861735798310806))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70542989397630 125189820829473822 44128995874774142 172764911526019202) (.w4 269727002145621983 240171498344091366 180223461325475618 125332001320539142)) (.seq (.w4 172764911526019202 117874060067835314 248056246653749142 180360578315914982) (.w4 121391605004178502 256639012770221086 64246840918119270 21886416758317210))) (.seq (.seq (.w4 129129590082568678 184440243041013030 44129034601041386 172764911526019202) (.w4 293619262127541766 211628091442770 321100149567983334 70867001307765878)) (.seq (.w4 180215416967207506 184441750729987062 121391416036625898 256639029937904730) (.w4 34877357093357266 100559106647460661 214979457748506866 129130414519029522)))) (.seq (.seq (.seq (.w4 298434000900659250 215265913799250 56936468308630630 172620016456109574) (.w4 4575314962355322 17104877201857106 256357155504197350 256639012758163070)) (.seq (.w4 42018340526068582 43277402627047878 55662267218461266 42049149583556610) (.w4 118015391429499397 210052790945254562 1909325565463978 68050447571943430))) (.seq (.seq (.w4 129132699412270058 123497569205293934 5137079463122270 19352635204634514) (.w4 91980764060647586 179936862536014966 125895256223716410 126458154584445738)) (.seq (.w4 109149715550768674 44126534929551194 89161216930545794 17104877201857106) (.seq (.w4 88739043086634726 61439745656554462 288865432437033527 5700046519599110) (.w4 17102411608825050 131663977078004306 124062816929647046 316027376578397150)))))) (.seq (.seq (.seq (.seq (.w4 125189820732216110 129092525329292414 298434134266682410 187958972422100014) (.w4 94086122867989606 68330629797709958 179936317088401306 125332001327617014)) (.seq (.w4 123359138157891402 119001072459546758 81982754702694314 174728536093165494) (.w4 92010326422130042 250585187629995781 215683106557987442 182330984716372690))) (.seq (.seq (.w4 138279914639266886 21181745955506835 17663682229370894 8937232366115894) (.w4 110271917463375446 4721215093411334 122515842802193402 95209973960084382)) (.seq (.w4 174729794547420190 125187870883122554 118152206533237886 180081207922329954) (.seq (.w4 211888841304282118 129129589866039222 4863034826760482 81565198015860454) (.w4 89441579593830014 138277913088691102 172620033635849218 174727466674621930))))) (.seq (.seq (.seq (.w4 256638630627183994 247066668979356639 124632703204655186 181769623986310570) (.w4 119702969986260758 68331609072273638 101404442062817186 179797709966609210)) (.seq (.w4 172619861839778878 213326831675182570 179941870437604205 247099933387461478) (.w4 131631637196382249 271840439619491930 226094777200345638 68894675146313222))) (.seq (.seq (.w4 68330513878550830 189090691957066334 116608570561598714 180501332986235506) (.w4 123782501679961158 130541843824052494 123221003385245162 323668870844974418)) (.seq (.w4 9368919362967377 298433932334402986 98307624710509630 137715457145642102) (.seq (.w4 17099753174277246 60311462171419631 67203557346711282 128010570525511154) (.w4 195980970563013198 19353026055571226 321977521315058710 0))))))))
def a13 : List (Nat × Nat) := [(1602,7342811670848297192149057244864523),(2206,42207877436977307508117108318471192620),(1814,628946383751680429932048547851),(2182,89401008471808235653173254430891581451),(1799,86744486264428210126176267),(798,708131022390616796075800010763),(298,213924331231813194254263891576590482180522961919496268231022305289),(676,5192928279288866096647646613143610),(1767,347130055983292258930447090094841055666240),(247,596736367237932019766419521547),(1515,2752553576632657303841689501148125041775434105646450065419),(1755,27084622902757850597163673472030851083),(1606,1272640143818734879185475854381),(2299,12857067649199004254864103317420106781483509037987759005081611),(2287,288955235965129556905232062897895668254174359951748634827633895831074506972501386833382541354743908892676)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124486085992457149 293482673643392598 79210203645522 68471045163525054) (.w4 123075232228120402 184442102910096446 17107436829609450 60311457876452287)) (.seq (.w4 138135895710566038 131662748678819382 19353026055574978 256640301406027778) (.w4 17099753126827130 178392799426350546 67203557346707122 92678468732129110))) (.seq (.seq (.w4 53132200991723166 176978174414128830 14996962956219306 26389509624234598) (.w4 172760534896280102 256638931152997822 226096512626886295 289153766511810843)) (.seq (.w4 59320853531395378 136314082483180350 323629795170262542 100279268025503486) (.w4 4855965385431438 98312959130144486 179797641201125646 125332362106704902)))) (.seq (.seq (.seq (.w4 126457965546377034 89439737092050298 94054852325215718 270716030041263390) (.w4 127024407377939154 184442102917436422 226095069556804095 281693403835206142)) (.seq (.w4 1760599480016870 256638630560994298 4715769102141138 240034693855025550) (.w4 101403458519762930 33006881778769422 104642061528794066 321974918599348042))) (.seq (.seq (.w4 131664136168611341 62136260448948002 194015048206716502 323208982966115182) (.w4 125472854654386450 172760534903624694 123782501674192714 40321880987730054)) (.seq (.w4 123360190561978138 226346987572628970 122514219210447526 135040439925507815) (.seq (.w4 13306901871395526 31462583393780586 211116976832866 36945482897498290) (.w4 101409621856551182 179934775154379278 125332362106704686 137714825696320602)))))) (.seq (.seq (.seq (.seq (.w4 125188725506508498 123919502493162622 4714978820393487 256916295759338551) (.w4 54395329194041522 175015328379244322 90566672087845698 194014382381532902)) (.seq (.w4 71599311889342 179936660596918782 125332362106704682 137714825696320602) (.w4 125188725506508498 90043832709225598 188802448133002461 248052819068657386))) (.seq (.seq (.w4 230179926827798246 180360578315916282 121387958576419902 230219178566687834) (.w4 187962301002353497 88034664248974454 180219845185702630 121391648004576246)) (.seq (.w4 288865432437033415 5700046519599110 242033817554326650 289715371840835361) (.seq (.w4 126313633227808170 179797632758653110 127300883053876230 95915418053810787) (.w4 1063062401781502 237635251236700710 130537020722976686 13444156141276758))))) (.seq (.seq (.seq (.w4 5281424660300170 17100272927965330 4581203325947622 123785645721847014) (.w4 137715457184961322 255371877192763090 230212409820646886 100418777179425593)) (.seq (.w4 88737922236877062 239186967163607651 138137158619564622 67205902466223906) (.w4 237924611974306326 180218294516121994 137717136523990006 132929265760932710))) (.seq (.seq (.w4 256638630446569870 122513544843952290 216106627892741350 258472633086969118) (.w4 280282691654327514 84514951336102714 180357923947878930 255373504950898170)) (.seq (.w4 230180218884391902 5707700267845330 92852904528774574 11896129584306045) (.seq (.w4 270427494161783838 280284255185735294 119700319955261742 68470881976388846) (.w4 84515445269792662 2465463819503966 44124035244167990 180360586905457730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121389908544918590 88736049530870874 230180218903662054 174733423723220810) (.w4 233138973540057226 305332482894928162 107596981850278782 210615878358472266)) (.seq (.w4 68470886240552934 84515449554274198 104644423658047838 180079103338947350) (.w4 126458154630452230 233170173252406650 84375558277762161 307168383819517446))) (.seq (.seq (.w4 233132996019290114 180360586853417098 121389942851309050 88736049530870874) (.w4 230180218903662054 174733423723220810 200765632842597343 88037060762342962)) (.seq (.w4 109424460325657482 255371877244407490 180079103339204106 137715452845822982) (.w4 255408689433741010 228074417887713989 334857029839688770 253119278467449874)))) (.seq (.seq (.seq (.w4 130541379994454706 125891807502207870 87051468877927446 131632096723537382) (.w4 235246927318557290 123501052504644794 174733110350383198 125188991712822498)) (.seq (.w4 6375890816408702 246365193234094538 180360591327305202 137996932161540966) (.w4 98167054659296346 256636684894146022 100419138059017715 246401730628098706))) (.seq (.seq (.w4 241162179696725849 246363475251498582 277753664881102462 210617304301900586) (.w4 107596389039278906 68894172462253986 137718090050242926 181765049697637222)) (.seq (.w4 179797705599030494 288863697044446238 180219857919479302 86063970047298966) (.seq (.w4 134195851662657430 137994449626402278 277788449571413082 127443849742717805) (.w4 71599299960534 191477207754547218 180360591124400518 125332001275056998)))))) (.seq (.seq (.seq (.seq (.w4 86068767475959010 134195851662657430 277788449630783186 40322851905934189) (.w4 122380061825892354 201748905459124610 134195851842752350 174731095961572418)) (.seq (.w4 43984285601174314 256636685006999378 84374209578731918 291545899941142231) (.w4 58337250181454974 316033771900667759 218639671754686838 119142536763214570))) (.seq (.seq (.w4 214841116950990374 137715474374005826 51159307688025214 130534310596877831) (.w4 98309042015899410 316032723899189982 127438489465589050 270433906649406670)) (.seq (.w4 72149070455746 56512817025063966 188807816862040202 79029835851568174) (.seq (.w4 110693588788382002 68470886247762770 84374703475853206 172620093765391426) (.w4 174729794535230954 61439707013776610 96340782116215934 235244767043325786))))) (.seq (.seq (.seq (.w4 180360586790639718 43985797551951690 219802216476249534 67346828855154417) (.w4 195699697479649966 219765683399236498 137717136523989970 58339466509753470)) (.seq (.w4 13866582366455578 138282461622510358 214841116950988666 180356321883134054) (.w4 174733423794261498 289151450346652898 94930371632762454 248335127348580186))) (.seq (.seq (.w4 55947247142373802 180360587007039774 137715457195840630 43139817645609830) (.w4 219761590481913138 61439707013783254 219802040455335398 194853679112062997)) (.seq (.w4 81560366145541566 130538115765701078 4574112257483542 180082092673273238) (.seq (.w4 61436116409193478 187928208680885374 68753383430363350 191475987950405534) (.w4 316030013760015074 6707669434502 0 0))))))))
def a14 : List (Nat × Nat) := [(377,702376039939674752072875107213014896910376),(421,386135311492466290573208324451414778068466012401278987),(1606,155351580055986914202083373),(441,748655771332639019537635582612310320095370),(1805,3306228381684307934224081368621067),(625,5172611198297355287448713960906896),(1719,45361812100757281761559624882302582795),(1688,42540184433445541773838279997176127552),(1656,23295492566925704391737711166815863392435469549584),(1814,72843794707250283293442059),(1750,378675077087279461241704270453710722522397114396450880),(475,1277592508106686269676755451908),(1973,52292055773801587323437067),(1561,172125251876005010109628809550419126921804920236662795)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182330903099021413 187926439107038698 68753383430363350 191475987950405534) (.w4 179794630398773206 254350818464044094 209635796920895354 129136479171579682)) (.seq (.w4 172619861837681658 255372383877139942 256638793856782018 68472346552895622) (.w4 102251521388251538 182327290997966750 288832070098816490 172616245369571150))) (.seq (.seq (.w4 174981716840091114 256638652144752134 187928925818654186 123084728335012910) (.w4 76775171319733350 101403449925634238 179797632777128762 210758530521863230)) (.seq (.w4 12037214936831986 8937232367944018 67347108270902870 71599299961202) (.w4 125332001426840606 277749489906814794 138002940788935398 130537840985709658)))) (.seq (.seq (.seq (.w4 131624954192922322 128008749417038482 58482480408240246 240594951854032306) (.w4 127022543348113874 181768228119973178 187961837101057558 116886162812637018)) (.seq (.w4 68330552702471010 278451747192113998 7111097947195782 182471644859666046) (.w4 182330920332366850 184441746384294982 132927900057144810 138418315652570838))) (.seq (.seq (.w4 255372384040854470 256638630446568294 94086616786174155 233453873156917366) (.w4 19357797707751449 136304787931333134 129130629386934762 271275277651607934)) (.seq (.w4 172618410033481238 137715457195840630 172762501869540198 137997164223333022) (.seq (.w4 255935337205963902 14147843526823478 188666765730586994 207517600563660206) (.w4 288866819438089438 183735885689456546 179794621807401434 43984289940182078)))))) (.seq (.seq (.seq (.seq (.w4 23578801592667586 138278273957307158 277748429015553858 125192702783590238) (.w4 256640142455672658 126320710316689106 5706450315845034 13871750330257186)) (.seq (.w4 179799964827979350 43984667853263658 138278274127826626 277748429015553858) (.w4 125192702783590238 256640142455672658 9506151145375442 74528421650406))) (.seq (.seq (.w4 267474476400188518 130541414248286114 237078692322153574 138418315543782166) (.w4 174731083113505734 43984285601174318 277749490103684946 293620292803697790)) (.seq (.w4 250021855572333390 211160187215890 267471770570915842 43984289951187326) (.w4 17385238646849666 55951305890143334 70375455657478 184441965315686566)))) (.seq (.seq (.seq (.w4 293688178038476266 294635639130497065 273918844084756498 109004704631954966) (.w4 101262721027083102 138140336750398274 192463856302491522 70959339734446)) (.seq (.w4 233417284129332978 13866548996016822 293656932115615158 120971501372382326) (.w4 322222703884963674 316030048048061010 124062778273761674 179797632605034598))) (.seq (.seq (.w4 172760534850802750 174729794535230954 132934351098283234 219798647431175894) (.w4 115340107888402025 68752356953492506 123640952368728894 202453713914890986)) (.seq (.w4 202595520880512638 237072730791674238 125191268134228982 13479383582838610) (.seq (.w4 255089766484354053 69456894803381670 78745706494099870 68470873569429558) (.w4 255794046656909090 226805177914825010 172620016383888470 123501241287644182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125334556778242838 138418319994851146 92544799805771238 107316086762441514) (.w4 129127090159815350 101409166590026018 68752528730425978 172618294098205814)) (.seq (.w4 174729794587135462 123501370257113226 123084783239275286 119704975735986286) (.w4 76775514776210518 68470886240028862 179935964890729270 74279730830054390))) (.seq (.seq (.w4 279857133457056277 74245517066830402 13303633401285302 316033853506388342) (.w4 138138064741138814 127439859500259290 51159857561672222 1337180099380346)) (.seq (.w4 322227295138807810 4856115526567494 277749490070523622 137719425702364386) (.w4 256640142334428882 301215285396181802 288863697034347950 125332001162331718)))) (.seq (.seq (.seq (.w4 55952073394717922 58344882485532906 256638651901740462 43982537550533754) (.w4 94086616702295131 129129663015098674 33707652937748314 188799935738610574)) (.seq (.w4 58486242860400646 285213361627008494 52152054973662774 322222703927689218) (.w4 172760534903624694 43984667853263994 174727664167489254 61432628894440574))) (.seq (.seq (.w4 51727080889949275 178806985398486142 289854739279971982 126460465277378658) (.w4 198376338325149031 634888562738310 192741590227025930 255373861466608434)) (.seq (.w4 256638652026913434 67909697331335978 85611371624990418 86064352428103270) (.seq (.w4 87192378204558402 129128108180018791 124765993302690050 200910223020330842) (.w4 201749274842564630 4719999568121470 125895187502140822 69596030286761450)))))) (.seq (.seq (.seq (.seq (.w4 255372229298556746 67907562685801238 173501970805622482 261003511163192753) (.w4 123499622200706386 138278432863488010 200908874445821374 201749274842564630)) (.seq (.w4 69600192160008150 132929218646576970 72452454128755478 28503359587421749) (.w4 135038700500753902 125051788991467298 124769287595300286 174729794483460898))) (.seq (.seq (.w4 64254627616886466 129135138908472754 126174966083951758 200908874445819738) (.w4 180360586816587798 174729794483455882 13588999622953390 261850861231447783)) (.seq (.w4 212487113082654 184297302269689858 124914739983783034 126313822350548902) (.seq (.w4 178109229306285594 298161450831518202 287180898994692610 174731095961572346) (.w4 67909662971468926 13590429841687778 253257472395677178 123081391167702010))))) (.seq (.seq (.seq (.w4 98870948229220742 32305225856518502 180079116305501658 137716900301181958) (.w4 67907562685793506 322222703927692994 256638793610761062 98874610947950290)) (.seq (.w4 78181871736887231 253260385325619090 30892860105100886 87188998065294810) (.w4 84796434899209258 174729794543621710 9503837228569598 283519811901165182))) (.seq (.seq (.w4 39344608455363334 126317279588844846 253266192004481026 35395841258226014) (.w4 136310929712682574 181770633220003774 86063841114920158 278310468495542402)) (.seq (.w4 138417529679708546 132929218645402566 43982189665393754 180219845072455562) (.seq (.w4 174731156091245558 184301009017703930 173503783176310250 35540070821332569) (.w4 218796640509774 51299572620918786 302515250708153774 23172414))))))))
def a15 : List (Nat × Nat) := [(696,510091749597793346921686098065),(2289,314470925711982435198998528011),(2140,479171408954938882614615492791649102315524),(2193,347130055273407924918886007887993561653393),(1658,302204973503644640155578414159937743855646),(1488,23295358706643053949881018510113894677086275223563),(436,6014075468875517394955),(401,316946805790553195748797046795),(1369,264905942036191984249977091205654859962402006385131524),(1814,495225283610702467603081043979),(1433,89395451004924661927175209092666998830),(1827,2623931710729990155150922168975064856897303805391809019935),(2040,874024357973747986796596658180),(1519,133595712046407637483757731),(1232,495225283610702467603080806411),(176,540860158959999237176459439994174926782576920200705891048407041910381141256711615236911751174)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125898889619379501 125332362106704686 24875632417112462 57670997669779325) (.w4 130543647888838493 198932441949214662 125046016638391450 123919785963096542)) (.seq (.w4 103515697718166418 84937176705734498 57635332326098874 68331162475369518) (.w4 179795966212114782 132932658831493022 316031323777602566 61437245997257726))) (.seq (.seq (.w4 110272045176167550 104642211747534418 199920181400374402 137998611495718730) (.w4 65063595372649598 13022072406738786 8940642497533522 138419196114436230)) (.seq (.w4 213860451300087606 24844326459480226 180501320046812154 86063312821749458) (.w4 84514951363889774 182328528043185198 107316275670879722 84374209671793534)))) (.seq (.seq (.seq (.w4 199920194285669258 132928681780646918 137996438373862302 256640142346097474) (.w4 116041630622981115 179937038627054538 109147430683087938 117063738269699050)) (.seq (.w4 261280330509395233 289993174611461214 138422159595341398 90426363973014594) (.w4 14007213428508574 117024203092460522 182328528043185198 84514951363892214))) (.seq (.seq (.w4 88878062593576010 103515697718169066 103937210046945122 180361192407500710) (.w4 104642379253617662 174729794520294166 90850190364351614 38922542088003450)) (.seq (.w4 39337538939724322 256640318479335730 307477209097375202 40041660126267085) (.seq (.w4 334041616298479118 27233526721612478 239747249986277118 31181756967092798) (.w4 307441045474312782 180921857530991734 68612285158722082 125614541497633126)))))) (.seq (.seq (.seq (.seq (.w4 134194271152177550 187960462757790610 112665846418967378 93945651547670426) (.w4 129130470317164674 68334478111476714 84937176705730910 69600183570339378)) (.seq (.w4 174729794520288158 122659950891736190 261283289794150866 6834373408915934) (.w4 211108493724426 20762544138426890 207102539247714898 202032682718134902))) (.seq (.seq (.w4 126039803241369430 120829269217971718 32158797709908194 117027024793829878) (.w4 14011070355275914 181766299569163862 112663531436837758 110696462074447898)) (.seq (.w4 76634008480844626 68330140162263014 199920177120348526 179936935523715550) (.seq (.w4 182330920332628982 61435738496373546 137714963397151646 256640103691653990) (.w4 135040113539718139 69454837440515638 174729794538900458 282250770492982075))))) (.seq (.seq (.seq (.w4 256216614681941114 39197458560782166 21744919172422618 69457225613116394) (.w4 137714963200282198 138102232950447230 135041638045523058 128001937746887482)) (.seq (.w4 117026990414561698 35255404435279330 129128765232322434 256639012743089054) (.w4 210616809307476838 112521711505312642 107320948536839298 35263848431421366))) (.seq (.seq (.w4 104643590374097514 174733423794261022 210616809407218574 112521711505312642) (.w4 130504972674731138 104642091438644194 174733423794266902 112100774710774891)) (.seq (.w4 256639021350061938 69034278742560255 128002985607235494 14288267535516474) (.seq (.w4 201047348452721750 129128765232322434 137714963200282082 256639021313495910) (.w4 86767274216104726 138418779496319822 222580072370474494 180360591264129314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109145115644203818 88173013722402634 256639021440110310 334888836129727254) (.w4 50879967320286318 125891729899458398 129100844862738150 282671672815060918)) (.seq (.w4 137713876556915234 256638905349378918 107315493032010518 238902313952675766) (.w4 187958762011041634 102530415017266326 176842046736239438 12315765082362734))) (.seq (.seq (.w4 70375187223494 39337332770808226 179797709966608770 125332362095825982) (.w4 174729794520288158 224128545539294094 173463165670595578 103479853168925822)) (.seq (.w4 292066678586149866 185703118210008326 298433932291145990 172622361457918350) (.seq (.w4 252105409476105334 176845370763711406 102563825499966934 103410556901198961) (.w4 62594902822297641 56647773227524137 124623997543974642 284679248064318351))))) (.seq (.seq (.seq (.w4 208506388022758966 125049100288204122 138137785615978314 210614855182556286) (.w4 72833739789110146 39342491093501978 103375909394251778 69457225603161202)) (.seq (.w4 109145115814071894 17382057079672650 137999947192797642 22873860093973314) (.w4 256636685003852162 130541775133247875 86771089295213666 68471895557344130))) (.seq (.seq (.w4 112663819129392190 104640369261481822 32023110930992158 224128545539293678) (.w4 103342865131704146 69457225544832594 307443656920073202 224128545539299110)) (.seq (.w4 109151566666073810 173463165776105290 246895103249816702 285594162918919394) (.seq (.w4 12879058897281698 66357732202579210 134160024212277074 126313637512546762) (.w4 104645858230601530 174729794547420190 211002705696460626 85786068385467602)))))) (.seq (.seq (.seq (.seq (.w4 135743998407415654 126313637463658214 180360591093598014 174729794587135466) (.w4 191304001402113826 282108297720825262 56655925229200022 184442102988346522)) (.seq (.w4 270569657508861807 311522432658638254 125049100416258990 178112389640454530) (.w4 236799080421498706 70388078281838 311954055408059838 64960583898305386))) (.seq (.seq (.w4 121531036905707374 138416430107920222 130534434918304130 95637585212414978) (.w4 172618371380743146 61435729917186862 137714963397151646 251995766575928166)) (.seq (.w4 256639030015495970 10914837167642479 214132623267659782 256634953905675318) (.seq (.w4 8973889667137934 64951899267731285 131661924007091314 22875504772186134) (.w4 199078999116808518 9360492761519814 316029223526534650 137998439662554142))))) (.seq (.seq (.seq (.w4 61432938029847362 138423010056667218 335735735072300158 68470882102086258) (.w4 270570452111003038 221875663574865922 6685359298513354 293790028780343014)) (.seq (.w4 125050526348680046 14007539929911114 256638750651122618 178525506356420447) (.w4 123787337922315526 275636331644230515 256640206805213858 173604998581491715))) (.seq (.seq (.w4 8940814283774834 138002751853105962 216243239098979138 61432341251031994) (.w4 174730864104509014 335731372465231559 135745291297170686 36241000649527014)) (.seq (.w4 125330957671796190 174733423794259666 103342762007667478 9366586045467082) (.seq (.w4 134193343339109230 2891717919572990 211039804434351034 61437538087670570) (.w4 137714963397151646 5999 0 0))))))))
def a16 : List (Nat × Nat) := [(409,1351896416920703454026823884859),(1790,5131944855006893010396851382386699),(206,68460373727778176118344804644426162204),(2005,6510849096038957375224868526989323),(831,45310119220895557738265154155015768161904375472156),(1592,2821372333049841898503269858250126402898993163),(1428,150217740941226746855055500),(794,66466288345189185930791899595442233360),(895,675159432416253993304040641371041627381825),(1763,29232854063140646193369760010978293061191918125072),(280,9330534886673944923581603852197964),(2184,21269615559046814653278782073340141579),(728,1272630471083796199568860094475),(734,10060706589304714558450731576582256),(444,2314920035711836219),(739,699662751974778546409726815372549806178315),(2022,2821381864944651629923061648908246229664890904),(1481,5131944855006893010396852389019659),(608,10304095504548534531478856092049532),(468,63639386761098204173561077258222944260),(471,209003988661323953292430245133119749089801409209727701532661055550),(1529,2341843273824108527570264964274138125979273787226548846650),(2382,118241329838279915843808038919251776379069674924654596),(2004,2515323351306475495771073791082500),(63,27086184710204610863990733304546697227),(1756,1003650605026534441353534120361441355511201796),(1536,25922542306421187145396957329309802502),(255,10060706589304714558450731509227632),(1499,24909090751857586172111459105361232649964113635687440066936843)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173463165776107373 211078880162552826 287879621401317137 289714272485967442) (.w4 74124701797118 254107838320152190 180501332847558738 136308082312287078)) (.seq (.w4 210790236772565130 107315253397886881 134199626980591542 14711291762115582) (.w4 61438354033018758 137714963397151646 251995766575928166 256639030015495970))) (.seq (.seq (.w4 261426316458497903 127439842386578658 212901063097782050 116046037247004389) (.w4 205164233444363626 57078416765556461 33566412831523846 36380912682369106)) (.seq (.w4 134195886150454910 212871711181185554 39482627302556046 119703661439818030) (.w4 68331213920734034 113367480760339278 208506748870790274 179796361280953338)))) (.seq (.seq (.seq (.w4 104640197462135870 137721276866301778 103484929688673406 210616934923051494) (.w4 84937159493093286 109429498275891562 196829059127774914 637147669659970)) (.seq (.w4 63683715688505386 292387584685447906 33848828587213874 180360586858267022) (.w4 184441750722776570 173463165710832662 174733423794266902 61439603868896798))) (.seq (.seq (.w4 40893438202644271 4292620097093646 136307167509119099 79141329502486) (.w4 298161291912873694 184301008941421422 211141544798786682 123075232193907350)) (.seq (.w4 124914027947000971 136307167523972186 40894357280989210 242138850906415146) (.seq (.w4 185281030287201234 287184364962256030 184442102910096394 61439603868896798) (.w4 187960462757268078 179795966212115282 68334478111477234 84937176705730910)))))) (.seq (.seq (.seq (.seq (.w4 69459446081984050 109433041642784558 173463165776105290 222020217956179070) (.w4 135044064747529286 124764769153126178 127161653059195974 39055509990966199)) (.seq (.w4 228068744213236490 127304774229102370 131666373565423406 128004729366322746) (.w4 123497581983632490 188800360968290422 187961837134746670 112663119051033482))) (.seq (.seq (.w4 119703661332728854 93945385284078830 68470881945585894 84515445259306902) (.w4 109426109654305118 180360586905457730 125332001327879230 173463165710831074)) (.seq (.w4 61439603868896798 137721276764981174 135707144437832830 39058451943328278) (.seq (.w4 251290880832373354 125050766867106922 137721276769438622 256635246074336102) (.w4 131666184691941495 75231933563734062 188662419255135698 324159378651026686))))) (.seq (.seq (.seq (.w4 131669869712443546 188659266734067430 180923614071424614 128001774466568010) (.w4 35258835082776190 316028149772386422 324229321239498570 328131560885651745)) (.seq (.w4 21744640008064670 77481744839675334 103655700717438566 73115214766344094) (.w4 210623544848877606 180216980296502190 69456010037629950 33711960791261974))) (.seq (.seq (.w4 14288761455842558 324231820684103294 134193858752091377 68330273312410730) (.w4 67487394513495038 256639012935763894 138108555010970470 180216868854500366)) (.seq (.w4 125046446078104574 135708639174790814 251290691757476374 68611610847939106) (.seq (.w4 131662435137030446 180215541648526802 69457143928001546 209877566032645962) (.w4 130538163021088726 88174821773870054 256644703706746598 188800369336197910))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110274785644090622 68612160644385158 135747997127350582 180501332984140866) (.w4 136309589802292294 316458190997523906 88179000777444990 123221003385246790)) (.seq (.w4 80433910948662750 316454700125849502 134194296839147134 188803100988867578) (.w4 174729794718209278 38776964140532731 91549861887970786 76070706316773406))) (.seq (.seq (.w4 134193858894956650 13585151503180850 35820476187738518 321665393204601854) (.w4 256639012811510774 67487506463658854 82376509622259118 82440799918689734)) (.seq (.w4 135041638045254741 134200254159585898 82405568369992718 123218864531770850) (.w4 256639012935763894 134161424273314662 36381746815509758 111819746476756830)))) (.seq (.seq (.seq (.w4 316031551409293438 174733423794260962 68611756903827354 101966395597065050) (.w4 179797705673348318 134195671429319787 104639402809298558 174729794712962998)) (.seq (.w4 130536350714599231 123497581983632950 111819737886820646 68611610847938862) (.w4 107036595918277458 33715963874448430 64670995496767170 138000797589768062))) (.seq (.seq (.w4 182330903279375170 61435729862267690 173499471210942282 203726385815953321) (.w4 55493446014930366 174729794547420190 33708603238584146 251991450300519390)) (.seq (.w4 212697786943026 312085554379554818 256635521070864978 125332362106704686) (.seq (.w4 44123077366058394 52115849517006978 33466894389673986 76775171279365065) (.w4 119560157881239906 127439842386578658 137717140819219450 256638969780704102)))))) (.seq (.seq (.seq (.seq (.w4 38633241597216903 196548271250539598 76778495432397746 132930373956995738) (.w4 126320663991491674 182612378262773778 289711949042357494 212173660163562)) (.seq (.w4 6262841902563494 501753240683626 122512123204534442 14426612774016118) (.w4 174730859742299858 35016282262799590 129128730851218865 204283129667328318))) (.seq (.seq (.w4 184441982657957714 125471527628115786 203551173771202278 286621475077949322) (.w4 138275649617597906 5137100861546846 255371911561419902 61432353932383082)) (.seq (.w4 46800547240809594 44130018287355486 289713413330898410 40041041707303907) (.seq (.w4 138135913102383306 26955247044335218 135742233287131910 226947255276736026) (.w4 279012700006059370 104782919401016770 119700435849250406 84655684516120478))))) (.seq (.seq (.seq (.w4 96904239769389410 180076960082630066 126315952512766982 188804913516192738) (.w4 137715457140925366 313953955504921726 138283178955449549 256643939090506458)) (.seq (.w4 20764116201051254 46796595750306678 296578202633307742 327432696709975518) (.w4 83671011723774574 297311820487134246 300553502760314062 184301249464833022))) (.seq (.seq (.w4 44121642996272970 136307167356060934 134167085205884610 138417061618452914) (.w4 104923407586494850 84796422004475810 195420481618119010 297312164058041322)) (.seq (.w4 129135774645947030 122235789301191482 287324398167589858 125330575396639742) (.seq (.w4 132926697452146506 33430490220272730 61437207227729126 35013782591050874) (.w4 57075990129086181 45389800897290551 138278798081858722 7331))))))))
def a17 : List (Nat × Nat) := [(1497,23295503661481857542352161422711012653381080817675),(1457,25612138415168890091597349804226877353295194973812717542154251),(2180,174245674960452126170246529722595825393675),(30,5456285133814461482674179497492484),(1340,20490421819494805176479685367999618297443250960783675706703896),(1621,23021338324518599534698784037578929335896218484790),(2303,3568447300192253044067088631623426119332896784),(585,38733361836566127950171402152318731465389871833120),(1232,60452305056200334252310539),(1790,10507164669790834229178670034026507),(459,901280800904934647548372402248),(1814,60452305056200334252548107),(237,2150187987981815864612867616800772),(248,10425653761560311045959458308358155),(2125,89395471272478380275490794964962107464),(1832,9718508196633661404204671277049163280214791952684262987345467960480448526)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120826829812602505 76219007478992422 226807591566515158 93945385278967114) (.w4 83671011723774082 179797632616565398 182612399604569086 180921866120793594)) (.seq (.w4 109424743681953178 129130702325354314 229721977047424126 32306213751819742) (.w4 182612459684562814 8098582996946390 50603611807753290 326901817394793978))) (.seq (.seq (.w4 131660893192914009 138139984685633278 90427446492727174 68470881945455746) (.w4 84515445259177438 107318298545559858 181768228089302874 299143267639299934)) (.seq (.w4 179795253186202954 125332297678525438 44121642947644898 132931890081762342) (.w4 38747123814177918 124767878741165034 210334729937686362 105210401562233182)))) (.seq (.seq (.seq (.w4 14429408802837502 132931890081762342 209737253822336598 134197178857884430) (.w4 326868604359214962 174733423794259558 214247617868399002 177262850226327006)) (.seq (.w4 138417366538460490 118299834151143810 68611623752240458 84374707770820502) (.w4 107318298523276534 125471690973717474 291117515725013598 43698996577239058))) (.seq (.seq (.w4 253258422448227542 2468191123737518 137996837672915766 51168043493561782) (.w4 70409551676510 179793161591522274 172620102355850238 125332362106704686)) (.seq (.w4 14429331488182090 173459094025471698 35016282339086018 126030577880076121) (.seq (.w4 83815150876429178 210474999120596094 134197419349051826 56933788028309330) (.w4 79184282191414 180074683815892954 137715457184830470 61432354015351654)))))) (.seq (.seq (.seq (.seq (.w4 132931851303060710 237882608304725082 264349742970904546 136308481698235378) (.w4 138277496556948158 112106641635877570 129130453287505406 112527243541812670)) (.seq (.w4 180080039537871198 14429331442177030 137996446794450150 256638866775281482) (.w4 212305458389228487 204429089657389126 122515825694805846 132931890081762342))) (.seq (.seq (.w4 258998402507283582 84514951323388210 179797641261943910 135008413393556478) (.w4 258468338185085478 68472518328912226 180361329872279122 26392335791492134)) (.seq (.w4 122515825624292834 212273556564672922 136308198193432510 204425421931747946) (.w4 51164272624473534 288867918949713778 109431031618276414 23718478128287390)))) (.seq (.seq (.seq (.w4 34977051892318846 44121342423666370 137716926016979354 125332001396822886) (.w4 12037042219353810 136445233419986022 174031415797153946 110269134368346942)) (.seq (.w4 172618629210115590 138837671963069930 38461830499210086 122230755675540954) (.w4 22454250263877242 68330629811999570 82263589608949658 180079116179016146))) (.seq (.seq (.w4 125050530636829702 4577707316024558 1342338509508294 204250591813107874) (.w4 20058964059948850 16678571517347014 217095931905512254 57496574835360418)) (.seq (.w4 129276464763176150 178671676914344286 314344441128489946 51159930546226590) (.seq (.w4 5700381563618594 184442102988344826 14429331441913322 138556196913350354) (.w4 174730885508566890 244392733814194655 174729691420759902 313211647676155583))))))) (.seq (.seq (.seq (.seq (.seq (.w4 259598812264075118 277608426121135806 184301013095749658 14429331441913322) (.w4 136445134588020434 60768704312841062 325741158131376597 88456021916845978)) (.seq (.w4 136448939944513186 32300286522754158 287174860022025690 306318998186558910) (.w4 43137421280485394 16818132017414350 180360586905849706 256638652034257930))) (.seq (.seq (.w4 188382881389024042 4575314901008794 173464467112398690 118151648004510566) (.w4 123640582983722382 188382881440011266 123678400262377158 338270758860819585)) (.seq (.w4 174731104507595810 2466735222859151 68334675772645246 112519795931022766) (.w4 120831567104770050 57070071712256874 338265218414347858 172620102357814790)))) (.seq (.seq (.seq (.w4 44123077366060154 123641905875452034 138560118193064994 174730885508566426) (.w4 321799924367656139 229053219500132682 203017557133954650 48063413656819738)) (.seq (.w4 232287226709082274 123641905797210130 133067808606981154 180360586905457658) (.w4 187677265561981738 61432354015351826 180640794703627494 174972396882826050))) (.seq (.seq (.w4 32027371705537490 288864929887094214 70375187350986 312085554379554994) (.w4 125895015557438034 184301013234424958 14429331442177146 314372504241243858)) (.seq (.w4 213858969673731877 50597779293802146 46514953434892190 138839617567393214) (.seq (.w4 321806053208031246 125469272662286770 33433994959328106 122232100191012406) (.w4 271271511081815786 326582074320553542 314341241148870154 174731164680655866)))))) (.seq (.seq (.seq (.seq (.w4 184441746506059258 180783031299542506 61432354015351618 217061985303463142) (.w4 189925414602080326 283664841056387074 68470873344511258 87331049750597354)) (.seq (.w4 182470008700868062 123641905761293382 122516212132547618 321771406942737422) (.w4 83672265869167950 129268935775295854 174870059462890830 51164633486925522))) (.seq (.seq (.w4 70542733411670 123641906072068114 179797632613551138 256638652032160766) (.w4 180783031248032554 4575314857233818 67910066589863462 67487862714077038)) (.seq (.w4 173464467045688038 178957377214059366 110274056301249010 287324397915937786) (.seq (.w4 215205827380830 5700046744911874 338263264299917990 67907884812406638) (.w4 14426939032937190 172763098991758746 180638441174013050 176697468228178754))))) (.seq (.seq (.seq (.w4 136411364410069922 9785200489866214 17108596357923090 112528085255261930) (.w4 321800504173333550 50885318793436458 174731078783800314 187678953369572470)) (.seq (.w4 44130847110009874 185568067198324158 21751205818631430 178812414402823770) (.w4 33575543130787334 251997450320940506 123782445848662886 178948251185384966))) (.seq (.seq (.w4 112809301624456786 257481766958598046 264516807313791270 294638031532788170) (.w4 17527291402716754 40471620977234798 51298821007671850 256640301250183298)) (.seq (.w4 316027905026888490 173464467117507814 52148928237474662 112528084103693918) (.seq (.w4 125477291375135790 56650938879117770 179797709966607958 180783031299543910) (.w4 287184191964417542 64145347421864894 0 0))))))))
def a18 : List (Nat × Nat) := [(1391,40047841386436764669493073874376745104),(1232,7379431769555704864779),(878,72846488400300643458351148),(313,6014075468875517009931),(361,12986944728738130690080),(32,5731638631121921823452690776496531010178088971),(402,10425755284130763000964323031769167),(455,16974858686490845471961308212416729754980232336327635781287940)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125897888928566381 138561806274731134 185566233292379150 130678569732441887) (.w4 73537985720420742 88173992917797710 138561561454251754 186410658222511118)) (.seq (.w4 296640543016257311 67484654578508289 286726797460966906 302938639861875494) (.w4 136445972098390066 130684106063553510 277325946083680494 321798352433253502))) (.seq (.seq (.w4 33433994837429742 64109707684808274 173036830140993114 56651080347487634) (.w4 20759546213106950 179797709966606686 61435729917317930 44130847116825814)) (.seq (.w4 174730885508566882 185568067198324158 119563271866712195 326307891990038670) (.w4 116044426671492458 129271624448418790 57076316592344834 124764760563057594)))) (.seq (.seq (.seq (.w4 124062787039203050 94225928261668030 112521715800809162 105766445228559406) (.w4 321806053271079862 306323860170804718 180360578318013434 125895015705809930)) (.seq (.w4 125332357800989482 187678953487926994 316031323817448674 185566233244927206) (.w4 11866482630267866 173046609741939714 134335674466111342 129277431380773322))) (.seq (.seq (.w4 19070906808471334 126317408552160730 101826116741207218 22878047603723414) (.w4 172762532150316486 178530960852323774 94091113508279259 136447084525979774)) (.seq (.w4 226519360554469686 22873718190835290 320533574772261482 262694770756885650) (.seq (.w4 178811216003531710 492592000205158 178112639552521486 51160029279880614) (.w4 4573970537055354 180501332986237946 172760534972568646 187675315646829686)))))) (.seq (.seq (.seq (.seq (.w4 138557404052395026 123783953371960334 328094410561359366 21748041562921210) (.w4 180641898673540550 19607044438827798 123787818937942030 250301633837303395)) (.seq (.w4 298157710144898178 33715392526616162 172760534972567034 329784359932204150) (.w4 321800366734379030 298161291992172114 184301073370649594 180783031299544186))) (.seq (.seq (.w4 68471014184821526 122240380744047586 289715810047821394 70375235192394) (.w4 176420495457453490 188101281858786374 40607002491036438 185563724986393090)) (.seq (.w4 174730885508564690 26957948622898771 91410190568852946 68469863983289902) (.w4 323354251494625062 56655680382633562 71002280887902 178111712079184422)))) (.seq (.seq (.seq (.w4 256640382789032906 125050887119246122 186410580879418134 129267819112893878) (.w4 306316382632739214 44125057345195650 61437576585740706 56968830775268366)) (.seq (.w4 268880713194213097 136454862954499950 138839269692998542 130678703150662786) (.w4 4574382848934306 316027904972756122 173464467117507814 39337318779294566))) (.seq (.seq (.w4 226516989676684062 135883022128319374 99153724594392942 221874744305060622) (.w4 70586716127434890 174731083033938378 123788265525808610 121530336880138567)) (.seq (.w4 95641175837575066 129267956559585098 288302649831919058 65093070528125110) (.seq (.w4 66499663948219590 19501511880803546 774058462740914 20767599247949842) (.w4 36240541073998434 172760599276625478 125049083243861110 173464703386981390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 21744463793950142 353769209169618 206956136905646030 129277250871042718) (.w4 176419838570332558 51160029336769390 172622361358697594 61437542393385774)) (.seq (.w4 174729755893370302 128115815510774798 219199074153077086 127023973670789794) (.w4 138846296196850530 180501333117438070 184301013234424958 80293758636461546))) (.seq (.seq (.w4 180781467993966490 35681100356588758 174730885508564690 216243436739272679) (.w4 287319527417912174 20760160548756670 172763099119419394 17099753126958198)) (.seq (.w4 180640807641481834 135856377371497282 208082646546318110 68471096706926682) (.w4 292530860462515178 124482564001041978 39055836301560066 35260777672412762)))) (.seq (.seq (.seq (.w4 289008673908269602 174731164680918018 125050887119117438 188382872850601198) (.w4 227643551003124502 311840964738090214 236657441914814509 105489488590343142)) (.seq (.w4 94225833724414138 65094964659423854 1900259173926754 20900172003475478) (.w4 76213591478567942 138841477265564646 32018807276769062 4855965477178842))) (.seq (.seq (.w4 180501332983880006 173464467045684070 123395357495468822 33570055244680793) (.w4 227683584540083086 35686808357768981 174868423346162614 201613996179130998)) (.seq (.w4 2888874468906590 68472733124074350 99016384649039074 182612399604567846) (.seq (.w4 184442102910096230 227648404475024398 201501562541113482 131804143236878101) (.w4 82827527521640026 39205262605223834 298434920209649242 180214502035625566)))))) (.seq (.seq (.seq (.seq (.w4 172619861839778814 188241903441350114 224799102806988010 134336623534869262) (.w4 138982502570464862 67063481290916258 61439745654853158 180640794740466454)) (.seq (.w4 123391732664701762 22870698740352089 82965125406064642 68613672393975086) (.w4 98876188117896998 88175401770880478 138559873534202874 99329259993240590))) (.seq (.seq (.w4 270149459643143461 284792355996506678 136448751017462430 239897268787416666) (.w4 62989395781288302 638702440875506 20900167997652998 134334454683468802)) (.seq (.w4 179936759477766918 180501332983747650 316029854941909802 4577745924326630) (.seq (.w4 130674901876539778 173464467117903282 21752391317820262 9640520367513279) (.w4 40325119421253342 256640151085457526 292422945156567850 68612877900259017))))) (.seq (.seq (.seq (.w4 226519515173423002 110276744974500490 311953093412850122 67484654595940322) (.w4 182470395025362794 184301013234424958 123782849444913942 180640330964599170)) (.seq (.w4 99327357322728258 303078539828206137 38914141027632806 33715942382567430) (.w4 184442102910227242 305225538124058082 214136252714913369 174731100256675118))) (.seq (.seq (.w4 311953358713492266 211129897125318 125474400810107250 68330922029424510) (.w4 82967272742520734 182612459733715250 138557404052395126 65937499835141566)) (.seq (.w4 127302325999174018 99291408346185858 173464467103354498 311916389628187494) (.seq (.w4 635219533039038 39337345900675074 227086850232491502 184445298330110410) (.w4 65095316800742166 289039760603809618 0 0))))))))
def a19 : List (Nat × Nat) := [(2107,10425398722034420462005789254696974),(408,316950432715549952981739085830),(288,174245343018581121066790923770485247680523),(32,403602306825597264443730141195),(1617,631425892009959857279891644461),(1431,12857067688863428811011435373984170166498214848746248078622731),(876,403616511740871224483952041995),(1967,792320314347832161332965515295),(705,403606538102859403793260716043),(2168,118241329882886850758679135846193279789778188978348043),(2053,7012861849674015280134783652500454611432192910537908444615651062435635204)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4577853330235413 130677788071233394 174730885508566450 107174837130856146) (.w4 216672104391051390 68894151006686174 94226632588461982 134301633575586426)) (.seq (.w4 500683684779514 11895536855877534 93527540812293018 108305097322072678) (.w4 136448940194727834 124764365424886714 127024897006575638 36382652992653110))) (.seq (.seq (.w4 4717736077887346 4577733032083842 180360659920031166 256638652034257930) (.w4 187675315591779114 138557404052395026 4614485107086350 12318767216402985)) (.seq (.w4 322365751986817690 179937043032378970 316033862142858246 94226332039450310) (.w4 242106012629272714 138839591729438534 138986393799035938 70379523875338)))) (.seq (.seq (.seq (.w4 12455643540815878 13581311579333934 184442102910098558 4578029345900242) (.w4 174730885508566882 112804973165880086 67490757588846731 322399914203221542)) (.seq (.w4 138706138502205185 126316059899136702 331233802853092734 180076951610400218) (.w4 180640627278418950 305901157094101862 14010512013853634 76917025447939674))) (.seq (.seq (.w4 321798352408090918 172622361508123642 84656311685944534 133070737956472862) (.w4 174731104512704642 61437207255393046 37788018040670347 33848828663633922)) (.seq (.w4 172763098991758938 44126496314820306 289147177908478239 266490598287805890) (.seq (.w4 298295222039808342 184301245169603578 84656311634039930 112810934605907998) (.w4 180640794703630022 173460301164516198 76950569074755282 123497573564616281)))))) (.seq (.seq (.seq (.seq (.w4 289960426727740262 124769854490345474 126316137194526326 268887095740008786) (.w4 180075963679575074 322361800617169926 88877955315469446 180636706014433122)) (.seq (.w4 173460301164516198 36384627614910162 266215003134564278 88881236649643042) (.w4 83988908064573846 130678123078684525 180219845153595098 277925167075890182))) (.seq (.seq (.w4 136453118968924773 266487540187729774 76916849428467434 86345324653120646) (.w4 180501332983875614 133070007569026538 173464467117506690 127016930007257958)) (.seq (.w4 67484053293402095 331235830128774746 35258728839581478 316027904888734726) (.w4 4578029392168166 36139682498679822 213995338954379045 72837665603392802)))) (.seq (.seq (.seq (.w4 127439885270976866 224832374713158030 180217719145564550 188101406352806918) (.w4 138556196996188638 134337744459735830 174730885508563970 138841301374113743)) (.seq (.w4 70589958830364822 35540203813935030 214417804852003850 61435725484199658) (.w4 44130847123641582 180636706014433122 36138179261305666 221454675027370269))) (.seq (.seq (.w4 213571292813793686 316031770501253878 4578029392168166 125472803232224270) (.w4 93522159191493367 213994260955859306 51969653131777030 282108692983250966)) (.seq (.w4 76494770126395334 98731335971045510 184301009017704230 4578029345900242) (.seq (.w4 316031362472021858 36102994844779750 71426369235130502 11896304661402434) (.w4 129273222262232222 311945624367208814 316029846348043798 180640803413233506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214558245064774502 229050676775685762 70753191658842 306598527624347658) (.w4 180075662994507482 316027905026888822 4578029392168166 36102994889217038)) (.seq (.w4 71426369235130502 291082194823222082 12458997898746702 129269962494118222) (.w4 96899850246881414 315470108967374466 179936214016926834 172622361508647934))) (.seq (.seq (.w4 133070007686989522 173464467117506690 125468817635349350 86598758910985218) (.w4 130676998070405030 180641898518615522 298295329521830303 86065211178157950)) (.seq (.w4 86629664613540614 4578029392169438 44130847111189518 198897636653732674) (.w4 138837908102250498 172617542693102894 86627705835032034 4578029392169438)))) (.seq (.seq (.seq (.w4 4716580654228246 61717629935619714 68612744856931822 174730885508564974) (.w4 98878103707877731 127439855351959402 61717630026711394 4578029345900242)) (.seq (.w4 316031362472021858 68612744856929510 39302828201674734 122239500187140098) (.w4 83809455652406054 84516806811913986 124766740600916670 112663694776928154))) (.seq (.seq (.w4 67484074790686570 125050762572010490 4858662631965698 61433797135368822) (.w4 71426369214159142 138556196996188638 44130847111189518 65796155568919362)) (.seq (.w4 216251378133828702 124766740632371598 180640627367289990 76494987829810022) (.seq (.w4 269550488728571590 298296119518765558 138841408631282814 36101049110823266) (.w4 226520206791609838 88877903656192310 4575315138121414 180641838433636194)))))) (.seq (.seq (.seq (.seq (.w4 135143550239314754 78751960107652810 69316225998324630 130678702933346426) (.w4 13581595159105082 138837908187185558 134334609097032034 220891316970653402)) (.seq (.w4 68612057554688294 172622361458968558 133070007569027886 173464467117506690) (.w4 71460806478992230 53418718037738985 198369492157142162 126179754953612002))) (.seq (.seq (.w4 83813003546401274 136447574352528278 230459752517011350 130678702933346326) (.w4 182466568130074082 125895256221881342 61437538087541886 133070007686993134)) (.seq (.w4 173464467117506690 71425622106903398 311953358764346910 184303573141625338) (.seq (.w4 6966863402208798 98449783949430550 65099220961006746 72980906784261970) (.w4 130678999284388962 230461182740989850 136448007958628706 185284710938385186))))) (.seq (.seq (.seq (.w4 182612382373577730 61435738507121450 138558769732850926 316028145635624942) (.w4 180636706014430438 269550488728572738 124767771589018606 84096698964709158)) (.seq (.w4 84374346991605698 69316226234255254 180360586905457658 187675315635821694) (.w4 4578029345903634 174730885508566882 98771128871494422 9369159771161905))) (.seq (.seq (.w4 33848828672410790 281689095983145246 180638441296302950 71424414967862082) (.w4 226519549706936135 72892101362782 320671795357879222 47499188243997626)) (.seq (.w4 179797632606471334 180783031188526150 138556196996188638 138839711999533846) (.seq (.w4 174730885508570950 130684866270495911 31460899825589182 45247113243722086) (.w4 320538346399008014 182610836269892774 61435729917186862 41914231675229398))))))))
def a20 : List (Nat × Nat) := [(32,49267859656869496012251147),(2290,10060671911265069826821420061827137),(2119,221890025774827627634796546525176294277131),(1400,8113461546555580263109057518772257),(596,11115386933306190796853587141468223),(1974,585351805085375264159593378012677987115071),(543,41542817179024594556169704141912227884),(2332,347130055537004962178448045288843679064075),(615,42373219565782318150933676198698950689),(507,49268265552794762307297291),(1316,21270183535845799782792107627519410180),(2001,403607143045452112668981321739),(297,6985379555276225529488696819934078047405338142374465130759622208423854091)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133071523676357797 281690319994945666 41909919521248270 65943718947129145) (.w4 4718947245032458 84516849747036058 96906206985656722 172620033636108210)) (.seq (.w4 44130847031232210 281690320030205934 180636706014433122 65205088770265922) (.w4 4716718178633374 138701036170709742 228350262344355458 328980907871642818))) (.seq (.seq (.w4 129268660923335570 182612395309342394 316028742430954282 138840867371156710) (.w4 4578029392174918 276800787586290702 14007368168312409 281690320186179970)) (.seq (.w4 44130847005676542 180636706014433122 249852823816311618 298015731139281798) (.w4 129271547139007602 124766740600916302 68335079389208446 112663793356572570)))) (.seq (.seq (.seq (.w4 14716905285160810 281689972098533246 4578029345900526 180360586907946850) (.w4 61437538089505862 44130847110009870 82968273474191491 131807570716335642)) (.seq (.w4 226663413799787986 178530948039778854 47500287724552198 184303573036900462) (.w4 59040194731512846 67909680260644882 331515869425665250 173318219099211058))) (.seq (.seq (.w4 45393679180301742 96761187340976390 184301008895937178 44130847029658850) (.w4 4576040745897706 174730885508564690 86071035211844287 30612489053340654)) (.seq (.w4 172901289606980550 316028690951900562 67907562685924582 173464467045679234) (.seq (.w4 273493410393559910 68754495859527014 226524205277846714 226661966286360226) (.w4 178392959150784702 135178368302781394 45389229458661658 173183301521442118)))))) (.seq (.seq (.seq (.seq (.w4 184301009017700614 59040345055630566 43984307240239122 134335279401732526) (.w4 4576040894662214 173464467108857554 213679977889207086 86490099424103942)) (.seq (.w4 68330148805544238 98870952548181398 4724539316967358 173181643700375170) (.w4 126458137455692478 125898889596831374 316028690949407970 216244875412440294))) (.seq (.seq (.w4 129269257811855242 174730864027046926 68331780980771519 177823266388120878) (.w4 125895170322140654 178111484435141567 216246103813595418 184301013234424958)) (.seq (.w4 59043235561542870 129276589317359370 316028690875092474 67907562685924582) (.w4 173464467045679234 213677645677663078 86490099424103942 68330148805544238)))) (.seq (.seq (.seq (.w4 98870952548181398 4724539316967358 32162680368336514 180360591123090906) (.w4 301670825671986698 123779963303038554 134335279401732526 61432053316781638)) (.seq (.w4 96797539979826190 298294139776212265 256638587529793386 43982339927511850) (.w4 180641898626351234 55952481454101314 96761084157698094 301670825666086542))) (.seq (.seq (.w4 180640408315039322 61433986106594114 58168974403241186 224406945289405954) (.w4 43982537550533754 4724538203931290 252420371330961262 136448214102379126)) (.seq (.w4 275919674913792922 51730546928590774 634699547739262 58478228150484998) (.seq (.w4 40607002465863290 256640382859936410 187679065142399786 56510201161913362) (.w4 180638441061549962 96801414041506626 45248681197248437 58337490662129682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 311953358556992630 51761835650516246 124908509104377637 138980887839055618) (.w4 204007182138807474 134339441098691586 184297083455738726 130643403719771790)) (.seq (.w4 288867429327771238 33431709804068866 86063841284132334 87188989512714134) (.w4 182612459847092926 316029854942040874 134335274930210022 61432053316781638))) (.seq (.seq (.w4 301711323025183758 130677418750845757 174726019262775682 52149120400856078) (.w4 322218481898689330 184441746319411054 40748842649355490 58476445923743978)) (.seq (.w4 192739996794160562 85501754472604046 17383306832714566 99581645120800666) (.w4 56228868090176486 133068010389835626 130678702931118510 301674575136096654)))) (.seq (.seq (.seq (.w4 67907180361354986 44130846952721930 173464707674871010 182612395309467346) (.w4 172622361457922918 35260776393053306 122234264779920887 197810639658490290)) (.seq (.w4 136447084530043114 129271620340753386 123497573675370006 58618742604629622) (.w4 351863048306746 179934478786692554 185849537879544902 138979753783788894))) (.seq (.seq (.w4 137717372755051874 286193541761408126 61437572459856538 72938804460980106) (.w4 122240380808791962 182615715364278122 174729652856493174 33714592617177878)) (.seq (.w4 197813517182868731 266771785628589982 289708714752803314 14426019952002810) (.seq (.w4 59039378512743862 291687290155894398 67906553510036946 186130987141108522) (.w4 256639012686468258 48488306063904386 174729652802488018 220045663720342995)))))) (.seq (.seq (.seq (.seq (.w4 127023105986992886 71998954079722 119982731258824314 74663687954566326) (.w4 68475490598193962 120973743313593170 125332306270424938 138981269903316182)) (.seq (.w4 232890691179579654 53418718290314729 193696491502376054 40323070903261394) (.w4 127157328097902594 133071498035403226 232893190845436774 135179347569214169))) (.seq (.seq (.w4 52991463393533182 219626685385215650 96476362218218322 176977406639279470) (.w4 299850060260512682 19212318626488602 129269863614845906 184301008794886434)) (.seq (.w4 186130987142811126 126456835957789858 52428534877327046 130676237683596414) (.seq (.w4 232890691115091302 186272751246320405 48628790342913866 174727466591522670) (.w4 58766802970116643 38350972019738062 189644240188015678 22025939032670790))))) (.seq (.seq (.seq (.w4 184443584530943722 126458313554203822 52428534877327046 130676237683596414) (.w4 232890691115091302 114493608441619153 116040148908575822 182611055129729922)) (.seq (.w4 180783031248424426 138981270024556362 61433397700003170 291686052335293286) (.w4 70383825125934 177118925836190454 24983341648126870 80294883911607218))) (.seq (.seq (.w4 124485119629133898 100563637924464538 81285608600046262 17390187320249946) (.w4 138845501700251330 127445709245714278 52428534877329882 172620102355324614)) (.seq (.w4 186269903563330678 138979753783788894 180783031188522338 126457965728173898) (.seq (.w4 224697212086158803 179935359418046366 232888359105663990 245939089527218217) (.w4 129268377341599458 230888184325282266 74663687945522378 216893418))))))))
def a21 : List (Nat × Nat) := [(419,13614273640482306908192),(367,19554125232216782528544),(399,21270224078382086526570063162708959243),(436,734140071884218379),(1405,747749032103287418402078318603),(1854,86070109185020224397353658834833743876),(1518,85407645122546358591235365630300872746),(136,505137873156326123885742735371),(1968,348491185613321948741437076701839838625803),(372,61661563214456312174338059),(1654,304622785069876611876792703072748053731882121310109606097711234997024939209401595023755820138650753155083)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187677265557789145 174729579761831754 244393305091381723 179942523397676454) (.w4 289680394854534746 241722921944942414 323492575410457046 232852264064190406)) (.seq (.w4 261141349806444290 259310877565718378 182610780280128910 185849512166100470) (.w4 126460465288381790 48488306110170578 174727466591653506 101123491200146635))) (.seq (.seq (.w4 120966871491086806 19214765824903858 2471184824730246 223570586447586070) (.w4 184441746434623118 48349007516996782 48628790342913866 126454508085645166)) (.seq (.w4 174729536962102738 220046600060180191 68331441584676734 230882944264898466) (.w4 98310708506204242 205937667904965998 115906966130065802 130678999335896530)))) (.seq (.seq (.seq (.w4 174733423794259302 125328608250758498 79594460741932767 179797632698882158) (.w4 119981777789192938 80293823143939254 323487206552701002 96338347876616454)) (.seq (.w4 125752770683932014 52428573568734422 138986101740341994 61433397700003170) (.w4 312793299678106470 100425739324296494 82827097938404018 114352862354409574))) (.seq (.seq (.w4 320398639732819866 172620093713353130 185427325414477290 126458382275777774) (.w4 48488306110172606 81278835327179978 316027904900402818 137713232347600926)) (.seq (.w4 313601799325162622 116745769040028342 105492525079267790 231171145364998038) (.seq (.w4 115200491339064022 75648850373053622 179797709966608362 98310652676478022) (.w4 316030018054721390 174733423794264094 52152497436658871 131808030210457602)))))) (.seq (.seq (.seq (.seq (.w4 319407893875458550 174731164683150390 126458150347543674 316028965803593150) (.w4 119982202008868894 80156856825842871 100981246050109426 14148028345551682)) (.seq (.w4 138699348246076958 109855563453765554 114492036357360562 316029519887925894) (.w4 179939508233898246 172620033636111350 185427325414477290 137713107850040490))) (.seq (.seq (.w4 98306735606795786 48628790149058414 256638630630852306 114389726054518634) (.w4 72149216336417 17663566367236278 213432565289517318 179935458092456834)) (.seq (.w4 186271333783639038 138979753783792810 180783031188522338 259310422287781706) (.w4 205973551432273382 109886126341819994 72149216336417 9218844536545462)))) (.seq (.seq (.seq (.w4 172622361503405050 235420508572947630 69879510974014349 136447892086917014) (.w4 126456836082833954 138981269834370494 61433397700003170 138845364251991242)) (.seq (.w4 174729081574463198 316028733991197219 72979571158876230 130678960665724826) (.w4 125187595824596326 174729081574464638 311951465772780595 33144101829412494))) (.seq (.seq (.w4 134340617769657110 138841022043851826 172618350082725598 137713107850302582) (.w4 61433397700009086 331094584872768358 124764764954108606 59046199198291970)) (.seq (.w4 172760534848307598 48349007517783158 48628790342913866 174727466591522670) (.seq (.w4 331128039268484562 204145883806631957 82232108610815958 68472810398878118) (.w4 138846017271693774 289708272300917870 203582624558153746 312931607145021442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 316026470640190122 180224457869956778 125332001327879166 48349007516996782) (.w4 48488306063904386 137717381344986834 52428573603208318 287712715796187018)) (.seq (.w4 74532923180010 14435559318947470 48349007517783162 48628790342913866) (.w4 126454508085645166 331089040923232138 218891512759784294 102811980355541006))) (.seq (.seq (.w4 96900314169280406 58198707513134594 59180227977483638 774178594299986) (.w4 197807177706045446 129269498635554598 180360586907948026 125332001320539206)) (.seq (.w4 316026719559421450 138847632005171123 126172801155407666 223563276222013710) (.w4 123216098459321790 134334622268327858 52432627952854210 125754574560890378)))) (.seq (.seq (.seq (.w4 185849533640152238 130682589939041630 61433393412769126 126602090681832294) (.w4 216244042090091478 33848828670838546 226525111567846914 172760534816335046)) (.seq (.w4 112662887065522018 48488306249369498 187674924754736146 123221003496001354) (.w4 635133493977150 61433389001409982 2891717958731419 59465649737630650))) (.seq (.seq (.w4 256640142332592526 48348951670625066 77757217081042 306464666529371106) (.w4 128148456153482230 298157765997691286 138838561174652514 332642921486159558)) (.seq (.w4 172620097948290650 125754574571770670 80292212601328814 48488306249369498) (.seq (.w4 61433397700006930 174733423794263254 134336086767077019 22173066401911654) (.w4 86211862828223942 247771369822816562 48488306063904386 137717149415966418)))))) (.seq (.seq (.seq (.seq (.w4 174727191797505150 47930553232426651 126174493382610794 197110976486116954) (.w4 73116567824307490 133074208067094430 188101406315840118 124065428426133322)) (.seq (.w4 47930553232427039 266208904265403906 112520607820093626 68330694278187030) (.w4 224830764229660010 99575138184013038 179936664944053994 174729820427456330))) (.seq (.seq (.w4 29209940577985302 138699318097551866 121106694017060714 224830764229660010) (.w4 99575138184013038 137717123596487114 316031362432834686 225005045446908151)) (.seq (.w4 74383784858816277 39058451987240730 68469765260380466 138844080241446598) (.seq (.w4 14007290779474170 51722227528958358 211125559959634 197807177705914958) (.w4 136447226405389290 182612386719532698 48349007505199914 48488306063904386))))) (.seq (.seq (.seq (.w4 188382872857937618 52428943046676298 188275391420109670 201467941828366057) (.w4 214564173103957914 174729794588709886 51870858178306838 83815494473810526)) (.seq (.w4 17665086750529830 112661435381648670 109292497455621258 32162577063551750) (.w4 172620033636114722 130680438205650038 61433393412769126 138563889286943970))) (.seq (.seq (.w4 67487862665315794 201475864744924006 331227768469784978 88879888097938174) (.w4 138701031959236186 127439863795351970 48628790277248230 187675315520212846)) (.seq (.w4 138563889286943762 188281219559130578 230743173276048349 137715457192039422) (.seq (.w4 242600066220233574 289151228105396005 70446013001043482 101823575041051266) (.w4 182470214792060002 184442102917436422 134336662178434538 238134302))))))))
def a22 : List (Nat × Nat) := [(823,2843689418449321518842367702048448322397675646),(1450,4868288396927566053693869524230289),(372,7527005730941675626507),(2363,1064701279093186173444589494318),(1598,10506605125124502145457144356888580),(1337,61661230875806716150284299),(1723,347130055983289773982797259537667126853643),(1816,859451978956484317514960827115968092009035278741598092146659207741451)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182612382494822217 269414540128751466 186273571568027470 138839583238587790) (.w4 179942806804300278 217232258212500550 52428943033572450 48628790149058414)) (.seq (.w4 125195640298341726 174733423794263270 128142597980462571 273105221556178710) (.w4 101545630695099170 122237305490704294 98305674643185130 179942806804302094))) (.seq (.seq (.w4 50033691201573958 255656276999871966 121395728138831198 242565298228236134) (.w4 48488306067443554 137713507154202242 188244222664708966 239326188543969143)) (.seq (.w4 235074094667078530 2181433217458550 174731082910343350 65802164225676406) (.w4 84520328675530682 122237305490311066 9219317014659134 239325561511674358)))) (.seq (.seq (.seq (.w4 138845334272937562 121388813283302126 316031774737245214 180360586907948026) (.w4 186131012899902534 48628790148928674 187675315520212846 138563889286943762)) (.seq (.w4 289115731209160146 33149333076248398 256636272465215558 33184491606053674) (.w4 134342886588620945 125186045587161938 17381090562736186 179097832267522318))) (.seq (.seq (.w4 206958327230957326 40322989132946146 184301008948761594 186130987142812794) (.w4 256639012686468258 48488306063904386 188237990679611090 230283655735611242)) (.seq (.w4 133070999731899054 14429443045264870 289145717724874218 182467783862591826) (.seq (.w4 184442102917305342 137717304033350830 138557537031494782 188237402260440530) (.w4 53450393462048094 102952722076470217 124062606470743962 217087732625510050)))))) (.seq (.seq (.seq (.seq (.w4 176838172507710358 63967127827975666 53409878983640186 182612386719539170) (.w4 125752770685506346 48628790276592814 188382645223888110 129271122062413642)) (.seq (.w4 48349071898117038 84483427435480786 242422890029190430 98308840108132614) (.w4 33003926838250982 174731095961439706 106474522141824239 28359777599327086))) (.seq (.seq (.w4 96620467032490658 106154200323525294 102847057188296718 174729614112397605) (.w4 84093219908127187 68330625511787194 102951562310650730 176838172687927418)) (.seq (.w4 61996553915665906 55663628899913242 2603645805986938 305901694996514286) (.seq (.w4 180074627935835374 184301008948761606 130676233376304618 61433393412769126) (.w4 256639012809807062 138843276830117730 311250225160754022 131804718957139994))))) (.seq (.seq (.seq (.w4 174729377889847770 224689832267584302 101827328849020918 220614132815693730) (.w4 179936656506815086 122517255853118530 101123491087030399 133070231075883350)) (.seq (.w4 188520346078615678 98309372769407998 125195923834077686 182612382378430282) (.w4 65795103472980838 2463187585409206 134334471829130842 49611491622724638))) (.seq (.seq (.w4 179934508921063294 125752770685637702 137717304032695470 138979753783794814) (.w4 52428942864876898 53450393534141670 234970078060675377 129268845503650638)) (.seq (.w4 48349011878286330 174729828953687762 188349115362905490 174729828808460158) (.seq (.w4 313739375604600210 71567459076741362 101404442063079318 182612378131698682) (.w4 89163930227280134 174729691468729986 89158725909383655 71572411033781162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121388564175192566 10770238535568106 138839162316462614 125332362105132026) (.w4 185849512166100470 48628790342913866 138557932084203374 188240129607009746)) (.seq (.w4 232577012542899695 14144124141503058 123081305374392374 80294759552846042) (.w4 68475490447722598 323488061260498930 237081406633086554 98312177340190406))) (.seq (.seq (.w4 180079103338947614 172760534903624710 185427325414477290 256639012814525610) (.w4 188240129489571458 52428942857407850 174727466591522670 112666426194830367)) (.seq (.w4 290695371883744770 70375487898190 23292228274425434 227650122577813794) (.w4 172760534903623366 120826872650339450 218328902030004066 68330148952214502)))) (.seq (.seq (.seq (.w4 83670908659501418 5145390261800506 129267402471964846 197810562359165534) (.w4 109286759369343614 14435464654037766 182467783895748406 186271638726317054)) (.seq (.w4 130680429615584406 61433393412769126 137717149416363222 174727191797505150) (.w4 37899310212517274 38079302629526990 252694162565300814 5140674279180506))) (.seq (.seq (.w4 133067963123309226 2472464612530590 180083484158394762 186130987086451718) (.w4 99010423062336674 224689850507661034 136452556314183658 256639012816229394)) (.seq (.w4 186271806353511418 48628790149058414 188240129607010002 303748963964227050) (.seq (.w4 34410472899416938 122517251629711754 231198989554590139 84374256906602837) (.w4 88737883534460822 180360586905587134 17108874619360326 2468508954985070)))))) (.seq (.seq (.seq (.seq (.w4 184442102964620890 138557532779777526 80294836745209298 247770437817538802) (.w4 137717359862943526 188105203214261374 130676237683594414 188240129501496678)) (.seq (.w4 74665474725187050 14435150001967974 188099817227226934 174729579799712998) (.w4 61433393328624814 216554655616643 23293078677955374 122517612328723110))) (.seq (.seq (.w4 79526983336006 47922147968751618 262159196907046782 5140807607455569) (.w4 226807007437592962 84375248969471418 94085096236189594 95500421127670394)) (.seq (.w4 132934557256977634 179796082008728366 172619861837681662 186269903508280110) (.seq (.w4 99014494735635606 180640790449688190 61433393522347650 271239239655296410) (.w4 132930769085727382 210334790045867798 84375721399487826 94085096236189594))))) (.seq (.seq (.seq (.w4 208646245004544634 179796361279245538 122517496442852198 33708382075847066) (.w4 122517255707369910 109431675874214551 84378096498970054 69741964655265686)) (.seq (.w4 67484336607267478 174731095961442090 125332362106704682 99012626424206510) (.w4 180640790449688190 61433393522347650 208681425007611290 67487836936799861))) (.seq (.seq (.w4 138278368440290342 84378543279901002 95356187535935382 208647056668298946) (.w4 180360586751445658 124624521433257110 138416803830237950 48491896732980238)) (.seq (.w4 67489279006050002 250728055428681178 78745496155392606 81137487957264282) (.seq (.w4 174731156091376646 130537042075127274 309800723279713294 642417644868550) (.w4 33856228662646786 1034252388222 0 0))))))))
def a23 : List (Nat × Nat) := [(235,21270183473946681792496878513085882379),(2084,272378848091868260815486459915),(731,90060267866540839750228319775782813786),(730,89395653868648381813776416245642641498),(628,128155029128639057036075048),(2158,8638058311996828540763222380978554721642872994171974557204491),(1642,1025091429740518966496494592142),(928,918823940691451915),(2251,13293882456394379887299199710405967883),(1862,14251034910291571553592637072198797402398852743174),(165,174245343119973362043904061342026779705355),(678,56523296142444542157791243),(541,190833934391221592424714013321938963953308720313909252),(240,7834595437060596945076107149854732512740077434118675783270404)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 184301013234418625 119841404118733946 124066867034655118 2891550414540518) (.w4 203756910097927874 199920469211023709 104641653529060482 216252249936170834)) (.seq (.w4 184301013241631742 33851585876399274 95500030269132374 172618367066378078) (.w4 174731250457710038 59043364410432638 48344905651126834 84374676571784914))) (.seq (.seq (.w4 93944397440550806 124764807970754242 33606588103332862 199920469211023709) (.w4 328873830082618498 35961054758898813 210758484145543330 104641653645577922)) (.seq (.w4 33566494478896978 129127678634429666 125754213785602166 99012626296542358) (.w4 180640790449688190 61433393522347650 58162093950313238 58480637648897558)))) (.seq (.seq (.seq (.w4 295909904378700798 138278639024016858 214275675965297710 78745496151202818) (.w4 129136302995605402 76213118791254434 124626067537077014 174731156091376646)) (.seq (.w4 125752770685506346 180919516775388310 180640790449688190 61433393522347650) (.w4 58194953636711167 137993822495512506 263400119109260354 102108159569364886))) (.seq (.seq (.w4 181765732604646622 69456426640942078 132927088458010198 186269890676462582) (.w4 48348998927717526 61433397699875862 136305243452018074 138276641906690814)) (.seq (.w4 174729579838508850 22170171373100158 251325721718494450 128001181624632401) (.seq (.w4 229756984260893670 35264058976962818 226801621558039598 107596981988037854) (.w4 119703661332727910 68893627017399534 84937159492831138 109425972107872618)))))) (.seq (.seq (.seq (.seq (.w4 179797709896488498 182612455439143934 138420841095172966 136871427261007742) (.w4 69600200821247778 188659039273388431 187959010970895338 75649030753559706)) (.seq (.w4 67491457709052918 291082619985134486 65801296884112658 17945921748539942) (.w4 62035315932730434 334325689785978597 75648489571292730 186129153186272254))) (.seq (.seq (.w4 48488288884035198 211744150462966 99012982763887890 48345386808579086) (.w4 174733423826765522 75646827460462695 289708122112593410 298157765997692642)) (.seq (.w4 261842103582004634 305895845155770194 138276641776017378 125332357800858470) (.seq (.w4 185849533640150518 48628785854088542 136870229061994194 32338425995009150) (.w4 129127072945215489 1592633168171878 211224345903210 197815320963514370))))) (.seq (.seq (.seq (.w4 134196951116743158 57634413341247662 68330144457099494 84656187132810494) (.w4 96904179764496734 174731083024107450 123219409995895594 107317847583033602)) (.seq (.w4 101971137338968263 3911029599439078 209912062068857133 135748357776804082) (.w4 78609564626262502 70583756686559126 297734251880319758 286191334169715106))) (.seq (.seq (.w4 69458007129784986 123218147203680454 179797589817631222 184301013234422630) (.w4 186269903508280442 48348998927717526 48488288884035198 32302275213985490)) (.seq (.w4 130680270655915914 69033951186492542 135045228734122426 14285450040253422) (.seq (.w4 58196736048824326 132927534872855194 84374346987804506 99573926941099926) (.w4 48349007516995050 99012982778957662 123219882333769114 180640549961795510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107320166801016166 40182357953318530 22594403511763554 298154171009499779) (.w4 72835591141261710 67911286318501606 172760534896283474 48349007516996726)) (.seq (.w4 136870229061994194 32303241622920318 113367154359833555 99573926970988682) (.w4 79413282922106306 138100828529035234 269588901802220658 32158943677456790))) (.seq (.seq (.w4 20901477702467983 131664041570409118 67769316386742026 118996580925243790) (.w4 129136487492159458 207527638033957986 112667353892850570 76634008488318818)) (.seq (.w4 68330140162131878 84374703475853678 17663630801704498 109144076270639330) (.w4 32304701841018218 180360586905457658 125752770676593726 130539700716508334)))) (.seq (.seq (.seq (.w4 61433393412244838 256638986963848994 210438716353745934 201891292231175502) (.w4 124064114052894438 277608907282783166 194295990653354130 31738238512211010)) (.seq (.w4 289708139106861818 262131077794697050 298433919249354434 174731095961308758) (.w4 125332357800989482 185849533640152238 61433393412244830 316026470428249890))) (.seq (.seq (.w4 130680270655914902 226804863089613950 68611623759973722 39162842251463066) (.w4 305615598492255006 14990610662362966 52003715293192866 774071497851434)) (.seq (.w4 6263000767987718 32018309034606758 131663977173820070 85783285247969714) (.seq (.w4 179797641192081814 125332005620880390 186130987142811126 14428614192862370) (.w4 99575949897179926 134196560298970750 256638798061309790 84339979717248354)))))) (.seq (.seq (.seq (.seq (.w4 87335233139969358 138276641767624386 180077711704656654 125332362106704902) (.w4 48488289011438766 32308897940047570 256638798061309746 127023117789791122)) (.seq (.w4 55241562320604450 210335515784055146 67487682391771842 51726462542351910) (.w4 53552317544857774 20900167708508178 110268361165706742 186271398210113034))) (.seq (.seq (.w4 48348998927717526 14428614192858834 180640743189848854 99044989069102722) (.w4 85079009408781225 96904179661215634 126172801259343706 58198681616457770)) (.seq (.w4 23997543756005378 99013034336658498 32308897940046738 256638652026916658) (.seq (.w4 185427325414085418 180638441102316714 101826777974541954 210338655384439714) (.w4 180641898605905854 208896037095804350 311946208455360822 256636611962937626))))) (.seq (.seq (.seq (.w4 309978335018587254 5701957982161722 248335513713445218 245942856215240746) (.w4 180079107715040690 186271333778396166 48348998927717526 48628785900490210)) (.seq (.w4 95212851513458758 138419011440282666 130680270585660770 129127068859302806) (.w4 125330575318390618 137994093084611734 316033862096458766 119985630423455579))) (.seq (.seq (.w4 94085109120830302 136307798873541242 223670595755643894 187961837249694070) (.w4 102108709354937238 179794591736204090 120966871392523326 58337301953415667)) (.seq (.w4 293789577808773142 242708951136704302 323768982279883562 125050779754236078) (.seq (.w4 323805051321780918 186273549865394333 48348998927717526 181206196233798302) (.w4 78218615175193586 0 0 0))))))))
def a24 : List (Nat × Nat) := [(240,14251046081081113057276926319906332918140515885067),(1860,10506605125123874969671636607270916),(440,188583677696863127508859030105441790357310316185346059),(27,1332085749330332732227912458382),(160,326692342184218148244036590080869066465291),(504,6066366239819758652433302222365140350649114654),(613,71617330913831779678967132642608537734),(229,864780745163005963),(364,14251068365494918113189798124023345034647820140548),(1494,626470201810886912263552884747),(824,5172640908858113637607726979285050),(636,3334901133690615110396463376688222475546467690526350114864),(2300,25513206752025109558257742779078002179525059459664040379531292),(1742,2676277278467528204442094818376621459389906955),(555,941271192620151529976962853247056547915346665844965297067985123881756046771060763)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113789860738177849 68471045163518930 96478028711135730 237073018819513942) (.w4 179942523407240898 125754218078606182 116041750801880238 32300737610320618)) (.seq (.w4 180638441102446430 210375192708714114 253685733109205181 226904736157602830) (.w4 110834433775048814 67628577666205930 270996074960592838 100563637760367346))) (.seq (.seq (.w4 106049015445133182 110973594838698806 134199910348688458 186130987141107194) (.w4 120968082573300758 78745002105178166 321661299999442842 182326135642465250)) (.seq (.w4 69457788226704374 107315279266908430 116043327204298326 32300737610320618) (.w4 186269890551811934 180644398339655378 87893551952268930 286191746430962115)))) (.seq (.seq (.seq (.w4 242710068812652314 211601882700907534 100982384254061766 119700899664431006) (.w4 77901586406903098 68471045163519138 321665393204594922 96478823202097274)) (.seq (.w4 179801248972343222 125895015705809982 186269903563330346 125050779757515926) (.w4 98308676929392466 134195684125511518 130535006340450754 180640391029654886))) (.seq (.seq (.w4 101375993448435330 96337398712043426 210341992618597546 32302253780176238) (.w4 180640549931388766 256636684814454402 101123491087027567 180360586953034070)) (.seq (.w4 220046697874688470 101967688416696622 126178625189775254 62003704810773218) (.seq (.w4 96198233086952786 179799187383978634 172619861837681662 48348998927715830) (.w4 67344367923170026 87894772805996378 61433397699871638 256638866677370346)))))) (.seq (.seq (.seq (.seq (.w4 225922490067653646 110693687672379502 244674698402270034 235531576372170242) (.w4 47923006987894786 94930371632762454 180360586905456090 125752770674627430)) (.seq (.w4 138416795291817130 67343873930233186 180640777632157530 135009826508836482) (.w4 334081134332159254 174867920849412265 64536855047110670 34277414800267814))) (.seq (.seq (.w4 233422781715916054 232431838439214550 226805177874453550 74101047241675998) (.w4 110693588788385618 68330140162001746 84093224203913574 119137984135764706)) (.seq (.w4 182470210314111446 182330920332628982 184301008941421638 98306611054580858) (.w4 138276637496119134 134195684208872814 48628785839016386 130680270645167826)))) (.seq (.seq (.seq (.w4 213711032552365182 58336163517236282 235955133220323910 69596360897397362) (.w4 184442046996614886 186130987142811114 98308951739667618 130535500194710422)) (.seq (.w4 138276637508175206 130680270656965998 15552648948063358 178103835095007814) (.w4 184437112032796714 13869765926487099 223570599431179702 38069492795246202))) (.seq (.seq (.w4 184301008941420322 186131012856253930 32302253728662878 48628785854091102) (.w4 120968091109492434 180640777644475014 69604332579786370 71149657282484435)) (.seq (.w4 58310025587397626 126172934478563150 311946728224786762 129129125999216574) (.seq (.w4 22735926955803126 180360586907946726 186130987086058342 137995162519278754) (.w4 69601081165816598 32300737610320618 138419011450639534 48491896732980238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 17952169823274706 52152080895123886 23862376641921026 138139645415329438) (.w4 108867407480819062 116463924548143410 68330140267386106 136306832383744058)) (.seq (.w4 96196201664550330 180219922378852614 182612395309339638 98308960456348790) (.w4 138278793646116702 87049914265834510 93945930720381615 123077830751491514))) (.seq (.seq (.w4 2463917558796066 87049072278176138 316032423275987590 120968091109492666) (.w4 180501332984008530 186269903552320358 48348998927717526 48488288868829930)) (.seq (.w4 48628790272134782 303750377080030930 138278638921646702 180077776134544282) (.w4 186271694564561766 130537020529251478 121393653711308134 120964857053516806)))) (.seq (.seq (.seq (.w4 125328608178802526 130680270695896066 2013097344834686 245938810567329478) (.w4 174731082925277446 294465516712301686 222857875253559306 222898329552224302)) (.seq (.w4 131661541792485117 289708121932240922 88744459165958650 123077774911278786) (.w4 226804795487885698 101967963277302002 68330140164360422 248616993063635298))) (.seq (.seq (.w4 2470411628514530 182330907574337930 185427325469135990 98308951739667618) (.w4 134197054220209790 125754449959132042 48488288951403414 179797641196275410)) (.seq (.w4 130680270767459926 132930099169231243 125049100267880950 134194679179578090) (.seq (.w4 125754449959132042 48488288951403414 179797641196275410 17705571155252238) (.w4 213291784711903221 233135706089268206 125893843117739866 134196195297924270)))))) (.seq (.seq (.seq (.seq (.w4 125754449959132042 125328213125565806 81561315301856258 130680270650016662) (.w4 17670386718672230 233097005193563546 17671662390549406 13866381455329550)) (.seq (.w4 172618371478785622 125046742436484270 125754449959132042 180640790517056406) (.w4 61433393522347650 13903313963650538 96478823377476701 69457143974267934))) (.seq (.seq (.w4 79192965024671 215826790375163542 104642542596195242 186271694564559342) (.w4 132927079707903326 248053918594046562 180218045531360634 81283022855410678)) (.seq (.w4 138416305584016886 48625225402615138 180644398293649106 289152068735045250) (.seq (.w4 21013895392859254 15982692166467594 246783617663829514 19351561420079630) (.w4 289145171974750370 184442102988342186 14151446039462510 323774144776048182))))) (.seq (.seq (.seq (.w4 107315403820833286 184440698396674742 73819211487448342 311951877875632950) (.w4 17103764628775702 237637729555388906 248053918490496430 125048258551025018)) (.seq (.w4 180922024991851414 48344806987994126 185427321047684258 125328608250762414) (.w4 182190182844011522 182225135359431750 21182257121662093 276625011880009359))) (.seq (.seq (.w4 351901751640662 294353713211572230 45678031770293390 172619801796476942) (.w4 261947941219795214 197391819988993202 36943880769574086 9540237071160314)) (.seq (.w4 42291673476825133 197384892206744394 178249739471750698 174870106867962874) (.seq (.w4 275212173553770422 19355289607541550 37090600981431854 21046041214550510) (.w4 294353717520957450 109152102418715790 310748286 0))))))))
def a25 : List (Nat × Nat) := [(167,2821357364281946657814176171598059252506304542),(570,407092423546225834611211909734351649079011569550106654),(624,62267059277073832607998097),(1640,42539210840644853530587663445020213292),(2373,8844130916495909900432071239204916),(270,384637820165378716513783919633653369108154937153536011),(2216,10912446458514085791952304094830736),(1747,14890787510948838586877893779652867126622131683339),(743,5172640919436399026676469354176657),(2054,155351579911865677470097453),(1310,71588086418271332598918822995696276008453031334784935663344123910),(1294,89616707870731),(1955,87398485203224541657286159205755043844),(67,14890051580912603011482725598181043397725282992139),(403,1416236170267957745327237861862141981672718342),(2370,6985258218646135529645426261285593293996766511483285655132601105464262667)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 187116196824556809 205547103944771150 9501268704691566 21893078248260986) (.seq (.w4 172622361344809554 17384960484512558 136833804508271802 191199619655730254) (.w4 18510830217140098 37085820743648074 208785552295923234 123782501679038734))) (.seq (.w4 187114697786199542 49329703171200194 186696677112350554 19492200280036142) (.seq (.w4 21462490651625010 20899523502611734 69457225585595338 20758781866741334) (.w4 58345333288540314 55842930945888074 121706623671540577 250868784255279481)))) (.seq (.seq (.w4 201047215242284286 129128765232319366 250905089806372682 126174489249255249) (.seq (.w4 207802777893280730 127298189986826050 187115823209320266 90675833985111234) (.w4 73678491319601062 253964704244238914 32442493010124758 252132136070614490))) (.seq (.seq (.w4 291397341188792886 55807694969308522 200625230382958518 774058382132882) (.w4 61152369339858950 25263343416968570 20900172022612330 180082015365562382)) (.seq (.w4 124626926602490890 316029219232219630 137717192319239802 186693709567169482) (.w4 298192821392972926 213146932672927209 81982531191773062 129134258495489974))))) (.seq (.seq (.seq (.w4 109146129237347870 125189713348988746 1767213888867719 9224427963221166) (.seq (.w4 22026080806178182 178249739438722502 17386639807943674 137713412913960122) (.w4 328666319806471294 124060768167861170 125188725576076743 239043755740797875))) (.seq (.w4 125754643171841910 249463333579556411 124061807835810846 200625230382958518) (.seq (.w4 26529658689488246 41024984298356738 185149148893873302 186692158967193882) (.w4 137854150402313114 174733423794263098 39338136179220763 109148057689326570)))) (.seq (.seq (.w4 69458157521144810 174733423794261590 218357664257707039 125188940175448354) (.seq (.w4 104503106459208734 137713752021995342 256638750724002662 37085815397393174) (.w4 125754643165288146 36527938917144867 214980654990331358 41453106810492895))) (.seq (.seq (.w4 21219958249161306 251572381486486977 194998595660617602 494086640700962) (.w4 200484570209387098 73257043215718574 182469098056124322 180923773084439542)) (.seq (.w4 125754643235016126 69457225544305562 129129121777389386 70959596512378) (.w4 17385291047835938 49898455723971647 35264471268919178 192464079583511438)))))) (.seq (.seq (.seq (.seq (.w4 226376252185052254 172757996536398450 58341386213592510 172899739081314122) (.seq (.w4 172623628576957562 203406132725617722 52006408261665158 492605070050562) (.w4 125186337352648974 206815231945412254 48766211897623146 45248599513178038))) (.seq (.w4 172899764875231234 298156103775757434 125750726403754906 137857637738681530) (.seq (.w4 174733423794263098 44975073410253294 177970965982150662 309418912531289034) (.w4 128000747819435270 9219308548980818 81560104192118190 316029850572490714)))) (.seq (.seq (.w4 21885343317823134 172618371336569446 137717192319243054 186688808894536830) (.seq (.w4 128001525203370611 195983513292177946 81557419617353978 316026045134479318) (.w4 11188963284812642 125194261670599262 176702228390420570 36526818010665898))) (.seq (.seq (.w4 285630544435151850 45249020400571534 20759546213106830 200621377697415374) (.w4 174729352045593510 124627253020005162 123260882044521918 37087779288458357)) (.seq (.w4 285592681348665166 51159470747624030 70383790392570 122935327993692762) (.w4 96482211973372078 187818020225879522 70723777011717142 174729794483326798))))) (.seq (.seq (.seq (.w4 182194705571449090 79695879006522966 76358387660950290 106759171096120310) (.seq (.w4 68752722023353274 107316512010732522 70722707540478446 187819751224576922) (.w4 174729794587135822 123919889040608726 22029177291740346 256640369969538170))) (.seq (.seq (.w4 202451746985512407 19351574317695434 70409551675822 35255181353878618) (.w4 17384857363088270 493794758299034 172760826795466382 21006284778050346)) (.seq (.w4 185145953438336710 274651182228902878 50876771733143578 4436969767502226) (.w4 5705204936153682 182190951475775022 15983206482943102 21049654064255966)))) (.seq (.seq (.w4 41306459275068878 172760917259781266 70959306313154 123082665697056466) (.seq (.w4 261985817497507630 42291673301454610 16114448984907074 187400167168999850) (.w4 123924798247212234 50876771733149306 174729794547028986 122515743977442750))) (.seq (.seq (.w4 174867542635649618 55662267207843878 237357680575447042 51581683465126290) (.w4 7533336146154682 124623181486424078 172620089608962674 78853451158068350)) (.seq (.w4 264664790478425298 180536521651062830 180499949867046337 1907951368867242) (.w4 187116514460239026 202461195773481930 5755 0)))))))
def a26 : List (Nat × Nat) := [(864,1257823553696530547511939047581),(881,419261110052882615369893575330685616758812),(1772,6247578905475955316257863345111068),(775,23112682152344304832538788794884862192261024555036),(1608,85404825780945975524207698746257260574),(803,20280565555211204581348139843813122369344252534814),(1527,2475654975001915379233840385707107885626343454),(150,1302338916111358132481077665803),(1326,42040892252216467578114042516249878539),(156,2821316520593906135607252212599262095350276107),(875,149672658093383485649309860449571574151098236183748619),(263,2230337244926591257154182496083726654345961502),(885,2821316520592648608879455337039813511999520779),(282,2230335883795906490157899479838294505995509771),(100,17677544605263994106539520722219917081689101001675241053888523),(1227,23112224936694977403940499028167247874487650336779),(1282,299480554329372781074082210817193628868636),(1438,6198065511434989268008609624785397982694010451379730059138188016998271698540897924996194679044562818888501526179134637678598)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 45 then (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec0e901d1c39586f98d27197c2a3c5468a8014f229d05398a7014d42970517896d12b4236c41288220fb01e243bf07280cb20fe41f7838906dc0b4816701c60328050c06880c801620240044805b005600a800c8014 else 0x285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb) else (if page < 3 then 0x28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b else (if page < 4 then 0x295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b else 0x29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac))) else (if page < 8 then (if page < 6 then 0x2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec else (if page < 7 then 0x2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c else 0x2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c)) else (if page < 9 then 0x2bd857acaf515e92bd0579caf295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac else (if page < 10 then 0x2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed else 0x2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d else 0x2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad) else (if page < 14 then 0x2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed else (if page < 15 then 0x2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d else 0x2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d))) else (if page < 19 then (if page < 17 then 0x2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad else (if page < 18 then 0x305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed else 0x30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d)) else (if page < 20 then 0x315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c187730ec61d4c3a187330e261c0c37986e else (if page < 21 then 0x31e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0 else 0x326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f1))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x32e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca599493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931 else 0x336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb99972) else (if page < 25 then 0x33e867cccf919f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde19bb337466e4cdc19b6336a66d0cd999b2 else (if page < 26 then 0x346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f5 else 0x34e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35))) else (if page < 30 then (if page < 28 then 0x35686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a75 else (if page < 29 then 0x35e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab5 else 0x36686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af5)) else (if page < 31 then 0x36e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b35 else (if page < 32 then 0x37686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b75 else 0x37e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb5)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e121c2338447084e101c1e3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf5 else (if page < 35 then 0x38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b else 0x397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b)) else (if page < 37 then 0x39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb else (if page < 38 then 0x3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb else 0x3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b))) else (if page < 42 then (if page < 40 then 0x3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c else (if page < 41 then 0x3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc else 0x3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc)) else (if page < 43 then 0x3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d else (if page < 44 then 0x3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d else 0x3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd)))))) else (if page < 68 then (if page < 56 then (if page < 50 then (if page < 47 then (if page < 46 then 0x3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd else 0x3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d) else (if page < 48 then 0x3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d else (if page < 49 then 0x3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd else 0x407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd))) else (if page < 53 then (if page < 51 then 0x40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d else (if page < 52 then 0x417a82f105da0ba417282e105ba0b6416a82cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d else 0x41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be)) else (if page < 54 then 0x427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe else (if page < 55 then 0x42fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c50b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e else 0x438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cea19c433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a180)))) else (if page < 62 then (if page < 59 then (if page < 57 then 0x440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1 else (if page < 58 then 0x448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201 else 0x450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241)) else (if page < 60 then 0x45828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a29245228a3d147228d45188a2d145228945108a1d143228545088a0d1412281 else (if page < 61 then 0x46028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c6458a8b11161a2c2 else 0x46848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f461a8c31185a30a46128c21183a306460a8c11181a302))) else (if page < 65 then (if page < 63 then 0x47048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a22343 else (if page < 64 then 0x47848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c22383 else 0x4808900d201240148008ffd1ff23fd47f88fed1fd23f947ee8fd91fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c3)) else (if page < 66 then 0x4888910d2212441488090fd21f243d487890ed21d2439487090dd21b2435486890cd2192431486090bd217242d485890ad21524294850909d21324254848908d21124214840907d20f241d4838906d20d24194830905d20b24154828904d20924114820903d207240d4818902d20524094810901d2032405 else (if page < 67 then 0x490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e4898912d22524494890911d2232445 else 0x498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486))))) else (if page < 79 then (if page < 73 then (if page < 70 then (if page < 69 then 0x4a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6 else 0x4a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a506) else (if page < 71 then 0x4b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a546 else (if page < 72 then 0x4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25924b2296412c7a58e4b1696292c4a587 else 0x4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb))) else (if page < 76 then (if page < 74 then 0x4c98992d32526484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318262f4c5c98b5316262b4c5498a531426274c4c989531226234c449885310261f4c3c987530e261b4c34986530c26174c2c985530a26134c249845308260f4c1c9835306260b else (if page < 75 then 0x4d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6934d249a45348268f4d1c9a35346268b4d149a2534426874d089a0d340a6804cfe99f933ea67c4cf699e133ba6764cea99d1339a6724cda99ad33526674ccc999133126614cc0997d32f265d4cb8996d32d26594cb0995d32a26524ca29941327264d else 0x4dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a0)) else (if page < 77 then 0x4e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec4dd69ba9374a6e84dce9b99372a6e44dc69b89370a6e0 else (if page < 78 then 0x4ebe9d793aea75c4eb69d693aca7584eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a720 else 0x4f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c2a7844f069e093c0a7804efe9df93bea77c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a7704ede9db93b6a76c4ed69da93b4a7684ece9d993b2a7644ec69d893b0a760)))) else (if page < 85 then (if page < 82 then (if page < 80 then 0x4fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c04f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b04f5e9eb93d6a7ac4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a0 else (if page < 81 then 0x503ea07940ea81c5036a06940ca818502ea05940aa8145026a049408a810501ea039406a80c5016a029404a808500ea019402a8045006a009400a8004ffe9ff93fea7fc4ff69fe93fca7f84fee9fd93faa7f44fe69fc93f8a7f04fde9fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e0 else 0x50c2a18142fa85e50baa16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d42528495090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41d28395070a0dd41b28345066a0c9418a830505ea0b9416a82c5056a0a9414a828504ea099412a8245046a089410a820)) else (if page < 83 then 0x5142a28144fa89e513aa27144da89a5132a26144ba896512aa251449a8925122a241447a88e511aa231445a88a5112a221443a886510aa211441a8825102a20143fa87e50faa1f143da87a50f2a1e143ba87650eaa1d1439a87250e2a1c1437a86e50daa1b1435a86a50d2a1a1433a86650caa191431a862 else (if page < 84 then 0x51c6a389470a8e051bea37946ea8dc51b6a36946ca8d851aea35946aa8d451a6a349468a8d0519ea339466a8cc5196a32946428c7518ca31546228c35182a30145fa8be517aa2f145da8ba5172a2e145ba8b6516aa2d1459a8b25162a2c1457a8ae515aa2b1455a8aa5152a2a1453a8a6514aa291451a8a2 else 0x525ca4b5495a92a5252a49d492a9245246a489490a920523ea47948ea91c5236a46948ca918522ea45948aa9145226a441487a90d5218a42d4852909520ea419482a9045206a40547fa8fe51faa3f147da8fa51f2a3e147ba8f651e6a3c9478a8f051dea3b9476a8ec51d6a3a9474a8e851cea399472a8e4))) else (if page < 88 then (if page < 86 then 0x52e8a5cd4b9297152e0a5bd4b7296d52d6a5a94b4296752cca5954b2296352c4a5854b0295f52bca5754ae295b52b4a5654ac295752aca5514a9a95252a2a5414a7a94e529aa5314a5a9495290a5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949aa9345264a4c5498292f else (if page < 87 then 0x5374a6e54dba9b6536aa6d14d9a9b15360a6bd4d729ad5358a6ad4d529a95350a69d4d329a55348a6894d0a9a0533ea6794cea99c5334a6654cba9965328a64d4c929915320a63d4c7298d5318a62d4c529895310a61d4c329855308a60d4c129815300a5fd4bf297d52f8a5ed4bd297952f0a5dd4bb2975 else 0x6196aef991b2fc463a0af89879add25e64cb255d63313651acc515393387676cb21998733b4613acf699d4b3b367b8a80d4f9a9f253e0a7b14f4a9e753cca7954ee29db53b2a75d4eb29d553a8a74d4e929d153a0a73d4e729cd5398a72d4e529c95390a71d4e329c55388a70d4e0a9bf537ca6f54de29bb)) else (if page < 89 then 0x5a62adc589e2fed5b30c8b9593abf26090c9458be2ff257d4c34d97532b56694b0d1897b0d161e2c44166531665824c27d5e931346280b3f55c1ad7762c0cbdd84db0515940b4e97f52c336150c215692ac815ab2ac359a82f6655b6c325938338f6144c6ed62d2c4b62a0c2fd839b2f4609ec6615b2b272 else (if page < 90 then 0x6182b325649ab005b22af1565f2c5155f2a9d1608b19d5692cc91861b2c7599ab4cd69a327d612ece51801ad90608ec65d7eb2be85790aff17beacc058f0c83d656afd16696c8218552bf16528af096e3afc8568cb0918abaca2615ca9dd96eb00a56b0c16589ab22d674ec1496182c2d5972c8fd60aad37 else 0x2ff75eb6bc9155eab735b9cad816e22af55f0eabbd8282d7c6142b5818a2adca5b72afb154e31fc5ecebddd92fad406258cc055b3b39e)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10841 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10841)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 29, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5789) : wantedMask i=outRhs i := by
  by_cases he0_45 : i<2880
  · by_cases he0_22 : i<1408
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
      · by_cases he11_16 : i<1024
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
        · by_cases he16_19 : i<1216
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
          · by_cases he19_20 : i<1280
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · by_cases he20_21 : i<1344
              · have h := outPg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := outPg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
    · by_cases he22_33 : i<2112
      · by_cases he22_27 : i<1728
        · by_cases he22_24 : i<1536
          · by_cases he22_23 : i<1472
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases he24_25 : i<1600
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
      · by_cases he33_39 : i<2496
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
          · by_cases he36_37 : i<2368
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
        · by_cases he39_42 : i<2688
          · by_cases he39_40 : i<2560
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
  · by_cases he45_68 : i<4352
    · by_cases he45_56 : i<3584
      · by_cases he45_50 : i<3200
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
        · by_cases he50_53 : i<3392
          · by_cases he50_51 : i<3264
            · have h := outPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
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
      · by_cases he56_62 : i<3968
        · by_cases he56_59 : i<3776
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · by_cases he66_67 : i<4288
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
    · by_cases he68_79 : i<5056
      · by_cases he68_73 : i<4672
        · by_cases he68_70 : i<4480
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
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
        · by_cases he73_76 : i<4864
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
      · by_cases he79_85 : i<5440
        · by_cases he79_82 : i<5248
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
        · by_cases he85_88 : i<5632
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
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
