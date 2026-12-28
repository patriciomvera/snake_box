import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3d40e8036c0da03600d703580d503500d103400cf03380c803140c402cc0b202c40b002bc0ae029c0a402880a10268095024c0920244090023c08b0228089021807b01bc06c018c061018005e01680570150046011404200fc03e00f403c00ec02e00b002b006c01a00640180058014 else 0x6501920644190063c18e063418c062c183060818105d416f05b816c05901620584157054014f053414a0524147050813f04f413c04e413704d813404cc13204c413004bc12e04b412c04a412704981250490123047c11a0464118043410b04281090420104040c102040410003f80fc) else (if page < 3 then 0x86c219085c216084420f083820d083020b0828207080c202080420007fc1fe07f41fc07e81f907e01f707d81f407cc1f107bc1ee07b41ec07ac1ea07a01e507881d2073c1ce072c1ca07241c8071c1c607101c207041bf06f81ba06bc1ac06ac1a606941a4068c19a06641970658195 else (if page < 4 then 0xad82b30ac82b10ac02af0ab82ad0aa82a80a9c2a60a942a40a842a00a7c29e0a742980a582950a5029309c427009bc26e09b026b09a4268099826509902630988260097825c096c25a0964258094824e0934247090c241090023f08f823c08e823908e023408cc23208bc22e08a421c else 0xeb03ab0ea839e0e683990e5438b0e283890e203870e183780dd83750dcc3720dc436e0da03620d7833d0cdc3360c9c3240c583140c4c3050c103030c083010c002fe0bf42fc0bec2fa0bd82f30bc42ef0ba42e10b642d70b582d50b502d30b482d10b3c2cd0b282c90b1c2c60b002b7))) else (if page < 8 then (if page < 6 then 0x116c459115c4541148451114044e113444c112c44a112444811184451110443110444010f043910d843410c843010bc42e10b442c10ac41e107041b1068418105840c102c40a10244080ff03fb0fd83f40fc43e90f8c3d80f5c3d30f3c3ce0f343cc0f283c80f083c10f003bd0ed43b2 else (if page < 7 then 0x13b84ed13b04eb13a84e913a04e613904e313884db13684d113404cd132c4ca13244c213044c012fc4be12f44bc12ec4b812dc4b612d44b412cc4b212c04af12b44ac128c4a012604961250493123848d123048b122048311f847c11ec47a11e447811d447411c846e11b446b119c465 else 0x160458015fc57d15e457615b056b15a45661594562158055e1574551154054e1534546150053f14f853d14f053b14e853914e053714bc52c14a8529149c5231488521147c51e147051a14645181458514144c511143c50e143450c142c50a14245071418505141050314004f313c44f0)) else (if page < 9 then 0x19c066a19a46681998665198c660197c65d1968655194c651193064a192462f18b86291894616184060e183460b18045fa17e45f617d45f217c05eb17a85e817905e3177c5de17545d317405c8170c5c216ec5b616d45b416cc5b216c45ac16a85a916a05a11660596164058f1638585 else (if page < 10 then 0x1d087321cbc72d1ca47271c987241c8c7221c8071e1c7071a1c647181c5c7141c4c7121c447101c3070b1c287071c106fb1bc86f11bc06ef1bb86ed1bb06e91ba06e71b986e51b906be1af46bc1aec6ba1ae46b81adc6b51ad06b31ac86b11ac06ac1aac6a81a9c6961a0c68019f0672 else 0x1fc87f11fc07ee1fb47ea1f687d91f607d71f587d51f4c7d11f407cf1f347cc1f287c91f1c7c61f147c41f0c7c21efc7be1ef47bb1ee87b91e5c7961e547931e487911e3c78e1e3078b1e1c7851e087801dfc77e1de47781dd87741d907601d7c75e1d647571d5074f1d3074a1d18744)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x23848d923608d5234c8d223308bf22f08bb22e88b722d88ad22b08ab22a88a922a0890223c88e2234889221c883220487421cc87121c086f218485f2150853213c84a211c846211483520d082b20a48252088820207c819204c811201c805200c8011ffc7fb1fe87f81fdc7f61fd07f3 else 0x267899d267099b2668995264c97c25ec97a25e097325c496e25b096a259c9662594964258c95d257095b256895925609572540941250093e24f493b24e092f24b892d24b092b24a891e247491c246c91a2464918245c91624509132448903240490023e88f723b08eb23a88e923a08e4) else (if page < 14 then 0x2910a422900a3f28f8a3c28e8a3928dca3628d4a3228c4a3028bca2e28b0a282850a122844a10283ca0e2834a0c282ca0a2824a08281ca0627fc9f927d49ed27ac9e327889e127809df27749dc276c9d9275c9d627549d427409c727109c327049bc26e49b626d49b026ac9aa269499f else (if page < 15 then 0x2c3cb0e2c10b032bf8afd2bdcaf62bc8af12af0abb2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a08a812a00a7f29f8a7d29f0a7b29e8a7929e0a7629d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca64298ca622984a60297ca5e2970a5b2968a59294ca4f2934a47 else 0x3670d983640d8e3630d8a3620d863610d8234dcd3534ccd2f34acd273494d233484d1f3474d1b3464d1233f8cfd33e4cf633d4cf333c4cf033b8ce53390cda3364cd53350ccf3338ccc3318cc232f8cbc32e8cb832d4cb332c4ca93284b2a2ca4b282c94b242c88b212c80b1d2c70b1a))) else (if page < 19 then (if page < 17 then 0x3a88e9c3a68e983a50e903a38e8c3a28e883a00e7a39e0e7239b8e6a39a0e663990e5e3968e563950e4e3920e443900e3e38f0e3938dce3538c4e2d38a4e273894e233884e1f3874e1b385ce133844e0f3834e0b3824e073814e033804dff37ecdf737ccdf137bcded37a8de83680d9e else (if page < 18 then 0x3e7cf9e3e74f9c3e44f903de0f773dccf703dbcf6e3db4f6b3da8f683d70f5b3d48f513cf4f3c3cecf383cdcf353cd0f333cc8f303cbcf2e3cb4f243c8cf1a3c64f153c50f013c00efc3be4ef83bdcef43bccef13b9cedf3b6ceda3b58ed53b50ed23b40ec83b18ec43ad8eb43ac8eae else 0x44a9128447511b444510e441910143dd0ee43a50e2433d0c643050ba42cd0ad42a50a642950a1428107341c906a41a50684195064418d0604161057415904f413904d413104a4125048411d045410d03f40f503c40ed03840dcffd3fe4ff83fd8ff53fd0ff13fc0fee3eacfa73e8cfa2)) else (if page < 20 then 0x4b652d64b2d2c64ae52b44acd2a74a912a34a652984a352894a1527949d126a499926349612534949246490d24248e92394891221486521148011f047891e147611d347451c747151ba46e51b746bd1a9469d19b466518d462d17f45f517045b916245811534545147451113844dd12d else (if page < 21 then 0x50994235089421508141f507941d507141b506940c502d40a50254065015404500d40150013fe4ff53fc4fed3fa4fe13f74fd93f54fd13f34fc93f14e3538a4dfd37d4dcd3714d993644d653574d393494d1d33f4ce53364cc132a4ca53224c7d31e4c593144c213064be92f84ba52e7 else 0x527549752594925221484520d482520547f51f947d51ed47951e147451ad46a51a546851914625185460517d45e517545c516d45a5165458515d4565149451514144f513944d513144b51294495121445511143f50f943d50f143b50e943950e143550cd43150c142f50b942d50b142b))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x53d54f453cd4f253c54f053bd4ee53b54ec53ad4ea53a54e8538d4e253854e0537d4de53714d953614d753594d453354cb53254c8531d4c653154c4530d4c152fd4be52f54bc52e94b952e14b752d94b552d14b352c94b152c14af52b94ad52b14ab52a94a952a14a752954a452854a0 else 0x57dd5f457c55f057b95ec57ad5ea57a55e8579d5db575d5d657555d357455d057355cc57255c456fd5bd56d15ad56b15ab569157955b956b55a9565557d55a555d5565551550553154a5525545551153d54f153b54e953354c553054bd52e54b552a54a5515542950954014ff53e14f7) else (if page < 25 then 0x5bad6e95b996e35b816df5b756da5b5d6d55b416ce5b356cc5b2d6c95b216c75b116c35b096c15af96bc5ad16b25ab56a75a996a55a8169b5a616975a556895a1d6865a1567759b966a5999663597964c5911642590564058f963758cd62d586161158396075815604580560057fd5fe else (if page < 26 then 0x5fd97f15fa57e85f997db5f697d55f3d7ce5f197bf5ed97b15ea97a65e5d7965e357885e0d77d5d8975d5d7175a5d597555d397495d1d7445cd972f5cb972b5c9d7255c897215c7d71e5c757145c497115c3d70d5c297075c117025bf96fd5bf16fa5be56f85bd96f55bc96ef5bb96ec else 0x6259895624d890623988d623188b621d87f61f987c61e987961dd87461c587061b186a61a18676199864618185f6175859615d856614d84d6131849611583e60f583c60e983660d183260c182c60ad829609d8256091821607981d607181a60658166055811603980d60218045fe97f8))) else (if page < 30 then (if page < 28 then 0x6665994663198565d996d65b196b65a5964658d962657d95e655d951653994764d993564cd932648991f6479919645990a6425907641990563ed8f963d18f363b58e963a18e663958e263598d363358cc63258c162fd8bd62f18ba62c18a9629d8a662958a4628d89e626d89a6265897 else (if page < 29 then 0x6b9dae46b71ada6b59ad26b41ac56aa9aa96a9daa66a95aa26a85aa06a79a976a51a936a41a886a05a7269b1a686999a4d6931a496905a3e68f5a2b6885a1f6871a186849a0f682da0568119fa67e59f367c99f167bd9e867799d7674d9d2673d9cc67159bf66f19bb66e59b866d999c else 0x7085c1c7061c17703dc0d7021c067011c036ff9bfd6fe1bf76fd5bf26fc1bee6fb1bea6fa5be56f8dbdf6f51bd06f3dbca6f21bc26ee5bb46eadba96e6db966e3db8a6e19b736d9db656d81b5f6d79b5d6d71b596d59b556d4db4e6cc9b196c5db166c51b126c11b036bf9af96bddaee)) else (if page < 31 then 0x7489d217471d187409d0073f1cf073a9ce77395ce07379cd87359ccf732dcc7730dcc27305cc072f1cba72e1cb672b5cac72adca8729dca17281c9c7269c897215c837201c7f71f1c7871d9c6f7189c537139c4d7131c45710dc427105c3f70f9c3d70f1c3870ddc3470c9c2e709dc22 else (if page < 32 then 0x783de0b7811df677b9de2777ddd8774ddd0773ddcd7705dbd76eddb076b1dab769dda6768dd94764dd8d7631d85760dd8075f5d7c75d1d7375c9d6e75b1d667591d637579d5c756dd567545d50753dd4d7531d4a7515d427505d3f74f1d3b74e1d3774d9d3374c1d2e74b5d2c749dd24 else 0x7b6ded97b59ed27b31ecb7b25ec87b11ebe7ae5eb37a95ea37a69e8b7a29e877a15e837a09e8179fde7d79f1e7b79e1e7779d5e7079bde6e79ade6a79a5e67798de5f7971e567955e54794de527945e4a7925e487919e447905e3d78e9e3978e1e3178a9e257865e187851e137845e10)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x803e00e802e009801e0038009ff57fd1fed7fa5fe67f65fd57f41fca7f21fbe7ed9fb57ebdfab7ea9fa97e9dfa47e81f9b7e65f977e51f8c7e21f877e19f837e09f817da5f667d95f647d81f5a7d35f3c7ce5f357ccdf2b7ca9f287c99f207c59f0a7c25f067c11efc7bc1ee87b95ee4 else 0x854214a8516144850213884de13684d213184be11a845e116844a110843e10e843210b8422107841610483da0f583d20f183b60ea833a0cd83260c7831a0c483060b6828a0a1828209f8262089821e08481ea07581c606b81a604d812603f80ee03a80e603880de028809a01c804e010) else (if page < 36 then 0x89962638956248891e245891224188fa23988e2232889a221888221d885e20e88361f687d61e587621d187161c186fa1bd86f21b986de1b686d21b286be1aa86921a1868219c866e1988656191864218f861a185860618085fe17e85f617c85ee17485ca17185b2167858215f856e15a else (if page < 37 then 0x8d6a3568d3234a8d0633d8cc23208c7231b8c6a3198c5a3148c3630b8c0e3028c062ff8bde2f68bce2eb8b9a2e58b7a2dd8b722da8b662d88b5e2d48b422c38aca2af8aaa2a88a8e2a28a8229e8a7629b8a562948a4e2918a3a28c8a0e2818a0227f89f627c89ee27789da27189a2267 else 0x93624d193324cb92ee4b1928a499925a492924648e923648a9222483920247a91e64789136427907641b906a419905e416904e412903640b901e40690164048ffe3fc8fea3f98fce3f08f9e3d88f5e3ca8f0a3c08efe3bd8ed63b48eaa3968e4638a8e263888e1e3778dda3758dc2364))) else (if page < 41 then (if page < 39 then 0x963a58c962658095f257a95e257595d257095ba56d95b256a95a6562958655f956e5569556553954a551954254c952a549951e5469512543950a53f94fa53d94f253b94de52f94ba527949a51b946a5169456514944250c942e50a9422505940e50294064fd93f24fb93da4ea93a64e8 else (if page < 40 then 0x9baa6e69b866e09b666cb9b126bf9aee6aa9a9a6999a626949a4e67e99aa667997663398b662c98a66279896624986e617985660f982260097f25f997ca5ef97b65ec979a5e2977a5dc975a5d597325cb97265c497065bc96e65b696be5ad96a25a696965a4968259e96725969652593 else 0xa1ae863a186860a17685ba16a858a15684fa12a847a0de835a0ca830a0be82da0ae822a07681ca05a811a03a80ba00e7ff9fee7f99fe27f79fd27f19fb27eb9f7e7da9f627ca9f1e7c69f067949e2e78a9dde7769d9e7509d367379cc67309cba7249c0e7029bf26f29bc66f09bbe6ed)) else (if page < 42 then 0xa52293ea4ee93aa4e6930a4ba92aa4a6928a49e920a47a91da47291ba46a919a45a913a446909a422905a4028fea3ee8f5a3ce8f2a3c68efa3ba8eba3a68e7a3868dfa36e8d7a35a8d3a3468d0a3368cba31e8c6a3168bca2ee8b8a2de8b6a2c68a9a29289ba26a896a22a888a21e874 else (if page < 43 then 0xa812a03a7fa9fca7ea9eda7929e3a78a9dea7629c4a7069bfa6f69bca6ee9baa6e29b6a6be9aaa6a69a5a672993a64a98fa632985a60e981a5fe97da5f2978a5c6970a5be96ea5b696ba5aa969a5a2965a592963a58a95fa572959a562957a55a955a54e952a54694ea53694ba52a949 else 0x2ae9ab66ad0aac2a84aa0ea82aa06a7da9f2a7ba9eaa79a9e2a77a9daa75a9d2a73a9caa71a9c2a6da9b2a6aa9a6a68a99ea66a996a63a986a60a976a5aa962a4da92ea3ea8daa2ba826a07))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2795 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 43, refAt (2752+i.val)<10986 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2795) : refAt i<10986 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5932, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2795) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5932, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 393338089375083433 163049132723609885 393021438665495038 110551382389364242) (.w4 82973856155937702 135182616108664754 111546453362545210 110552679453493158)) (.seq (.w4 130259613202590630 88739733786695186 164041506435568006 378235923773467554) (.w4 201751104707560838 11330272025450078 391885411135595394 392739804688884326))) (.seq (.seq (.w4 371061124921233038 392450555796718670 30892812878422674 57069878674001502) (.w4 211125574763350 43700315172569102 129276946090626726 199366568761167414)) (.seq (.w4 184589046650574374 50173183071556810 392313288615206950 184999834322011154) (.w4 46380270936888454 58759229653745894 36663647163984782 392346647802216826)))) (.seq (.seq (.seq (.w4 114069811008178529 351072145111976266 162908391011722962 161925839932035462) (.w4 198795677509823242 114074728792632187 298300195491352146 84489655160473862)) (.seq (.w4 162344174090520842 84480163282758546 163330779522599174 392769212334934282) (.w4 158260901298119205 223847796475891226 356984575633070222 105062693549574386))) (.seq (.seq (.w4 289430877617852822 349672947966088742 351071741421881390 131947462095739318) (.w4 309700490440780675 83389515357295138 13311652351776078 349667935725497098)) (.seq (.w4 351071741415721338 131947462095739318 31175391669159635 226099527544279374) (.seq (.w4 356982801807254094 154604870599249066 81561113328161106 349673003678108026) (.w4 390476567350414958 130259613166802290 374258041858758162 146730335786576282)))))) (.seq (.seq (.seq (.seq (.w4 382177256123601014 130258612233373394 308708860037859027 184859810082135894) (.w4 493068692690058 361634735831351654 388647478212887630 57356614806605402)) (.seq (.w4 30188584242448190 26819994158432266 262522036590411782 72557955854701890) (.w4 41871496703707190 128845271570516274 69315672171284770 93810149671635418))) (.seq (.seq (.w4 161641263982905606 128012696462889282 387665386852133722 42010833926160526) (.w4 71586379137038 12455278754333018 130967719847864606 129697706687270566)) (.seq (.w4 35125438814553070 13303594916059742 199501108537664182 187257312118383298) (.seq (.w4 12314536683053094 211712981523311502 41873433660163594 51592120090960590) (.w4 187393441357565606 65945272771384870 51164221325907842 199364219532414634))))) (.seq (.seq (.seq (.w4 312652356961250058 51621562144982366 307865903687993773 125330399227873738) (.w4 159950696142279226 162767911214060098 372999096988145170 349251908173638446)) (.seq (.w4 373065964020505014 152494044640251657 198795677509822826 152922175437318507) (.w4 198795677509822150 148277838316078511 231594195097692522 358223477306101366))) (.seq (.seq (.w4 71145259338501610 140109235726788306 231594921041792786 135295295751261814) (.w4 165441803241202250 231594921124106774 157954031376469622 157841570841438114)) (.seq (.w4 247074228172695914 132224487552386510 30898280574420410 231595453738326514) (.seq (.w4 185005070067764854 42010666412212762 57350910904829486 71586379399190) (.w4 361591177281882 376403828142965090 265786747643956874 26819994179800678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 237495583542939198 312648736374858346 313076631137092958 289573096930739410) (.w4 392306124600312098 376694699438474258 130963480794835354 43418990770463414)) (.seq (.w4 392306124600312098 13303594801763534 130259613027341858 130966069828883986) (.w4 385701895453740710 387667499976562018 237535762734324150 45115150680664117))) (.seq (.seq (.w4 157988660585867675 196550745318298006 31185217691684470 284930211482767054) (.w4 107745377246974490 189649561739662866 102107137367281062 113515403728455566)) (.seq (.w4 282288192443983730 247347761511731669 382879539179623038 162345677282019662) (.seq (.w4 131525249725046614 85640834049316298 111958761552154062 132233489680762798) (.w4 130258543725579418 246649971071167107 223282922411857282 165441953488899418))))) (.seq (.seq (.seq (.w4 265786211006747158 355297856115379802 122937269207240310 347975529524038798) (.w4 1305273970398674 329827510560424198 290133783299687902 7822847177861530)) (.seq (.w4 44825467715780698 59181580897814202 187110883758638322 12314536718574262) (.w4 193032196582737190 196264494368499570 77627434550103670 196550521858623390))) (.seq (.seq (.w4 199505227488236198 390335804058441250 128001864510546338 127866100947292842) (.w4 35678033514270310 319833532896084966 23861680839001962 362188207604048254)) (.seq (.w4 34275666716337310 388622826268591086 211740730221339206 132375043210027986) (.seq (.w4 60588856701681710 494279883695442 12877503860244838 30188562766955630) (.w4 199505227411301046 311382073091102242 12314536698512358 282254098085807054)))))) (.seq (.seq (.seq (.seq (.w4 1346212759147090 290137627493990458 387665386852128290 56788922307286214) (.w4 133210049477543702 383722138875143326 35124738954832282 129690641376936950)) (.seq (.w4 3166832222342710 60588856701681710 12596020280370514 65233185264960854) (.w4 312654040552374294 46373378222916958 355297680228161250 322363213701387730))) (.seq (.seq (.w4 198798769856255526 359091599513034 13308937930211682 199648099609936914) (.w4 29626184331601679 53275820223175582 39734867511414362 39903044712989290)) (.seq (.w4 67319565443203074 29625904907882190 230188022786368386 2047988922526362) (.seq (.w4 274227298897560838 129276885910487314 198803618809712178 5559227434085130) (.w4 43136527684665634 57350910904829438 39899470938965894 187111412050231298))))) (.seq (.seq (.seq (.w4 12314536718574262 199360740671685926 302949355788238858 36662521776909198) (.w4 132928583119973019 289145447091479426 230176821502869542 21642385487500834)) (.seq (.w4 9078304866762789 63129587874996806 21639048161724170 2041417564094501) (.w4 132936102554477866 45108398746445878 21614326592117386 276761205227193450))) (.seq (.seq (.w4 387667478437112474 28217963059286698 60588856701681710 53974143206630738) (.w4 775806396858382 12173794927378798 312654126616740698 46373378222916958)) (.seq (.w4 357927727866826 392314994071109986 383757065224263210 129127579745977109) (.seq (.w4 285310733796447514 9640820923503770 187114392766323898 97183073481303339) (.w4 364358510 0 0 0))))))))
def a0 : List (Nat × Nat) := [(356,708129208448498554473296404502),(2782,2609492117454363900985565106103364282023772200),(2788,176082647863541266380344962231443580258823252647663212648791638024),(578,176082647863541266380344951341909357936158115073507344952705777672),(2790,176082647863541266380188842041964478511516897003511738470083166216),(2784,8835253182834491679560297963753825288984362453802622906499565341284474904),(436,4857231804437015989259422399124372899063724425399982334347426725100257947677295353861),(1811,1745793962398680899088668549341366984223658824927807327751644725231621),(2227,21742111803564564793683957400541562781119241633836),(363,42208120895224751343928188382938529871),(2650,96273065638834363141819036846640726872532902576237672767024201744),(2787,23878683261833532324102149),(1687,286986024861775),(1888,39050129283995720499867560804866449452),(803,54959924648579221722877861453245352444210656068871628992491970083418165976470252740313132),(2662,118071882600882706347275143871931162327764833919990626672198139915),(2499,4766628724025154339114207028682774),(2726,18611342072020982763247586272895803414),(153,93091014645396300869591093),(2378,129187576269512138460335277905726168300729825474999189423687557124),(2779,46405498349426595682495728864999199673705457901620)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162345484218208761 63941943205892586 29635001736037846 199358597387461190) (.w4 12596020255069734 12877503867586142 30892258798928730 71586629354358)) (.seq (.w4 392314994071109978 129971476404704810 128846783553771623 25553614477271622) (.w4 9927759127316306 31182856526823698 383729345521714022 129974972594332970))) (.seq (.seq (.w4 33566752120974170 15974523129102494 57350910904828550 71586379399190) (.w4 312654040568496474 46373378222916958 357927727866826 392314994071109986)) (.seq (.w4 383757065224263210 176279066615944073 177123482936349566 177967890687529842) (.w4 178671556655125346 179234485134365514 180078892885283642 180641825659491114)))) (.seq (.seq (.seq (.w4 181204758433567514 181767686912676614 182612094663594742 183315764926288610) (.w4 183884169488700118 169242449870131918 207381862546876214 194996950684603458)) (.seq (.w4 179800901131376058 203584789347635942 350939731308519042 69175591592987518) (.w4 68611821305662402 264940424279689102 357131996342195130 128856713594480338))) (.seq (.seq (.w4 9227159563608446 387667495615005954 176840629326389950 35396524267869714) (.w4 69181878448526414 69035717478386862 374717499236752450 383168483217713270)) (.seq (.w4 231595367928366570 129693592171646582 10207369892660214 176847707523976898) (.seq (.w4 351773521828060346 131524979103044806 168962602572915382 168256810709226174) (.w4 775415699936754 3166642897748334 128012662202372778 322360632276880986)))))) (.seq (.seq (.seq (.seq (.w4 12455278642533926 212955529020666 392314994071109982 383721880852174378) (.w4 155451017819630219 85365599813045422 68049116174945998 164455880696336834)) (.seq (.w4 358533718865416574 231595367901767330 146687133863186038 150945618589854170) (.w4 132938250906445366 9792308657193018 35124738856391586 129690641376936950))) (.seq (.seq (.w4 187114487278676634 322363230901703950 127863914563969718 198797790603717466) (.w4 1618577760135946 44825467723776158 12314536986608990 39899470938965234)) (.seq (.w4 168819773401792514 197670937185424058 359091634639538 13308937930211682) (.w4 199648099609936914 146730336001626819 198796308796608742 221173688845576970)))) (.seq (.seq (.seq (.w4 262548243493492610 223144173442109898 262584944076331142 222577289289343521) (.w4 339959415508897550 223709953773735174 130259612953683850 73960163739899410)) (.seq (.w4 68613088316165542 114071017994389402 284925083289298827 327711981283514242) (.w4 220890174627584266 356141138588799418 43429431663594666 39899470938965334))) (.seq (.seq (.w4 35117961275184346 68613088363088258 67907914843228058 196827689245024222) (.w4 69033849118987634 304064432723273378 7818504780447806 309556007626670082)) (.seq (.w4 387662659539113170 359091489669126 13308937930211682 167976284919759890) (.seq (.w4 198795677509823374 158230949365092006 223847040459152758 157839552419793834) (.w4 251432344352785870 138701577345109342 390479445152698742 776046948058322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110700782922039662 68470881997229302 349664370794105698 111962567012587254) (.w4 383731381371733934 2040760436327414 12173794897501070 189368013914312242)) (.seq (.w4 12314537034581130 390335804058442334 168112048691814818 231595509466469930) (.w4 168959381487554166 156009518231230679 220894576972337774 160655985531100822))) (.seq (.seq (.w4 223707192137683350 39904972974659318 85639833379343894 68470881990150582) (.w4 69033849118990302 383724788689086114 2040760436327414 12173794897501070)) (.seq (.w4 189368013914312242 222936758031042 12455278678049118 36662521873115990) (.w4 231589629865169578 235214355523243638 162767713647790398 129693467554027734)))) (.seq (.seq (.seq (.w4 304064432723273378 7818504780447806 309556007626670082 198796858586502354) (.w4 12314537034581130 390335804058442334 168112048691814818 223749394490660394)) (.seq (.w4 239052384328165493 38639714397264798 207665261770900562 311388519886169498) (.w4 309557768553825254 189368013857169858 59181864080708290 22730420823065942))) (.seq (.seq (.w4 70379506566282 12455274162356246 12314914642657626 302937682058488662) (.w4 13300811607649166 198797794898810402 364447041864575754 361591446472067)) (.seq (.w4 168990923553832974 319264970344040217 43700319427166218 189367446956352194) (.seq (.w4 302943158262896162 3308754807620994 49619209870317098 46654578507448698) (.w4 320678954108552682 56787583191155922 365565864433098990 199366568654479778)))))) (.seq (.seq (.seq (.seq (.w4 46658542761481770 71827082642666 283350905716812478 63967136402834246) (.w4 43568021549418290 365575717373550634 47786195052468094 384987401552856258)) (.seq (.w4 198797786135462930 3311263384283914 320144227324858058 378232371735634993) (.w4 55812156370163218 21894233771803866 168965338458300342 187256947313683222))) (.seq (.seq (.w4 42861860252361122 65519122657640734 46656103333037910 199642211065594898) (.w4 128857001198032402 284505596952412254 256780659887280538 130258612412290402)) (.seq (.w4 353324828788370186 82545906420886422 357969214046668710 192746241957370938) (.seq (.w4 198795677509818042 231594319970215095 68612903750143606 111818036983434342) (.w4 155588177812433831 198796708216377946 392169750089935626 301111165734162970))))) (.seq (.seq (.seq (.w4 204286775994951326 231589621089768922 392212193850494582 386678776955866185) (.w4 81278014895622422 164313476621732458 157559743682777410 287046075577601918)) (.seq (.w4 130259613202590630 225227165113456146 274657598933243638 80575426953808134) (.w4 135183367789417022 193307873155944830 393156146052404646 66365562235333510))) (.seq (.seq (.w4 220758594052230798 387665313776731218 378235932118817206 187252085112116754) (.w4 199501473856687782 383590548495240786 164314683515407282 157560637008974394)) (.seq (.w4 195138491318342130 130259613202584942 122797200762574354 105350361875942642) (.seq (.w4 155449570374651042 157560637008974394 387667478467645938 166292159578281383) (.w4 255824210 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2779,46405297622299543415931576828256717361036000657452),(811,4857135451848170353731620834327065869712906400324446714911933691551273043301478170640),(2726,60452305177789276445048848),(2530,216719366233916680048998613184497987587543989910527368883251792786872848254759453204625555193560922521616),(2787,2914878327860538613782),(352,18278791686639621478401400834051129355),(1200,710615969634353241560135098382),(1354,2596462890218823571479365939355677),(2597,174245675589258819480718519183207670333444),(1355,1272630773057010198091808366621),(378,2576143342111245330865206868549648),(2274,628933990896857705445723537437),(2349,23386869860848112630757442039612487179463379058704),(2785,21376959401681830528370772966810043184599514939408),(2793,31832557724486549416806696250650722619881826281654915977342786048412103501997890634711056),(1824,525580399237420169722836339892513834829605583571816426809385883901494628862986578240074809349),(1390,1569466268877410683397048505317584449556105866455541973008),(1385,191585237799692607039370049382976379080595722582949904),(1951,862821972289878171437551734019284761566418720749461670311651539746856)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194152431355892117 393156124498138522 130259613202585018 125331798402897426) (.w4 198803666115562974 392594690931862407 357967878325341250 192605508763985750)) (.seq (.w4 231595367941215942 159221248592252534 320113295072763798 35678025256217478) (.w4 29063187085198434 21893327476035134 41873373660781466 390480128066789430))) (.seq (.seq (.w4 392309638244404854 53275206336056910 127720621489587310 13299793700520262) (.w4 190769667628800498 313353639296173074 493863278155302 302943158430401754)) (.seq (.w4 248654041558884254 156582303727554989 378243830621742930 23161523112089106) (.seq (.w4 388234129479140334 66927909873227282 35114937721095266 56225844247334510) (.w4 390768616762809475 158262262846393262 156996759363850538 231595367722586518))))) (.seq (.seq (.seq (.w4 104192847695646326 387664575205149782 193168269530306998 123078504911907719) (.w4 134900990968535306 195733872783301419 222860430702218665 195700423367399690)) (.seq (.w4 222899063930297130 135744784392727429 222899064031613550 134619550197950409) (.w4 194853215210245882 393191424855316918 133774463850720133 393156974946619722))) (.seq (.seq (.w4 82935516949457758 122373756647967998 93945853396978850 164314683499546886) (.w4 164455880612188482 162767838182838654 195038805160957350 192608270341837357)) (.seq (.w4 156291461426482583 113788860089306910 204708554666610070 154709419736501486) (.seq (.w4 82554466306041338 204994960408119182 128288171504112994 190911071085334098) (.w4 47360207127514738 128857001198030542 53132428571126270 124063730782932622)))))) (.seq (.seq (.seq (.seq (.w4 354169469500204990 157138257105065666 387667478462796202 124626853582901671) (.w4 357969587759387283 116569560639154002 391047463038815650 164175024110898338)) (.seq (.w4 387667478471839126 156432671453909651 164456864159437326 231595367724159634) (.w4 360046532009463414 298296922855118154 163330921216550146 135746068644827654))) (.seq (.seq (.w4 161330519910454802 257209758240282634 198795677509815770 167305170533291362) (.w4 283803946464782265 71144915751086026 155731092559825602 162064193686933382)) (.seq (.w4 231593709824971410 333377803389570678 158404864360917853 130398134306153730) (.seq (.w4 211888936679837254 129416021162135122 131102921116943454 199358618776705154) (.w4 198803245146510890 388228371029628106 213962118597643942 95916350223354382))))) (.seq (.seq (.seq (.w4 387953690705594490 191760675847212018 74241372405835870 308156655795111898) (.w4 113649329418734510 154603796800276402 158404834304790922 130259612988018534)) (.seq (.w4 76954116780267026 139263861763674429 133741647159822666 392730544823405030) (.w4 68049189176284486 387953557824669598 231589479356763122 921388600856182))) (.seq (.seq (.w4 194186030808634898 387982823487901401 387945594711117577 124775781645986579) (.w4 114073612159880970 195701333901744939 114071541898488674 82692381177120742)) (.seq (.w4 85500100856187998 225534687749671290 71154725491249030 198795677509819178) (.seq (.w4 133743266290275682 194154832131861346 194188427406158610 113930207551228253) (.w4 162345758798055686 387948811685269842 231589414931335306 122056935234670198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68331171004489346 68049975364356398 69317020609487406 155456395077683818) (.w4 139546238499492410 231595367727698418 161464810658664054 231595367900979170)) (.seq (.w4 207915101008236150 124771588650010886 136133265305964254 161502613784562142) (.w4 81705991471834810 82546091095165442 112099486155606866 354173648637987942))) (.seq (.seq (.w4 122096031253075650 258193360316115722 357968913398958354 354169697017994366) (.w4 159108577600411302 76915788459478758 311393540835053158 248624440479915138)) (.seq (.w4 22730386422825730 43839742655266834 313074569418966226 187256947223372490) (.seq (.w4 127724916589401234 129276073931383202 13303659170958902 199642215533849434) (.w4 128857142929337098 53269240459373054 39899707177107742 190769667657630954))))) (.seq (.seq (.seq (.w4 38924289181582354 302948565817432714 189363912106648002 48353044634739394) (.w4 12596011650712786 199355058361270622 3319161648911914 190769667657630914)) (.seq (.w4 337286935566189586 320681420439757982 312836082914367010 387668586748645949) (.w4 355473777976089014 166430040799779121 165582725404365210 193032089073033266))) (.seq (.seq (.w4 259028560668075894 286334489664228898 45255711983732574 39899243354590830) (.w4 1626484829394138 8101457224213842 237505259767671642 110698751239192586)) (.seq (.w4 68470881997229302 68752365546710862 168122472721491618 132226845517745802) (.seq (.w4 71676784346498 302949274357404974 23469095025317418 165582725589439101) (.w4 100387940399257106 226942973217017190 193032136449791718 100703739680856502)))))) (.seq (.seq (.seq (.seq (.w4 105907049552874958 120728200007452582 135183367911975653 128989591231074870) (.w4 133350825599632490 387667504271527534 68050507783674294 68470881990150026)) (.seq (.w4 102529367012740206 378242619325089686 124915366893950482 387667478468825666) (.w4 96760019136064231 348122288856960142 131108762415474386 258894506425123090))) (.seq (.seq (.w4 120683601260781818 231587503611380378 10062896139013750 6264877722961006) (.w4 12455278678058778 105908711730651062 77627434392946598 167980811722491806)) (.seq (.w4 127863914565544446 132228954172235830 189371836369536386 262270041221960914) (.seq (.w4 60597747422920750 296604263191741690 53276726409767770 190769667653042554) (.w4 199645372510180882 348079709294755934 231589427961990286 68612452778577526))))) (.seq (.seq (.seq (.w4 68752365546702746 124913915195008674 164597459914394966 35678025004814902) (.w4 290131846242307686 77627434620230282 68470860470486926 237504770373260550)) (.seq (.w4 168120174932207266 199358554352325286 198803245387552298 44263247943239146) (.w4 36667937544799866 12455278631784074 44826215040098230 8101457224206010))) (.seq (.seq (.w4 3307737214426010 239044245360647455 187400807226483574 353319081286942) (.w4 259309202399494158 187814425436823790 70675874257818 390476567350416686)) (.seq (.w4 387665386852128294 250167097379618910 164034561473319482 167520431254083090) (.seq (.w4 231595367893244630 204849661516254838 166712615338153659 130258612269817418) (.w4 296889894737914634 204711346360226218 190681730 0))))))))
def a2 : List (Nat × Nat) := [(164,90673384367088779269480453),(2758,2832513165446196507563801274868152169220276253),(1824,47134810595780899646197523189143321856459749433364),(2775,105324043751755324008832926454382451876639566723560589968680484880),(2785,328071418684288937540426925251945867345999),(1390,328071418684288936633621762975243695128655),(2793,2854813923772882062803793525752677948914565136),(2756,60452821907317864934998032),(2776,104913621860640128910061084904445312138476095357015863197302161424),(546,64158568091118157255344222579816235230886024550151877996690421928137201202275935043321868),(867,1563320569907748182752291150188860733047434793986444951568),(1477,4728332417275138079840208201637676708313219112),(2525,64306597202086233492098680646188073039),(1612,345760950315948522363979380843304733900879),(2745,4315541324808117875939641580566039986698977359),(857,46751693210320305481344545374189399189830171498323419744070745947846717499716868331962412),(1766,18611098683105738869402007414113542160),(1777,653417250494902794269117933353433928687632),(1184,5530904711883022212494165023322087948670042128),(1454,227104539392579754786944337161818857447984274137847104595195953168)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 250171694027450221 198795677509823242 166002326618414023 198796751162380174) (.w4 261531686019337846 157982806642203890 354877207231532510 122940262840998326)) (.seq (.w4 68470881997229282 105907032372480854 192609872184936358 165024096399301571) (.w4 226949948319275970 130259613074527586 68893081525229074 124345133740394402))) (.seq (.seq (.w4 68049691682342814 69033849118984074 199641257726912162 89166590073674695) (.w4 165582699595238318 231588354048200454 307763580508900982 198803378499293593)) (.seq (.w4 263788914671685238 139827765249640690 352204955911524106 116745124767667554) (.w4 69175892236896158 168116056207984554 386291246364562986 130263293835552629)))) (.seq (.seq (.seq (.w4 102529332651952982 167980811722229654 166679145769931434 386264811046509394) (.w4 61717458187128462 250164946476402402 62135611902862058 131524979102782738)) (.seq (.w4 327425768846729758 128010459019289562 302937544736575094 68470881990151242) (.w4 198803245182953122 13311523437875882 307341582792724018 337143428699331525))) (.seq (.seq (.w4 192891110874480926 198803245146508850 314518846806761890 164181084231772917) (.w4 164034565772349186 130259613202585774 35684586735769106 128849072881080486)) (.seq (.w4 222300757875171746 68752365546709738 102107128777083746 68612903628244878) (.seq (.w4 198803245350586266 386998034834461354 66369513397232169 283376021604729954) (.w4 131941960354309842 22316557765516018 10203470053441578 222300758060237086)))))) (.seq (.seq (.seq (.seq (.w4 102530492515951338 110693597361933422 68048686659864486 69033819013973918) (.w4 302948063055251338 201053361369453226 46374409025164902 53276726524450398)) (.seq (.w4 13300811609607730 387667504271534938 128857142931954102 53304424831461886) (.w4 123641661032827685 38774086442099594 128849137111994062 95526641931324206))) (.seq (.seq (.w4 95496847828916025 198797790603715458 307408924495250910 252275012577199978) (.w4 237504014337648410 318418767173321566 774071218668282 22729793711833106)) (.seq (.w4 35114688413237902 248198508865591386 10063948086576674 127865718623240194) (.w4 387665386852783650 23856617159724622 68470881989501346 198803245182953122)))) (.seq (.seq (.seq (.w4 257594403606303402 318287822157055522 128002161038140154 198797786135462930) (.w4 52847028174531338 199645372156412582 121815849025577723 197531088922545806)) (.seq (.w4 95496276722395190 130967006960886942 318422636947644218 218777325471073090) (.w4 337990409417205530 60588182402308702 260434732980700510 211121302079010))) (.seq (.seq (.w4 70748970227278 239757433507355850 127863914736981294 130259613205204590) (.w4 52850966297258894 387661817899582118 122943441002759186 105907049552874570)) (.seq (.w4 167980811722753958 199641257755617790 130966904089651655 318424556860016490) (.seq (.w4 337991414314637386 353319063329374 12455274162357794 239755363298377730) (.w4 376267969514771758 7813011579013986 167975322972661410 199648043631182866))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198803245147822518 23856617159721054 68331793981680071 82263099982680638) (.w4 93803651342869026 128283107658500358 139545345173557570 305757001818378770)) (.seq (.w4 15974398622764058 131096985765358458 323069667187166858 130259613205204530) (.w4 233694739352726414 333065095348421086 128851258708530706 388084695854941662))) (.seq (.seq (.w4 53269867376615238 70675846736650 199355771216532782 82827660574886939) (.w4 88745601496324358 80574692514400178 139545345165167626 199359460621750838)) (.seq (.w4 198795677509823242 88746940585711334 165441665754278822 347836011889495814) (.w4 231589621119784302 225432566432861814 225401900363621557 41878785263210190)))) (.seq (.seq (.seq (.w4 128569521855202106 22730386437513714 8101959775879182 129690667475340314) (.w4 281695912337280678 16819347791878642 131243529719578910 199366568654472210)) (.seq (.w4 130259613202585126 198803245146516366 187251956302938206 322114552468804814) (.w4 82554466509204373 357969214046668710 192605508763982906 130259613202585286))) (.seq (.seq (.w4 117025752741025298 106330524751039566 81278762185460186 135183101509699826) (.w4 157560551136497534 95467183723058706 116044065895683834 82826097167633506)) (.seq (.w4 128849145797216558 52850966479317502 155314094261307699 347976586302525302) (.seq (.w4 107314428731264322 206820055211510426 287040114202711730 198803245147822518) (.w4 313071867844035414 193168093439530530 138562252991401283 80575826408836966)))))) (.seq (.seq (.seq (.seq (.w4 107321253472963646 206962085428799134 118016082803758826 68331428696361826) (.w4 119419167029921694 231587503610072666 132367540025888374 193023503365506526)) (.seq (.w4 212023387949362 119457027354330322 81278014879238433 165300928310479474) (.w4 119420575805411078 390910354898094386 307445022723606378 29063187207619750))) (.seq (.seq (.w4 35119829587264326 30059297156571634 233703195812234410 16819347482148870) (.w4 43421542033850654 313080105591178458 127719517653378098 390476567350414902)) (.seq (.w4 387665386852783650 198803245146516366 187251956302938206 322079368096715982) (.seq (.w4 66781813343430927 354316009655307982 131945310222880378 41873360630779534) (.w4 221600716902965746 39909242286315974 15974231082992810 352155151040654))))) (.seq (.seq (.seq (.w4 12455274162356226 376402788427694426 323066901252736294 187256947305687310) (.w4 13300811607648710 387667499976567642 378243972297595318 23856617039533586)) (.seq (.w4 55803107046819306 29064239397799734 71586403910462 133209456571389230) (.w4 392306154699034222 29098203763638366 187260615105119557 22871076702061902))) (.seq (.seq (.w4 633321127215562 42160951785891970 376265684512868210 53270752124928826) (.w4 199507306142827538 3319161648911914 201053640713602539 12185211179303226)) (.seq (.w4 127156421673160242 198803245212443054 237222366693393058 7811873363663398) (.seq (.w4 229197139724540226 4574275725238882 23725006353661978 36666017812783534) (.w4 303400933296767354 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2718,23386769517023456669709212940488703690309034786860),(2744,93804909248740281120848910257206297711531781123648305149430071300),(2508,77378779627727334647914500),(1579,43850245811586229029595395864472329500696978325520),(378,195614173391728857528567832592),(2155,1806467902938053945415840890569864345142042638)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 378243972537328045 334720475482494482 296616018476991418 199645372512797714) (.w4 337142376425259162 198792748133843230 127871550945045278 40755333369364858)) (.seq (.w4 33707523992758987 322369071880673726 385411027240687186 21611101110211742) (.w4 40753791647683846 36662281082176286 198797790603717466 129560830613458550))) (.seq (.seq (.w4 18371372576211918 13303594989068706 378233625785991262 382744316568578499) (.w4 18377720530534746 388370229737104386 3318873750569186 13300811607641654)) (.seq (.w4 3354346021000746 135323220647159457 345022043785596694 198795677509823242) (.w4 196827689034621203 105911744068131122 124344687064976226 69174560797428810)))) (.seq (.seq (.seq (.w4 68189411263580046 352197654174042026 198795677509822114 123819897948279462) (.w4 146723485298928497 241158245546922214 39484113365175742 28782038287195962)) (.seq (.w4 10352711700643898 131239114787979270 338826072555724798 187119937862962854) (.w4 328281871975652722 128001117175219126 199507306164588142 302938489630043022))) (.seq (.seq (.w4 7957760659760130 387661817668250398 61151445092242962 213569149520511934) (.w4 201753325280895946 128008062412719390 129554946332888686 199641257872531874)) (.seq (.w4 187538482163418382 34269821089555822 13303594989065746 318393281895672586) (.seq (.w4 12314536704812330 9646180868629506 189362950100549914 28078372633908434) (.w4 328270193741332766 34269821441876386 390476567350414898 3319161648911914)))))) (.seq (.seq (.seq (.seq (.w4 98167351069944607 120693067358481262 41876427266008882 129977751540403918) (.w4 130259613202585126 336151862451443218 43137322240114694 59180498253448702)) (.seq (.w4 122939974968868886 383731381371209630 167970572457024094 298543081299973246) (.w4 163330655014292814 154884812402363727 160093675579707114 206258745723266950))) (.seq (.seq (.w4 193032136449796974 133350782737654666 126880912514947510 124345322684753690) (.w4 68894232576591774 2193141621917602 391218901045678758 134338659344523441)) (.seq (.w4 356000362466053998 130259613201409746 68611782906549778 184582342345557914) (.seq (.w4 64115694135119378 155306277603155187 386399024275329558 391181049447128306) (.w4 129409011989807990 231587503603392314 776047088438902 12173794927378798))))) (.seq (.seq (.seq (.w4 126886676522926258 68470881953720054 359091835578018 184582342023512418) (.w4 217190404394634 120721482732601694 290134015207479897 131106756528116986)) (.seq (.w4 43418376483701010 376543543084909810 10213756619003426 184586495431742746) (.w4 120729411135668230 29352646286574041 129127858920164946 120686281303596226))) (.seq (.seq (.w4 5559992052023358 71586391720426 492617917727066 10213756685058406) (.w4 304069131237004570 387661787484591230 155736860770080023 198796446228484434)) (.seq (.w4 167974060331175542 104923930578228350 251252398979222442 135324131056880798) (.seq (.w4 210765192826655174 110693365447330754 349664383678744486 353042079104173986) (.w4 198795677509822114 251327602836573714 152633012402462341 344178172908474606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251292650415135430 230180227452966170 239046693492035246 276764198811927214) (.w4 127304954795728966 1346921193481114 46378798480294170 376553438865198730)) (.seq (.w4 36666017813569986 199501473928511866 392317579399206418 1624114327388254) (.w4 20759357215015070 12314536986608850 494228369376426 12173794927378790))) (.seq (.seq (.w4 12455278678048946 189371495776620050 184581117957053326 113083848853523986) (.w4 387665386852129418 347975529524038310 126739741270026906 138985079550676111)) (.seq (.w4 304100986963038070 189964516097593065 288305020600389969 165411649478531726) (.w4 160093864575834310 130397219475629074 260295589080671186 290133783374006098)))) (.seq (.seq (.seq (.w4 336157579238507538 12596020280362154 12877503848318610 85639133178954862) (.w4 187112704927139894 210338243204032334 105907040962677602 210765231521073062)) (.seq (.w4 109143337530494666 383731381371209630 167970572457024094 318422563989034110) (.w4 130252921282696454 66082390779005983 329821789428326390 46384055838248642))) (.seq (.seq (.w4 131524962043104906 390477280399920694 775522973713658 35117961194176878) (.w4 347975529524037790 359091511437978 126739741270016354 35404684592352790)) (.seq (.w4 211155642295634 388365470631264606 13305759651922014 88037995902632114) (.seq (.w4 157560585469367962 211744311317729730 162347781816518482 356138755012891246) (.w4 220890157375624722 206815828703644918 211741589344524747 225536796658704290)))))) (.seq (.seq (.seq (.seq (.w4 161360506225239138 198792108210459170 232292126366340466 128007486814758794) (.w4 383732678399951890 203582508648566182 67907914843229822 3309420541839746)) (.seq (.w4 219521609101814538 65940330336424345 154604952256324706 158404825820765162) (.w4 13300811692969830 124345133994683226 130540233299662042 85640834049313622))) (.seq (.seq (.w4 387661512670250910 387069976617096722 154604947961349970 120412726087853154) (.w4 36666915490042214 327742527124341114 88036171938337237 36666022193734754)) (.seq (.w4 124352319481250170 187816259185478498 68049691740149402 68470881961183114) (.seq (.w4 184582342378858146 198803532792401426 356140355909818102 206820437265288930) (.w4 203582672074249690 312652314086416350 301674678211253458 69175089109339246))))) (.seq (.seq (.seq (.w4 67907944876803982 35125713897064346 6266776077140982 336152957705198174) (.w4 18930439912228190 774058333765678 12877851710783494 13300811607769438)) (.seq (.w4 231595367761914714 388365200233401974 6303635609947666 135745454585483013) (.w4 223144193722388218 124344184810053858 68331179543955358 275498449463510930))) (.seq (.seq (.w4 120409960195756642 206815828703644086 163477542895526115 68470881997234402) (.w4 347975538114235330 206817606928110246 158408450697502947 9227344398062038)) (.seq (.w4 231591351991342838 68470881997228470 126739741270025890 166573681913927935) (.seq (.w4 231588555910091222 105069814556827875 231594208266490310 235112976009042015) (.w4 110692648283476418 354071140383917982 0 0))))))))
def a4 : List (Nat × Nat) := [(23,2914878327861612371997),(2116,272255139473666733800250916757609365471248),(2304,47136616937083176930735706551016488808386379513870),(2759,23878683279861125107392526),(185,5352527334180117216096835321179669408787267600),(2143,3163293810719324253174626125324423598580546049167063089163),(2160,4772665760681306469475481110708583490776301592),(1446,5040551013508769471714268121731837470932566032),(44,47687656820091374403335458262358278155),(65,5687024903023395169292455702657663697001332752),(1599,1508141752340741126348903485001307950915690976619289247755),(2104,2810190655470491348690239944747103792828727342),(2515,57944031052207930994569785461059917315396846736318987001583608695361567444552450547482648)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68752365546710861 126739741270025890 223144194043517366 85649565807743386) (.w4 167980811722491806 354064204223812734 162914313724962773 219520264740606502)) (.seq (.w4 135886174949681157 219490917205479170 387672160040067298 124347637724551606) (.w4 68894232576591774 184582342345557922 113372363210329618 256920436226329030))) (.seq (.seq (.w4 80576379402163554 136030245226352542 80579214080578914 161079151528447898) (.w4 19079136052711194 355151054012481586 192609636118898514 85641018772625662)) (.seq (.w4 387672031045158814 126740175026592182 385662773511525030 35683823455638882) (.w4 225156627604636654 221978258448657105 70675876752190 127871718401188790)))) (.seq (.seq (.seq (.w4 321702544497249810 375848819334122585 192323642732121290 315324045624377887) (.w4 31183346113652078 281270388152933574 80582028248944878 137857036418878378)) (.seq (.w4 1763825094955238 199499356370576974 184589046586742290 49470449080798738) (.w4 199366143440520742 99720285510405682 358955702710282134 375561937139994194))) (.seq (.seq (.w4 254810207128723258 129978756572456918 130259613202585122 110692115566761490) (.w4 111958761552154062 68894232577116078 126739234631518114 358851305948522266)) (.seq (.w4 259172850154809305 167974060185816670 133356352257496190 375566571205104242) (.seq (.w4 198797786244130774 110692115566759542 167980811722491806 76185116783219838) (.w4 154886504409795534 281267819941921654 358815133796602314 130258612299828846)))))) (.seq (.seq (.seq (.seq (.w4 110692115566759462 68048914293262238 184582342345557898 249464973408570898) (.w4 193166452768444270 251852194614778871 69033849118992154 347975529524039118)) (.seq (.w4 231587404878647974 254780989573238390 160093864583044018 249464973424170354) (.w4 358814343413174038 130259613021448626 68470881997231634 347975546704432238))) (.seq (.seq (.w4 184587964251706022 263813373410322391 80583213888642874 256078644116656694) (.w4 162767163868912154 127870756660646338 130259613202583150 68612826358683154)) (.seq (.w4 67907914843228058 105907040962677602 167980811722753958 163716185203479678) (.seq (.w4 255089740781000630 340521966017521238 198795677509823242 68613088312625062) (.w4 69033849118984090 356806816697750882 68754507895376114 74673068392255390))))) (.seq (.seq (.seq (.w4 192601325199362178 99720123647035299 256921278047788614 341187957672449378) (.w4 134485641710345138 167127865639243562 10063974124426450 340243686714966018)) (.seq (.w4 118152422336042346 68611636665453678 49479846527305642 211293100901926) (.w4 201753325127805390 131243856180479262 129267574403703038 13300811607641654))) (.seq (.seq (.w4 231595367761783642 392309638068506230 167974060331827294 35404121146102910) (.w4 18939450994131638 296604258856534062 198797794725407114 10449808978160394)) (.seq (.w4 242005299118409266 201753325227549914 2040743160907046 36666017971113502) (.seq (.w4 198797795076669818 297214242999701110 199356067634291933 361634736669884463) (.w4 308717411247926058 38915094674743318 313071301178360806 218637438419927898))))))) (.seq (.seq (.seq (.seq (.seq (.w4 341790145409915034 352661952594374 49330205562306582 312648469977171178) (.w4 12877860289314830 296612170473472002 323203691748589894 127863914563964446)) (.seq (.w4 199366568654472210 388365200233403942 187256878458541190 199645196337616078) (.w4 135461428359767011 135329753347458770 345028765409152786 198795677509823242))) (.seq (.seq (.w4 22729591852835810 39906991426438314 361591160504322 36666022000001378) (.w4 370356346513987654 188944078911770214 43427069434337434 312652357087598114)) (.seq (.w4 209775314684282206 127860319772148718 199645196337610846 296604263168944926) (.seq (.w4 157952064108702554 373029547018495906 130259613171525318 383583741080344082) (.w4 124908186768051362 164034552904225346 354318010896945734 387663028778642222))))) (.seq (.seq (.seq (.w4 131947462095739318 85501771637761523 164313476734851290 157560362155708994) (.w4 61436795049021310 387667478679726970 354273193958244446 307441994700892626)) (.seq (.w4 239046654848992782 41870921294089850 131947797269259762 35118004282658442) (.w4 313080084237059054 232153249671751966 42011456718709622 50032329596535430))) (.seq (.seq (.w4 10204045619299678 211121264984074 296612170197434722 36666017813561670) (.w4 199501473928511866 198795677509823242 185145812027637854 297176451753907402)) (.seq (.w4 323037584914716202 302947307120428318 199355058248818942 383694647886943786) (.seq (.w4 96029863093534770 120122343517261054 65941884105755410 113791269715644998) (.w4 46131679015671262 68331450140139809 298471633406855054 358953040743833489)))))) (.seq (.seq (.seq (.seq (.w4 85081822583269326 93803651538159982 80574898663000326 139546028064969202) (.w4 391603936250892818 198795677509823322 199504952611242078 322499956750876802)) (.seq (.w4 493274861339666 35117961448588506 13309805183052442 8098120220093194) (.w4 7820175693124750 127160222892761342 65941974078303006 46096537639527074))) (.seq (.seq (.w4 289815080724401314 194856981896955790 88032705893705466 114072635986382402) (.w4 269689619779360546 80582827158473794 157842984065111442 60729632973852518)) (.seq (.w4 313071872139134770 110416789888799946 80575418600458126 138701611759773434) (.seq (.w4 231595367761777022 301925329457974902 239046560506250770 130117664211411538) (.w4 130258612300092966 165407590570863370 105065420734273734 85360454404606850))))) (.seq (.seq (.seq (.w4 349673003680991118 130259613202584946 164563165639546386 387384006303356718) (.w4 122520369823026562 307199771456375638 351498858757952889 111404689593406838)) (.seq (.w4 67907979253844858 88033839725479822 269729252769862162 231595453554689310) (.w4 127719371799334518 185286545224696122 16824218266439334 322499956753630318))) (.seq (.seq (.w4 493863271859218 43558263443752154 35407188670489282 199366482755134666) (.w4 185005078480098506 199645196062761378 85122848163565106 359380158105851257)) (.seq (.w4 67907979268925190 197250528529155982 162767924147849670 228735676560642498) (.seq (.w4 107739449180522482 68611671122448838 67916509302822274 234299801326392754) (.w4 157560452299821445 195424617783302658 198795677509814642 79265886))))))))
def a5 : List (Nat × Nat) := [(12,13490217036),(2285,14890430707194266692899073145530224123479431692299),(135,23295369891048708723938721428169673159439331606666),(1810,694218402651152107075335601134831209300106),(1789,3126651601059766706933255836394571186750166125102684815384),(2668,3126651601059766709658339482759256324245673644956532031534),(2535,8276223441851117767318783910879256),(11,28714902945543320655478789),(2650,11752083207865522420682199456705044503554722550651251666911248),(2428,1348759220102995732878965567132148208487972729458471927824),(2111,23878683261833532324134926),(2726,6014197057817709740048),(2296,23295503718661095105898684322734575758560954892346),(2120,1062225702352847946524390604936),(1916,21376914824695751691203010872289800729848168415256),(2182,1819953557570409186472258465162505557054360539879710607081753756925975),(482,795414700248750852375323502281026347261109191698503882938378000646154),(1625,975557808167909828599837974538),(1664,96273567825372868869933122538586735375633565561539482793512648714),(604,3551845496643178425662266947086130697332562451719961565203016324056268996236116344842)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 313356044473928049 331367496874268198 187257312438976890 302943089591779558) (.w4 127866100858683614 121775709542616606 211743303065997006 386819080609665322)) (.seq (.w4 354732247785480326 196827573133186702 127160295936956674 105062994105930134) (.w4 203195815815352702 387103291536121205 110412358608820442 68048678153422742))) (.seq (.seq (.w4 358539650395215646 120404196380449206 300271528823722358 96205886745815794) (.w4 102531050784104494 70441198191839150 70027859391743946 103092368519661554)) (.seq (.w4 204427513483306854 120403380254611086 158404825737006058 36666924078927718) (.w4 198795677509823242 203195708198562458 154886504407439233 160232089635592410)))) (.seq (.seq (.seq (.w4 66786399119576942 81284594831135262 102108786722673130 360078940781611358) (.w4 204423888586876878 68330303388191814 105071352143485062 206676482787054962)) (.seq (.w4 281837760979506934 162910452521437070 84413203699405254 288302838772212161) (.w4 191054548566345778 225256356688107146 84375330654591274 193168162250493098))) (.seq (.seq (.w4 65940595507038182 166002532739522198 291264085562691922 193172994197100318) (.w4 80583037646342118 88037365728876982 281830606513805087 354739596339124574)) (.seq (.w4 163328541836249330 231588439947939726 195277145781112438 206648575276946858) (.seq (.w4 130258612442434546 352516104818338570 227365168495921541 107459083349728186) (.w4 384008647298190686 159953122798277186 85081766872164130 130259613205204534)))))) (.seq (.seq (.seq (.seq (.w4 11051790521800210 199504952611253134 36671957634188398 313071872139134770) (.w4 35407188582403686 199366482755134666 185005078480098506 199645196062761378)) (.seq (.w4 85122848163565106 138841821104120301 391472213879754610 68048854168569986) (.w4 387667289667348414 383726828763421110 254534366256926238 105348214307102006))) (.seq (.seq (.w4 313495214296599894 164034561500713530 387666293056671614 383726828763421110) (.w4 204287612539080222 193032222348879346 130259613202588366 383724788707038738)) (.seq (.w4 52285594102337054 199645372334809802 120131387722405414 158404860097401226) (.w4 52294733816336758 35124927673206242 128010858280453102 198803618701053490)))) (.seq (.seq (.seq (.w4 3319303316384522 185145811784903454 199501473856687782 187261070174389358) (.w4 8098497998823842 109962088134811902 386820296141118742 52288815408550282)) (.seq (.w4 130259612962588130 156715670905491110 198797580111645610 386821056495131927) (.w4 127160287335223690 157840299529539658 333629169655715170 154610956734374350))) (.seq (.seq (.w4 309837530078056018 99715820041084730 195281260479189402 157841326131972338) (.w4 129975870258745702 127725337445079478 39905166356713126 6123410036162810)) (.seq (.w4 187260782451949574 220750751254910498 199636365884851190 192603154801426810) (.seq (.w4 190489467411993970 50877210000954674 387665386852133546 261109052640662666) (.w4 286475093967314954 138848340877707506 146864377460756894 387661817726967062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 11053959598512566 20624130452033190 322499956753630318 313071876434232490) (.w4 199636365884855498 35680833808569890 284652460217769239 73959828682255222)) (.seq (.w4 111678596540467086 387673182269417298 268989368388357662 110841125162653046) (.w4 115196879159503598 386822001272228786 133350795354772026 152211474280290382))) (.seq (.seq (.w4 339287905912033730 305192617309703349 298436436430362078 81278852436659150) (.w4 161646048582764466 31183333171995530 66502412711691110 132372191339029698)) (.seq (.w4 83248683546905030 159953122775470646 387665378224836838 127443862468368822) (.w4 39905166356713126 6123414331262310 199364206450507782 35683690076376774)))) (.seq (.seq (.seq (.w4 322499956723089786 199636365884855498 261986762440114406 3319183215372222) (.w4 158717821695372174 94648857964521245 269021811461524138 359059406683310866)) (.seq (.w4 155314772791855090 318983409414244994 30611355357094794 331086970848484550) (.w4 129975015685555662 127731123010077050 199504952611247310 62137316985471262))) (.seq (.seq (.w4 48625921366097922 211293104308238 302943158430401746 8098489587531998) (.w4 128705521999094014 231589415081809266 358988835109539446 109713082111953997)) (.seq (.w4 163047625184971538 66369397487637106 358957645188370126 231587503566038882) (.seq (.w4 313356044540120694 131100851091740194 10063136325048450 302943158439182338) (.w4 127860255317360862 71148695385607754 261985521223273386 3319183215372222)))))) (.seq (.seq (.seq (.seq (.w4 358987267625003918 247489542710041945 347834886564284318 120834015116863170) (.w4 199357695327804894 193027532041951670 83248910962070898 199497007103380919)) (.seq (.w4 140255861609897307 192599353931148122 10073654912946590 36667830470901762) (.w4 199501473572397770 199645196062761378 160519006098335163 353324821278691022))) (.seq (.seq (.w4 263851572795083854 191763892536811885 333908579626193202 198795677509822306) (.w4 105066430079241758 288587108930128114 347842892485824082 287040114202711798)) (.seq (.w4 74101700079462310 358955836936357798 198795677509814514 199504952611245614) (.seq (.w4 43417521605772398 220750751433040578 70675846726646 7820175695225806) (.w4 192603154799597098 261985005859313006 3319183215372222 105061654259903374))))) (.seq (.seq (.seq (.w4 138954041083105694 339821620077727158 131945293201083994 131103058704802506) (.w4 10063136325048450 302943158439182338 127860255317360862 388374168273362198)) (.seq (.w4 36674032468688990 145145906286499170 66501072681904498 378095916127297338) (.w4 88033758062248478 148271151045217042 105070905433985218 130258612235210294))) (.seq (.seq (.w4 43417521605772398 35683690076381890 261986762440114554 390488133666286366) (.w4 357973869875631458 187261070174388510 199354899507774482 297167445315098150)) (.seq (.w4 332783224354608682 70305357083383166 71567089509271598 120834015379662530) (.seq (.w4 165580341629618818 241158571973873538 193164374119884218 357973796861187426) (.w4 129974972593147482 358008053736210810 0 0))))))))
def a6 : List (Nat × Nat) := [(1452,108566127532640755014348594695624009221576288982173903971457063529345085341720),(599,189338453052716583040904643216780061032429697601323054),(2227,11953036272671684529225098916222007989331721847251716972838936),(2052,1739016124809029669047999984718229693654834517501817866786004621688864),(1356,2059923962800825042880321762392084912228653764724004077573),(672,23295470267543297309961494627921321508831696732218),(1878,5760518801989932708999886067179525),(2543,526212179785207062555827435985125390799123857799906064830946582060663262721163269)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 392311815553099709 131945293377634398 10068818719220426 302943158439182338) (.w4 297167453808820446 133357215529534482 161922438281104826 272399511427819538)) (.seq (.w4 120828964237154594 94656924062522846 115201487672641854 130398318957367622) (.w4 193166139127956162 332079224230319470 135324066631068078 231595367695322714))) (.seq (.seq (.w4 131947041252773494 133214121030132426 276761222337043603 247490942870946914) (.w4 287178803007000206 129974972594333470 198795677509812602 71586376781358)) (.seq (.w4 7820175695225806 36671184547550762 90426591560902431 298301780510840978) (.w4 85359406582008510 96056718152636130 347834865057729022 356560529459980026)))) (.seq (.seq (.seq (.w4 129270271670422890 198795677509823322 127731123010080294 8101968448001226) (.w4 297167445315098146 193168093501134378 122487681692142354 107742534161206726)) (.seq (.w4 135745377121012906 133780438249448650 87752514790559498 231595367695191634) (.w4 184862588822687350 352112328774794 302943158430401750 83249267532174890))) (.seq (.seq (.w4 300412615072982979 135743912478311414 351079798741077770 130396485040412050) (.w4 94656842330475882 231587482093692866 313356044540120694 357973655165277730)) (.seq (.w4 322499956717978734 7820175554974922 297171104352638506 193162608645188382) (.seq (.w4 113937813927536535 163049119872781514 332079224160587386 387672293100038574) (.w4 185005495205697974 199501473856687782 4575186328165522 36667830470901762)))))) (.seq (.seq (.seq (.seq (.w4 8098497998823842 3319183215365678 24429410313273722 245698537063256438) (.w4 349664392321244665 157986663386392486 231594994192286390 131947041252773494)) (.seq (.w4 193168291069502154 35401304805910439 13307189847592674 199504952849405458) (.w4 313071876434232490 245201172394218698 130397550117332826 139269878981273538))) (.seq (.seq (.w4 390477443821670098 198795677509823242 131947041432994106 10068818719220426) (.w4 357973655019389514 322499956717978734 7820175554974922 297171104352638506)) (.seq (.w4 42045730523654942 332079224494953017 128008599046000386 130258612299825530) (.w4 127731122647804682 71586371671178 7820175695225806 36671184547550762)))) (.seq (.seq (.seq (.w4 35681855169210302 292245395432219882 106049105861347230 125333895302813146) (.w4 160234413268738614 128986653375928126 193173659902222638 159952255211214190)) (.seq (.w4 129974972593151122 130259613202579834 185011280408417810 4580056779525798) (.w4 8797212161540098 187260782452080650 199360744673714594 257384606355882214))) (.seq (.seq (.w4 374858825331970285 130258612353836622 148239614365073502 318852643991038350) (.w4 35115190939095506 327014371377356982 209351903894769970 127864889550246362)) (.seq (.w4 130259613202579834 187256878458541586 199501473856687782 156014427332843327) (.seq (.w4 208788120936190498 35678024928666506 391359247705247334 30611243440479929) (.w4 163476361773259054 391327323389631834 387665313758649486 392306086307109302))))))) (.seq (.seq (.seq (.seq (.seq (.w4 313356044527539342 353821590487838 209350950557648086 199501108538581014) (.w4 24850300791494230 184999568307847862 357977224109697454 290138185711423094)) (.seq (.w4 198797786164308826 70675886704250 302938562698224590 297167453808820446) (.w4 234937995847336030 122515941542923422 327005631118905750 289431483417306834))) (.seq (.seq (.w4 127865903377881926 185011280621021962 199504952611247246 187261070174388510) (.w4 357973655328064530 128006812421783646 332076243779781302 7820175706489062)) (.seq (.w4 391356176804421886 257201816746010001 125893156179089198 164455712988267602) (.w4 155447096666170570 391325553654960510 388372166846254642 131947045727961402)))) (.seq (.seq (.seq (.w4 43558263443759818 289010821221655234 201190327894607226 24418712600645242) (.w4 375422895926616366 130263470070759802 390485015756607030 58341755750253802)) (.seq (.w4 322499956723091006 7820175554974922 3316399807338026 226799534229728115) (.w4 327007031209174218 165582472000771442 127871950479102518 185152018109377290))) (.seq (.seq (.w4 209350950557912742 199501108538581014 24850300791494230 184999568307847862) (.w4 357977224109697454 290138185711423094 198797786164308826 70675886704250)) (.seq (.w4 302938562698224590 297167453808820446 119278651971436638 68331295561420038) (.seq (.w4 93805584206598762 162061165666048274 38917396701586130 331371482367329254) (.w4 139827765034951758 289009442570703242 24844146169291334 375427384441504438)))))) (.seq (.seq (.seq (.seq (.w4 390476567435349594 392306086307113738 313356044527408266 39899385043162662) (.w4 15974824067661826 64810946975433350 212023248617482 43839746975270098)) (.seq (.w4 7820175695225538 297167453808563754 3318255465343374 289043523167653494) (.w4 393161110950845941 209069376586845818 135604652453991710 265366996266719074))) (.seq (.seq (.w4 11054960216966994 39899217658063758 22729591899620730 353821594025998) (.w4 130263968229950678 134336473208655414 114079586399879262 135753138132029154)) (.seq (.w4 313356164663419982 70676020139554 7820175695225806 36671184547550762) (.w4 393159340450747922 104928879394495630 114074161953181450 35118094426376510)))) (.seq (.seq (.seq (.w4 331370558949360622 135887939899040846 134900982260764422 128008599355465750) (.w4 231595367588498994 388365200233401974 313356044527408266 10062870189643298)) (.seq (.w4 187261070174389442 8098497998823842 257384606113276158 299000949638893345) (.w4 134197307666274698 129690675736422382 52997644030906150 133638571114702274))) (.seq (.seq (.w4 13303594753134318 388365200166955866 185011400674709038 322499956723094670) (.w4 43558263443751954 68057500043518658 68613088337923166 130259613042543718)) (.seq (.w4 111536544838129170 387667289696705594 199354899507777190 199645196062761378) (.seq (.w4 203862196999886374 340941673665633426 167552749752752530 261142694025695710) (.w4 140424804214445606 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2543,359031628527309358681477586958),(1745,33234472848704074197740725287638007813),(2659,5152242131076015195303259109072942),(1828,495205032848701188920381251598),(2555,5151969747693750342528914782552078),(997,3538017818936315270757103403670398704331275226067558502543859735099475617039979559462414831517701)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82553345390743445 385698845799942030 166813393737815394 308433183119052274) (.w4 116745721859345570 254245680834350306 296792009236097746 156434007046296077)) (.seq (.w4 38642171164041458 127870120704017490 82548251546817674 385698845799942030) (.w4 313356044716021090 296784115092624930 30611243440479929 140671897976774550))) (.seq (.seq (.w4 296746083217643650 28082783423761970 290132112560817262 111395798726804714) (.w4 387667289696705594 187393471316297074 332076243560896194 375421186548105922)) (.seq (.w4 13299832570978606 70676074009738 131942514346501070 199501473572397770) (.w4 127725363100852642 390476262735290622 86346407253804403 327013993420231082)))) (.seq (.seq (.seq (.w4 156861253142652354 140387141577150894 128986653277623894 359666108626575662) (.w4 231595453487844914 388365200233401974 4579618573323822 187261070174388510)) (.seq (.w4 116745146120733714 254245680834350266 387669265201834706 199354899507777190) (.w4 199645196062761378 244539225741432358 295487679271865546 114634247043880290))) (.seq (.seq (.w4 110732977925982110 128986039384346341 185005069895011402 110731096985501826) (.w4 128988598878670573 134485641705596155 192611023351779070 297310832668482819)) (.seq (.w4 192886794553596342 116750763980557498 385698845800204190 159499833231873378) (.seq (.w4 276769344113547030 311945731919382218 200908904329318082 261290604266193602) (.w4 209779390708911786 127863953201368650 127731122647794042 10062870176142470)))))) (.seq (.seq (.seq (.seq (.w4 36671957634188398 43699005213573666 313071872139134654 204990377535678398) (.w4 231589251732416158 116747628733599350 68049094722127774 112100521254915166)) (.seq (.w4 257344375479671866 8101968448006922 297167445315098146 359658716864386602) (.w4 160944289516393831 231591510973813294 385696973275598454 136415698275865954))) (.seq (.seq (.w4 272823776874799718 198795677509812346 352112328643718 68896715295491286) (.w4 192611023408925802 199364215122897674 8837365696373154 127864103783960349)) (.seq (.w4 261115082963222906 192892584326529718 359660533457948242 257344375479674706) (.seq (.w4 130252951467665342 127731122647804682 199364215122891914 71586371671590) (.w4 7820175695225806 36671184547550762 359516871368288191 157419667614667122))))) (.seq (.seq (.seq (.w4 96906923117745506 160938426949249002 281233684553601582 209629835385838782) (.w4 129972356901307718 131384512206935586 258192270528516619 128989836109745354)) (.seq (.w4 129972271143395578 116747972325213294 81560782622362810 81701511520258346) (.w4 81600317836823378 261282619877822945 44130374622191822 35395751197876854))) (.seq (.seq (.w4 44263157831371022 73963801634997582 68612452745940214 370783721594096742) (.w4 308708588095245870 129268570648945030 134482476376563919 29737764252621146)) (.seq (.w4 334463377699709510 319834959783989610 81561444045758438 127723215733985838) (.seq (.w4 49329118896919686 187256874347338882 95923406771786898 254245680834350326) (.w4 300091073417652522 140675784863844978 140706373526292334 29212187910935197))))))) (.seq (.seq (.seq (.seq (.seq (.w4 8942970203082334 129972417257473350 131390276052260386 161223479630664239) (.w4 63793436115930922 209634628688217678 258895695869706494 387667504271527534)) (.seq (.w4 167833288278185799 39477756748829338 310397980127467094 140673517006033454) (.w4 118013342634416118 68048660895305018 111678596580444062 204849670157838162))) (.seq (.seq (.w4 129273260906845858 199642215533842030 39903104601889206 370776922468582634) (.w4 387667057765325954 185145820430276114 279586001035499167 131101735824199154)) (.seq (.w4 297736893548528502 257204569787663342 193165413345987742 166149270255110614) (.seq (.w4 135887068123566554 310368157061025330 56788781487030526 223140904902001470) (.w4 130259613202583150 370776939778348562 359803921198515683 69176476353759294))))) (.seq (.seq (.seq (.w4 308151467476060146 96901229193930698 319828646149295022 166149270255116262) (.w4 135887068123566554 133350787063285614 199501473683932642 130259613202585130)) (.seq (.w4 131947049829733906 47465336422076054 42152924465663622 16256087256174230) (.w4 58093450740696690 58055113795764697 297734092976885314 129977536810525022))) (.seq (.seq (.w4 116330514543320255 115197441813187266 133775735208350010 155203009219858738) (.w4 134619545927099725 116611989249920762 198795677509823242 116182222023206899)) (.seq (.w4 198795170823088274 70722772199712755 135744823042312534 198802682535416354) (.seq (.w4 84093606678276083 160234606363087470 125049066047047667 130259612908201970) (.w4 166248343364245010 165827762923310554 124662046543777238 120122403505510337)))))) (.seq (.seq (.seq (.seq (.w4 163049326069092970 113656672806735318 81983012352889462 288727903267526282) (.w4 195275784199802266 71575954583521166 130259612986054002 71606263958153994)) (.seq (.w4 121952592154660253 120122403505513114 164456688066040382 124625230078480914) (.w4 128989857329123642 130394483441344762 310397980241232126 199358618776706238))) (.seq (.seq (.w4 130259613202585130 370776922543035922 96901485832144046 198796669582119294) (.w4 97184158929365770 122101691901610726 129978979714802978 185003317721110050)) (.seq (.w4 133352835422424742 161358526502964623 133214099495260534 116890728452107107) (.seq (.w4 156960897493437546 68894756742570438 113657446935497834 390798887553276342) (.w4 387530069542898333 157558661309991618 390762517800489458 29769915412185774))))) (.seq (.seq (.seq (.w4 129975015537312874 133349987962792714 198793207955529934 199641768844132830) (.w4 257200342682408486 113938994892311230 71574227703501206 88597459587631730)) (.seq (.w4 140109188478210678 390762539275849490 387667504271658606 185286544980646326) (.w4 287319651974581926 308684422570902906 157979044034839214 163049446461214094))) (.seq (.seq (.w4 390762646647148298 319834959776910990 133217505341022182 318846996873414114) (.w4 382322542079189714 27102890880084266 64809800246691414 49330205562307014)) (.seq (.w4 25685809289299278 633458293408222 70383776890886 43700319467144414) (.seq (.w4 187255255080182734 184864336861664402 8092743017505482 388374168058921182) (.w4 129974972593147482 199366568654472210 276796966 0))))))))
def a8 : List (Nat × Nat) := [(2543,29017134549078960731561998),(1114,330766961915541399893323439319523277719768832959430700),(2099,15569026998488056643703730055498778542413571031377758107271174),(970,8113592775754276340741494131752976),(1585,39790169680021344184646921754246654379530749628325133420608476442896721443247649254932485),(1839,210559521380304586449114931138744973331858300014375131886183905732408852617668400926016554112033105182726),(888,77682892835194986027745352),(885,77682892650505619595198536),(1151,691496143593998522694400232566719863275572),(794,1361811423395683266498456322210),(2111,2698497710879278871077269584582310657962131462)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 231595367762043133 3319303382830710 320676833335222527 775376933160178) (.w4 232146794142171138 187255130296878162 112381385206763158 82545970977513486)) (.seq (.w4 358539422494823854 192605319576885686 121643316878579058 123077263675034126) (.w4 269021811449203370 93803651594127702 138701585954179858 130259612987494114))) (.seq (.seq (.w4 120125341333263890 68048936031261039 298301758860240866 83249112852270834) (.w4 192606320470592274 308887268502345070 93803651538163977 134338796829870054)) (.seq (.w4 231588328412352366 157033730480344694 93803651538163977 157278882883766246) (.w4 231588328254410490 157033730480344694 226801325144875297 140109124050030930)))) (.seq (.seq (.seq (.w4 163365942465728274 132087117254300013 29775747743815478 132797552253933842) (.w4 131100962772425918 318844737714324554 232153249512366802 382321223291314214)) (.seq (.w4 774363317339470 40463752386510850 17381880848515938 326029561146311114) (.w4 11057966957789202 36666017814744658 387667495859585402 127443862468368822))) (.seq (.seq (.w4 201331142705872990 184870663186088018 187256882753639562 199645196058436002) (.w4 192603279691419286 330101241411437643 300584100169195870 44263398426477893)) (.seq (.w4 13308740301815810 370776922598479378 319835513897256275 15974621956997890) (.seq (.w4 43839742655266834 370359468823479506 49336326106061254 13303594636739038) (.w4 3313397803456034 185145807736340786 66078297509139602 3175838449731430)))))) (.seq (.seq (.seq (.seq (.w4 297173367980365354 47606490211101530 775522958776198 43288080174350638) (.w4 390476567378329602 201331138408027682 297167303581177034 298400694548502058)) (.seq (.w4 155451477315618738 162767163893551486 154998462457385410 300268218295719702) (.w4 204005249620707478 284646373236774594 136591988217548542 73960477227813138))) (.seq (.seq (.w4 112099503334951762 354176702130359390 209069570123570234 308714572010161762) (.w4 318850351444722374 6688988541158726 44263398585212034 70392643781730)) (.seq (.w4 30470901084653198 16114972869591810 643268330202318 330108826406159434) (.seq (.w4 66640152133837150 36666082239254182 387667495859585402 392311815553096118) (.w4 201331142705872990 185145811838107730 3175838579496082 370776922610016510))))) (.seq (.seq (.seq (.w4 328412632076945255 199356686214177462 3175838579627558 341044153583739134) (.w4 196964612767422206 83249087033575346 155449579197631250 162767163893551486)) (.seq (.w4 187402778519342850 307163354430343787 115336920875867474 162767924098961990) (.w4 356843996188611010 124912506462637930 84655753298906878 163896864845891943))) (.seq (.seq (.w4 83952495332365802 136597678981844842 73678413877807006 68049803367221322) (.w4 307170407002482526 130259613202582122 353821672019474 199501108783809890)) (.seq (.w4 113228142381214362 351600895427939482 124915505390363194 115337414769977222) (.seq (.w4 156716010235957654 196264318238529974 124909405445393562 123923114755299858) (.w4 85359904533448614 191053303285882430 196264318238529974 105069422596294990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134338818304706534 191061931879239534 192605319576885686 85501771603552067) (.w4 71150456240676998 134901755380699454 269833690298781558 296185250503134070)) (.seq (.w4 83819965575008018 198795166271476030 192610963403640438 159674830386008383) (.w4 216529527795453690 192601415576258890 138704356208057683 87479140364127970))) (.seq (.seq (.w4 68048669608970618 349673003939865254 192605147955007806 24987284479740522) (.w4 198795677509815858 387670540985108010 312649809997923774 93840656872969766)) (.seq (.w4 84272448893948313 269868276515279469 192602403238778166 249568582795988122) (.seq (.w4 160231707207208130 191062004890013418 192605319576885686 125333688184182126) (.w4 80575422637739214 134901755380699674 192610963220533110 227895009696353434))))) (.seq (.seq (.seq (.w4 115055067911491066 160797663693966246 191056210777804690 192610636730796378) (.w4 373071607607531026 167411398063886813 391465561120639314 73678413872172842)) (.seq (.w4 355161439306451018 130259613202588186 295384514032768530 157560628400431821) (.w4 354312985841438466 25407036153209034 128987095830563434 40184528133361202))) (.seq (.seq (.w4 353821577511206 383721833715926370 48765559331685358 199360719082431158) (.w4 26013081635460302 123925841982202389 307865332475169630 307901483250027862)) (.seq (.w4 164176643266521373 63685725709075270 88040694360512302 162767924098959678) (.seq (.w4 354312985786388226 273912281378789814 211179816167344390 133349953747751482) (.w4 307165940116424530 157558304793627798 135183238948786674 217901698770997814)))))) (.seq (.seq (.seq (.seq (.w4 90714087002703830 113370985598093846 134760266246590166 211708480429166374) (.w4 121812451677114062 113367717152885182 136484343429140206 136447681794871153)) (.seq (.w4 122523930194153206 74663486059252974 355161439306451322 231595367635423682) (.w4 40184442203475574 16819609475024690 312649801407726970 383724719998964942))) (.seq (.seq (.w4 122656468563559803 160515175271962842 80575418558781314 159389932323147098) (.w4 159670921968423382 40183239510133222 89198260953088010 355997579277442909)) (.seq (.w4 234824646226414798 133777444584228690 83811865194336010 135745424369978714) (.seq (.w4 353070149732838 196264322533492066 324613179614857703 122514086063180166) (.w4 198795677509815722 133357525633764699 135322765321902362 135745424369979122))))) (.seq (.seq (.seq (.w4 198797794898677302 133350446439699810 348541438799714834 358676470806154154) (.w4 324614772937526134 68893111591700634 85359904550094734 231595367653908034)) (.seq (.w4 71148678211505782 269867284615170375 159387763313287078 71145349575414214) (.w4 36666022072356186 185286544980645414 55521319446716834 6545772825085046))) (.seq (.seq (.w4 192610963088015378 358212293211262106 65946364676474842 84242212440182478) (.w4 113510773811780022 196299678704275846 223846718407511109 218076807835490834)) (.seq (.w4 196270232311629338 138701628857714930 156716010214330742 64811307937366202) (.seq (.w4 192610963087753226 300828393699311803 304065501959883538 84099937355500458) (.w4 127020365833768674 353609251140081262 204392338767287650 283478954))))))))
def a9 : List (Nat × Nat) := [(2111,2914878327860538613774),(78,11784438665082994299238174858617046075197798678533),(340,1427411044360878125009881574193776746219896837),(2631,12153915810617415899399269997061052380304061248178517679734800),(473,3579024170408034426909),(986,4549901954193866848144032566197966584137580560),(806,8744815149559023468588),(2512,71450690505289907597730895074739716112),(184,27356086873603010775587451986228238037101991598736135102333819146802554551930456264278021),(2187,2843689415956694503239929440626218977048477820),(501,120899998345309200615325835),(350,15039167867140550727768616212616739635086056185326407313490500092602209898551558929344496943413460997),(593,5585610349230765164909236946413205132667822083415758672639727783795309415857163468810),(46,13340799937705751244014392112783464531101533782517144114869011839543777559356351243233706234341814545972155514890),(1471,11872446238195399209425672056717518738165999767948899612799031052974817295),(2162,108566127532640755014348594695349977664576744685010713065322760463159597989912)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 341645138791305685 70867637020728742 135602071407728375 284923988201901834) (.w4 135323177526306722 81422948594421490 353609259603134794 112523176139622838)) (.seq (.w4 85359535197981762 349108864018745246 6554964380034810 25967572166972786) (.w4 35118004464066870 221600635201717230 310537781319376934 40180868610065854))) (.seq (.seq (.w4 633320845280810 48767010786443274 390477280572015970 198795677509817894) (.w4 202034825782952030 185005069885314650 376408131529675922 302939477652737674)) (.seq (.w4 13311523322921050 127871980668911922 55803643612337698 66791669964277294) (.w4 135604506492470134 284929837877366538 134619537329170338 129975213117738730)))) (.seq (.seq (.seq (.w4 70871983528154466 122515099691591378 134939134656317326 40614497094403637) (.w4 114076429663670738 159389932323146742 228494062160515542 193168080528286146)) (.seq (.w4 222548127481007690 160093864582908358 70867203175291230 102107296296675026) (.w4 351071741433154626 57632509456521654 237357693296253522 28501066092320562))) (.seq (.seq (.w4 637255051313898 327575981250118762 383723878032278374 390477280401886794) (.w4 127015684293727762 184858779189057134 187397680371668110 66649059955648970)) (.seq (.w4 387667504088818082 392314817623949690 48347353967562290 154601073965566807) (.seq (.w4 107745441885524362 129982780871479702 130259613166802274 155984282002855442) (.w4 192604005340489634 291225801450006214 135464099657878442 69324308115461474)))))) (.seq (.seq (.seq (.seq (.w4 356984781839730650 349245955142650790 351071741387679442 105208119923415478) (.w4 135463962306742234 349673003678110026 74348709087877558 113654462139796306)) (.seq (.w4 152773749877836790 148271151044825118 128990037913314894 391893743338062510) (.w4 633810491081354 129974972779012730 187397680560150050 130259613166802274))) (.seq (.seq (.w4 158506089230571026 158265741756934454 252982466584323850 73679444637321254) (.w4 356982715893879178 70723794166680566 349673003939858774 134057257413579158)) (.seq (.w4 35407188695650694 193032123335770570 390477280400053602 3313397738969526) (.seq (.w4 130967719807356442 3175838467171294 10766824094635562 199358554598482174) (.w4 49718634879061670 35125305746460330 232152948838040974 64669183026593798))))) (.seq (.seq (.seq (.w4 65947262514298882 202034817438385170 97188631103604390 135183165863168318) (.w4 3313689828200978 383731574676066882 130259612844239306 48349394013327014)) (.seq (.w4 3175838467171294 10766824094635562 199358554598482174 197114571455507135) (.w4 113797965507401142 384992409573461498 307868278993391246 157558583966239174))) (.seq (.seq (.w4 164033668145812034 130259613198919510 376402500840920594 48347353876993826) (.w4 387663445642645130 127871980402180474 297167303581177378 386089826235913770)) (.seq (.w4 69175879394856194 221874903171663766 155447014855347706 135182616178528826) (.seq (.w4 152176669147992630 24559428434853938 310537287403119906 208373561858261998) (.w4 130259613205203798 2888994722354706 130967719979193546 3175838467171294))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10766824094635562 199358554598482174 354274559679991462 274759571078058062) (.w4 116608832448957274 105345482855361174 164456765375843046 354311632914419458)) (.seq (.w4 354306680763361111 344989128297877886 193868026244213550 193203282048393810) (.w4 157841927507612041 70300744432555378 349101416545979458 349251946821527290))) (.seq (.seq (.w4 290978676526355810 39478078936125010 208647250061500218 285776178349146930) (.w4 65092452311309142 71169782121414 327575981001736210 129549904125036210)) (.seq (.w4 376403888050473814 187393999713013386 3166922335130826 201612613387747410) (.w4 392305849998970394 198795677655177654 128006829666145834 13300811609607730)))) (.seq (.seq (.seq (.w4 68050314672122635 351074692112257614 28781169955808990 128001752860005630) (.w4 130394576830959202 131388231507018935 47678893858686842 47641059337766777)) (.seq (.w4 11611498039807694 34281494830323590 13299935629615810 132787586765915154) (.w4 11054341999495034 39478078822354638 129980186761568282 3453701346241370))) (.seq (.seq (.w4 48063817252012882 40041883505329810 43286331833516038 12184094432236746) (.w4 71625056256226 56656569672466718 28366117958778902 13308520964489226)) (.seq (.w4 132787586779024946 28782021231183738 315750325683946414 225960533985010694) (.seq (.w4 390480127963374438 59181133940067938 776124265465074 10203474385502510) (.w4 12184094262108866 36662358391586818 352709386114250 127860414314643750)))))) (.seq (.seq (.seq (.seq (.w4 61713983835775847 39478078873740138 363984355533721198 11894201387394430) (.w4 66358677121606506 257058845736764334 202733647205437126 335736792693413502)) (.seq (.w4 28368905567150786 51863686509560946 41167036084585674 352215238771638) (.w4 70383777284102 10485267162005798 187256947275137310 36666017813566590))) (.seq (.seq (.w4 34273532292956538 185984952715804898 338967252450738994 213146928272966582) (.w4 187822023023592710 13300811607641654 133067537937534562 10070626723996519)) (.seq (.w4 185572091465105562 19531228606305446 12747027309729337 33988118470788246) (.seq (.w4 231871692023759810 9922287306999498 22730751730325546 70538404898166) (.w4 12596376722669582 189231386735739230 285346131955877526 127860603054790702))))) (.seq (.seq (.seq (.w4 30614357598342766 318852077990912418 34269821199384674 217827566453336842) (.w4 131249096307712649 285346136016493282 129560688552641458 61539278193230798)) (.seq (.w4 17951346581120262 52004419705443494 336996291720183826 309561548412616710) (.w4 187679185415771334 225960684331930858 128010476252373410 387661817583308338))) (.seq (.seq (.w4 133067400474067918 333477485144089447 7961969794427702 217826853595588890) (.w4 309563334849659433 217791639039705890 185562926318290018 129974972491044006)) (.seq (.w4 302937686382422874 36662521710192922 61150731880475402 309553323501749346) (.seq (.w4 211108385194274 129974972485402970 128423466061104078 185430894438850966) (.w4 61046747562581918 0 0 0))))))))
def a10 : List (Nat × Nat) := [(343,3911065563734806355997),(1106,318540521079567525308468101946610211684392),(962,175120142963177436021652602028731571885517956997906448),(961,788668130358450669671602845544174249711014455095902474718214795493392),(1119,599233709218270753882345373740),(1372,6021737522678573171690413288061914142217429002),(2754,355820108381413405),(2487,191584781270028112528725666491574413794879030929457204),(82,3501606294318291496842792800465278982049488922),(301,101553901283135817486237712),(338,10602369870945037538769095514178308012619114662884324672215032783154970653),(471,10491908234398664324662692568632443973327650578714583229567270530452906016),(24,18610733582401712626232531866194411525),(138,1003647878779428236851605878706243480227766276),(1605,428768743834982778877360821910272058015750),(421,144821978854153635770097571592720895090253775755432168326374350877),(2265,1393949034702366126039663118490976044884140048),(1547,3189182169862223357628687439496346227976552459),(446,11418985178639416840937732087625307743884081758212),(434,214770315949078159519317265716079319066556880759341060),(433,20781385296763966532693262228284911805280755539791970452121554433657985795219087462084484901422301188)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15552138912667693 216103618144969990 25826551075110930 202883373764379106) (.w4 322218486220526850 285347124118104886 225964377746775794 129974977113694626)) (.seq (.w4 387673328073901074 3448311162277474 52004226438432507 17944049406122426) (.w4 189231837713208474 200208322127140106 33426410078012334 45253607234273626))) (.seq (.seq (.w4 187960647571801762 127864069359339258 129560688530883602 318876069475189710) (.w4 368100152952558801 10063050392535054 5426288583872054 33154040140857346)) (.seq (.w4 9500083435148530 225959713526580986 36666017813569954 129560688882155898) (.w4 339570106670580686 28923007826593265 33154100282852214 188659142176743478)))) (.seq (.seq (.seq (.w4 9648113644016890 189362950100549914 43419162338333906 44263398291997626) (.w4 10063587300541574 492604833857690 12596398197374982 200068684418318686)) (.seq (.w4 339535253188449410 13300811609607730 34273532292967258 187964645950161122) (.w4 188940371311432922 33574397421231290 70375191675166 198520572046410078))) (.seq (.seq (.w4 13300811607643662 7952714037275482 200164918411728094 41026238603138306) (.w4 33575136151666702 387667147778492286 322185355731206370 322263656379389186)) (.seq (.w4 389495008436886217 258757080349475090 45671163993195862 774225846666378) (.seq (.w4 12596398197506062 127869841812816222 128012043578049486 351316349494034810) (.w4 336262085424650950 104781231459338134 232855068746388070 389633817638408074)))))) (.seq (.seq (.seq (.seq (.w4 122514232352777986 349562966878128014 242290115645214949 192323763057666098) (.w4 165166109319304534 63268817757736474 132930627596135242 303222949536115527)) (.seq (.w4 11892410280517266 39478065953836626 60878501031127878 70843357791686) (.w4 12315318394880018 131665703843725598 309561548411961350 132926950862689478))) (.seq (.seq (.w4 127868514384551854 167974146233142894 3457313538384742 128002805440780566) (.w4 13311523168911586 128994310263899154 16650612296320094 29769897969394070)) (.seq (.w4 129271319428268754 33145609392129111 275354087857652530 216102763420516794) (.seq (.w4 25826246089311926 70400967901666 202457064088479082 309561548389810182) (.w4 129976823780152518 370216858809346906 387671683096448566 3449187316073422))))) (.seq (.seq (.seq (.w4 71225610245359 188518460801360826 18371918047019518 67494923859989158) (.w4 13300811607778150 7952714277661530 338976773334335586 187542257564587266)) (.seq (.w4 10204715908146542 70375197967566 318842074841547974 387661817583304802) (.w4 258720419298739150 70534126568038 2051927126638874 127863914725703758))) (.seq (.seq (.w4 34281409265598842 42679892281721058 341499809820902722 302241652741840022) (.w4 39900385783906918 4574133737161502 12314532378771526 326723103577678558)) (.seq (.w4 198657023036954162 127863914619929738 387673328073901074 198690029695992782) (.seq (.w4 338976602574234017 492953038300250 187533946664714242 7952074000635406) (.w4 28790538057979407 211600254740538454 36666082240300222 211639742808002146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 364023971339771757 334051846793003518 42996889739658446 2040837474026610) (.w4 492604831891534 220591668396034 10349336014690582 336996222966759726)) (.seq (.w4 337147951549584650 187819922903212634 36666017813566990 34281409265598842) (.w4 234509903510569186 296435493659550726 127156726607053114 11084479687103622))) (.seq (.seq (.w4 11620070646421565 59743400965244010 129980856621930806 225965812379626330) (.w4 44684725962871930 212328199029334 189504349064462626 187393222207543206)) (.seq (.w4 187251600085812366 43143197782774910 70688719700110 198654867060752670) (.w4 13311523144409958 130394585628509202 47643692163826879 11620912516236386)))) (.seq (.seq (.seq (.w4 3879504611450798 202739509809054910 246229790208890494 28368905567151430) (.w4 44545143851910258 41026294307817106 41167036106342542 211116981289494)) (.seq (.w4 10344207542059030 10063050402365730 187256947275143446 184442111511434378) (.w4 127869738537653774 390476567350414958 318876206938663690 21471643450418789))) (.seq (.seq (.w4 34273545095030142 40041398135885490 12184094408250634 337736048265986274) (.w4 11470983797867437 313070897495745246 43277999901843258 10203470053441882)) (.seq (.w4 289292871814283550 184442111513662670 36666082237943350 34273532292956538) (.seq (.w4 53381657826623714 362758738234904238 9929588595163686 28078346570243258) (.w4 314055707417444638 200205135408858042 187538482288204022 36666017869403354)))))) (.seq (.seq (.seq (.seq (.w4 34281409265598842 41307704817680610 54014975497668094 28791165296386357) (.w4 17944379816221998 51862883417134246 308013121348929070 59330573316065106)) (.seq (.w4 281265728255500206 12315752192999442 187110497524720258 389215633812952290) (.w4 51865730980324294 7958563944203822 128012043912676302 228207097975210362))) (.seq (.seq (.w4 327955116047411978 285345650877204322 62276650002481706 12320321994687266) (.w4 199782592373662626 302944339596871106 36666017813571866 34281409265598842)) (.seq (.w4 228207097979273442 25270236840494531 51867496143066322 51897101340580182) (.seq (.w4 313070897496925617 289577671199629114 12597038184989914 13300811609604394) (.w4 340771006370087886 334190394053035522 40890298590626746 128006477467686150))))) (.seq (.seq (.seq (.w4 7952713928999954 42573225557164578 51863081227456122 227468214632251406) (.w4 341358909264298862 370219208038350906 36666082238071946 1197314839216506)) (.seq (.w4 42573225637380238 51863081227456122 302339347256508430 11612502970671326) (.w4 313079126536689210 12175113482478970 10063041802600454 187260056921381142))) (.seq (.seq (.w4 4433267562189950 127861590987703482 387661817583308398 21040840779563982) (.w4 339529205729789078 40048433567139267 42291617398465542 289292871613219106)) (.seq (.w4 36666017866257610 3589048979751290 3625573336809486 301530070985943109) (.seq (.w4 198091938324092166 33576235718877786 302943544872216858 387661817583308342) (.w4 186221518 0 0 0))))))))
def a11 : List (Nat × Nat) := [(446,387935856766041727697559697625944567103492),(2289,222855202075894490949511856132),(1173,554663031879371202780969304136),(1956,435611942919066807519835816871912968290320),(303,101553901350691461298487368),(2265,4421842615137111274193061742370845),(2412,10709392068149207676377259439284253),(368,2292149992672428747509803585363997),(25,2292100473861673231243348113858565),(1420,1998616658094628016923611282416804797457020712485595987972)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 41025564126025265 67071774810375318 324717157347952066 74300789555878) (.w4 184718359377946850 185985469193431267 327294750859527086 10632666135856654)) (.seq (.w4 187538435181322882 310265579348759810 12175113501485270 131382399016177206) (.w4 184729161190938902 339529205727822998 287741761376689978 19221905205430130))) (.seq (.seq (.w4 51862170694385766 133218350576534546 241303131881941178 200199672211117682) (.w4 258751647236555034 47790670499747026 70534109791006 287747194736156506)) (.seq (.w4 129974972593154274 51863811133221722 13300738481527062 19216304647111698) (.w4 41036808346338454 368390738768625678 67061522740876418 318887795025446338)))) (.seq (.seq (.seq (.w4 39899209142442305 25266259663585410 40046277427232795 367958294301704222) (.w4 81602407376158 36666017813561370 184729784317444474 2745152087982302)) (.seq (.w4 35121898569171002 235524352127992078 41278457171086898 338268662864741938) (.w4 235536073260340446 127863914674722050 45528816025665914 259066416729201551))) (.seq (.seq (.w4 42549780554656561 262827608591142522 262866350160020794 354170715172573569) (.w4 366702333268564686 311382738819918007 289146073945152706 22730025955304006)) (.seq (.w4 5559442200134086 12455274162356234 202320441001312614 186979445174370370) (.seq (.w4 13300811607641690 7816567920208650 310261901770724618 211740768853886098) (.w4 345020149653907714 13300811611832346 148272727327839358 104650239107345006)))))) (.seq (.seq (.seq (.seq (.w4 370780272837464294 126738135137325290 64535711635319562 373728484081346782) (.w4 184577621971641934 363882559323444354 131952586008504618 361876905507884562)) (.seq (.w4 132368214212026034 71998012441298370 148271589086925954 366703442330718442) (.w4 192188870954651302 196686633786086746 382183964944836710 222017423300530407))) (.seq (.seq (.w4 80576715651750910 138426823989332998 127868445777929958 241164791111290534) (.w4 184755335070165290 137575518474676569 71998540609687758 633707590362943)) (.seq (.w4 33997679240090866 33012581082661138 55248047895551170 70534109791342) (.w4 353463248132833810 25545866390606978 36666082237943350 7816563816989050)))) (.seq (.seq (.seq (.w4 198938132945900806 378658857613989438 241157554037794998 133359875215665450) (.w4 108723234009945355 235496698243521222 316870521644320554 250587094620775126)) (.seq (.w4 124063272334992622 109716384935643046 153760402673961974 252135911291553606) (.w4 133354553518786802 7816563816989050 378658857612416182 241157554037794998))) (.seq (.seq (.w4 71998330292742442 239330808878962030 233980689470130886 62136630015763870) (.w4 43558254793786638 302102594678237218 382177183146644794 204147004715895710)) (.seq (.w4 198941680536326402 65518993982428698 80295407949783694 152495135598126670) (.seq (.w4 241158026700193842 205268789153868074 114358175237741290 68048669484977030) (.w4 130966856826031038 345020119588870650 191336676634462022 193028893608449490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104647821268291710 142222509929206014 152495135416981162 370780272837460018) (.w4 34129101065853435 276206896667763426 198938137238113930 36949425687696922)) (.seq (.w4 80292904107842170 153907870414088550 198796377471261178 363881446921277678) (.w4 142224730659164286 40154335716645574 34973787731722250 149676326793191526))) (.seq (.seq (.w4 274513163424304722 369231636413489086 68048660895041718 293800130853145530) (.w4 372323222385920234 153907870414088550 191336955705629178 243411488505402834)) (.seq (.w4 204151389981447534 152495135416978334 153063333902352434 238524356744783974) (.w4 212577599431849 39900299922702338 2182511540118714 147144980474299286)))) (.seq (.seq (.seq (.w4 219904565523845158 73687343209324678 347835925906524054 196545741820470510) (.w4 199079248388625878 204145617585119626 107741825192496030 71991896416000710)) (.seq (.w4 152495135416985166 382177183305760818 222024934134489742 352872375197914) (.w4 313783900701000918 370783442492526218 127866079280828670 238479912678654330))) (.seq (.seq (.w4 363876829971816842 4548880517764410 2040820576749354 7814836994900046) (.w4 128996390151168783 243414550675656742 370780272596031146 153203285254148350)) (.seq (.w4 363876829971813906 221072908510236798 138135058178969637 343473085299100110) (.seq (.w4 65798132425232658 68331420204207822 348124328700479374 45535353156603530) (.w4 196545741505627246 148554309733389782 153195949573089902 133067533729732114)))))) (.seq (.seq (.seq (.seq (.w4 35406793637301238 153062113973309526 36943996861752910 186553654879003018) (.w4 363876829971813962 153730618340350586 138135801386829390 99294887570902546)) (.seq (.w4 95914967315454194 105766299179617346 59887798086477038 345168266114568394) (.w4 71689506595898 192323775937586362 199079248398062942 382177183146645022))) (.seq (.seq (.w4 198796377471260330 345021854800088778 36950868527751950 200345649668235918) (.w4 1763872388486326 153063333902355446 77627433563301990 238064722259155186)) (.seq (.w4 313778845352528646 192323616885908538 193021519108445534 382177183305765118) (.seq (.w4 126773881927705230 153758547258313241 99294913008970474 75375810935069250) (.w4 74664027263797838 106188511645207378 191343239330466758 196686513523201490))))) (.seq (.seq (.seq (.w4 382177183109420398 133214099512301226 149675536629173810 126734110418215010) (.w4 80576427713047386 345029268019029178 36950868527751950 186553654879003018)) (.seq (.w4 363876829971813962 276624022708920974 34273575176706214 390480029059973406) (.w4 133077390635634518 198937110912506566 382177183152017666 345018191192854070))) (.seq (.seq (.w4 36950868527751950 200345649668235918 1763872388486326 50885867666778214) (.w4 77049567838726 35680855569803298 186694353719861662 216631732716377270)) (.seq (.w4 314905788814524702 130957652443472962 7811336597212726 199079248496886774) (.seq (.w4 246898706666427578 218926249395429974 5418700429002470 315614849307705346) (.w4 35686193981236290 7820566670938390 36950868634435962 7279069829894))))))))
def a12 : List (Nat × Nat) := [(136,2292100473861673231243348113858570),(2412,2292100473861673231243348113858576),(2265,539764829375622390839576354845),(1673,10465951156097715739704489058336772),(1840,83418980899179111811031044),(2764,1764723157614057381512445811744779),(926,101553310987325458780586000),(1867,713252778354554808996646234317400662294542),(1123,70730204002566951529938988),(2605,128656350462030),(1328,18777515881142008725222117729863180299),(1791,633902376772990514015811928206),(2243,21103198353581392039259667637045649416),(361,1177051619486698953743143172125740662638209585658871283723),(2320,314474552267985766910232076299),(1694,1471317701913816618754937179108798909620090192239177850888)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 186693971469474425 302099132826064406 191202982570299630 153868538330163822) (.w4 273110392733379106 352872641138890 315605147025083370 192464384690955934)) (.seq (.w4 302099089864725974 382177183146644794 153055212084732558 241160964252961814) (.w4 152495135416985898 330917355292131378 307450623583917346 145452260809704302))) (.seq (.seq (.w4 345025634529775702 381751525999052038 199079248388624662 73679268640268682) (.w4 196545741806045070 68611946022375602 273105092944792510 204144397816108502)) (.seq (.w4 311252618619848706 238484065723549914 198796377719118534 65559589841080558) (.w4 307444082121709533 361801639989450 31175133989240834 109991039525658578)))) (.seq (.seq (.seq (.w4 150380005715287054 108863640625290246 143906283359378118 311252618619853434) (.w4 191342766637648962 68611945868760530 273105092944792510 204144397816108502)) (.seq (.w4 1763872386650370 129696159364261990 192037499046006354 87756727311111514) (.w4 32159484739784862 148559523739538778 227330921681332846 326308214161608274))) (.seq (.seq (.w4 39900308456931342 147144525467817298 311252618619857246 152495135416979450) (.w4 58663453052567602 7529758422532389 149683220218314902 252698230051641626)) (.seq (.w4 147144525289686658 79879054100987962 302100447000992246 382177183146644794) (.seq (.w4 143907404143070110 198796377719118534 127871112810402030 122515353114577274) (.w4 153800388849107342 381330662274046453 65517993436718670 332635130443926594)))))) (.seq (.seq (.seq (.seq (.w4 191340949925069038 193027300273755602 143907404143070110 153204071390714490) (.w4 363876829971813906 381334167003766355 193032569918919994 110411817448835998)) (.seq (.w4 370780272819898590 118151954225474135 252414972509357998 204150256046123606) (.w4 72139278098041878 32160803287894227 92538500205582914 128990346990000086))) (.seq (.seq (.w4 97186174440646666 381761808226782378 85359711314968978 200345941627835730) (.w4 193027300273755718 204151389981446398 1763872386650370 238484065746233446)) (.seq (.w4 150379120992521834 79490995123192854 79877821453903437 95638478778735930) (.w4 151228699816560526 273105058294864994 192464384581768510 108865118117238126)))) (.seq (.seq (.seq (.w4 143906283359378118 152495135416982138 382177183305760818 355720548676379278) (.w4 371769446540707810 374434718437019734 264799991710155790 132930593165611210)) (.seq (.w4 336859175081281682 120971127898450114 196545741569985430 153055212079879638) (.w4 153194957346901706 363876829971813906 79596548341043326 238484065876512714))) (.seq (.seq (.w4 219165862489561798 214554754153909842 34128843192076258 147150731408255326) (.w4 133352625298549070 126459254176943062 78885438908468290 108868781759334614)) (.seq (.w4 243409551519191034 382177183144944010 198796377471263374 370780272500216046) (.seq (.w4 150350101170295038 368532677551008602 382177183287676922 110270156569780878) (.w4 104641610743221302 238484374961066238 1763872386650370 138180344508786790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 372886447371784277 110271732765364054 243408774261574710 311252618619856446) (.w4 154040499009686430 152495135416982138 370780272837460018 342320342903097602)) (.seq (.w4 39910779624033850 314628359697010314 8515165685875566 151226870223540402) (.w4 88315460565928730 368529550941687378 381760966343204602 196543272243630358))) (.seq (.seq (.w4 108725544748915462 154047693071387858 311252618619853434 152495135416978334) (.w4 153063333902352434 348402409707645030 362332325483577566 372895625633278566)) (.seq (.w4 237786137992701478 77478905867078630 344459394580416398 148551612489339162) (.w4 198800921805132034 191337269158683278 370780272676640210 221419908564713522)))) (.seq (.seq (.seq (.w4 241162561958520722 123922629186627882 290875202158404846 55670638305808341) (.w4 315605151224627342 200768141306176214 363876830007863686 290803507486196430)) (.seq (.w4 241156879747589694 191342766696245546 252135712858936786 227646957015606794) (.w4 4997879799683030 313783861793062926 241441288231002506 191203257717434770))) (.seq (.seq (.w4 370780272596029046 196545741806046858 290873857976763086 143064203247823041) (.w4 293657692459962286 43699005171369518 200349034113344266 25271254847788618)) (.seq (.w4 363876830007863918 332637050516213998 261815789519705406 146019613215235290) (.seq (.w4 261881935105565550 261842829400018997 257909275218874030 152494903694794414) (.w4 237779257291114502 186832320866494030 315609940299290138 494279914095238)))))) (.seq (.seq (.seq (.seq (.w4 290843041557316826 119982705635302086 276379240857806062 215121007009008005) (.w4 148130662613591610 192040239220720318 117069721255482714 147986025236333113)) (.seq (.w4 279293608054165162 148130516814338942 302096306676110806 493223600788794) (.w4 130965254785664218 119990024138853854 228068972148071587 68331639155924130))) (.seq (.seq (.w4 128145535551605830 117033166764181366 196684705279450798 133070213812267110) (.w4 108300690918935542 191201097264600650 67625696742539406 295628669960519690)) (.seq (.w4 130967548230574154 67665545626854638 78613529088298925 110553190554601550) (.seq (.w4 126874908131787166 214695161016815162 152500173454124078 200765332213671502) (.w4 5002015831037502 352301175603214 241162708167886038 357582679933528362))))) (.seq (.seq (.seq (.w4 111259549497362829 148130662842698458 357547525526586046 213858144899374202) (.w4 192323638498494338 104359053223204302 345021240722001114 191342766675135390)) (.seq (.w4 290845335002224082 149252357972461443 18656013147115454 146582520227500198) (.w4 223001567606542526 237779257373039278 315609652631243766 313775559580910526))) (.seq (.seq (.w4 130967548230574290 214982511562794222 277431822354681422 141797402650280310) (.w4 271837940082346346 302103548046153042 191203193246654674 97885897748683039)) (.seq (.w4 80716194513887018 207801416336610966 126033429697472310 99860152284549130) (.seq (.w4 69737957468343118 68893111605987406 110552679493207958 1765079265383766) (.w4 99890723905022054 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1795,4772795067980574196530769236275838005530689568),(2709,163212623523348998819872784),(1083,16107462768),(1087,5152244599400307384465180062335041),(2066,1332099955684529314301090070593),(2540,2676388908698380553840172273405687309873315854),(480,1332099955684529314301828423824),(1607,39098202044348806483406254395300946210686440570924),(709,996847092904854818135558446540083630128786643239582546887360930741617046881370120)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108300690787732245 43699005171373642 241162562122097366 191342766696245546) (.w4 345018706493248978 128849107127046382 141057196138366850 147567167183201038)) (.seq (.w4 146582455909554934 302099132814399050 191203193246654674 98625727207771754) (.w4 118861276699103193 256357245682125778 126033403903151166 363876830008644950))) (.seq (.seq (.w4 241156991464318542 191201097264736554 313775563876008078 13167421714697866) (.w4 123078182843256766 126876969690663902 85790788537747366 271837940040010110)) (.seq (.w4 345021240680319730 5002015831034782 295628669960650766 98625791777381062) (.w4 185708796098445429 314200512434211894 150804859690353170 240316066834482482)))) (.seq (.seq (.seq (.w4 129833380378906166 128986674752329694 237779257275125998 104642297905744886) (.w4 186693971469470726 302099132826064406 50313804852303162 47078023442662958)) (.seq (.w4 313775559580911410 370780272769442002 196545741806046858 149923657886535246) (.w4 137716187448812974 141797651653138714 152071458478557002 110551382423965766))) (.seq (.seq (.w4 104641610508995638 128012060975107790 254109241750947842 4016690202745222) (.w4 319128064124587542 223002585472110250 363882778583311718 107174782182033610)) (.seq (.w4 315609940298111590 352872417396070 68330114448295126 377248939989470278) (.seq (.w4 110973620639438190 200768579230829622 345024066767102346 133351963625193614) (.w4 43699005259719726 290843041387061974 191342766675136750 71470775028356562)))))) (.seq (.seq (.seq (.seq (.w4 97888904146394641 13162827205647394 192044594428321262 214698949154116954) (.w4 200345649668232778 43699005171377742 370780272773898966 13163281518136970)) (.seq (.w4 269587132286836270 193032978003331462 122656309620049998 69175583038441366) (.w4 214698949156211794 200345649668232778 43699005171377742 107738544078398166))) (.seq (.seq (.w4 370780272599436190 144330170751163887 259458538686054514 128143663094498722) (.w4 99863193184833230 492733732423554 302102594678228186 295625221246752318)) (.seq (.w4 191342766696243274 370780272676640210 374827992807313646 345026828575512082) (.w4 290873857994326066 133350808458170609 370781771781046322 20759335749460307)))) (.seq (.seq (.seq (.w4 40047707439703230 15279176816335278 69315525990097174 149401002212141478) (.w4 132084394226814282 68893111852932730 110973676645058746 141937963990453326)) (.seq (.w4 12033470070856726 152494907760378234 107741803769301146 249323820318788522) (.w4 206257079346207206 191195002702337718 148271593470367270 143774659716655726))) (.seq (.seq (.w4 112840209375363122 272961580641485389 128708399535823822 141934837530139599) (.w4 1766861637879878 364626963318253670 141936787466817705 149395801043573290)) (.seq (.w4 185562926317113538 290282732854651002 363876829963692330 192179847250094203) (.seq (.w4 335353355018245470 345585569484181745 34977872347864714 185005082970751946) (.w4 382177174497991366 123219599141568562 290272188677033290 207810434790172970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 191194152437750606 363876830175107782 112944370694819246 69324339262953531) (.w4 185288795625432746 68893128775245230 68331433001814094 378098983007882922)) (.seq (.w4 141936207351324594 193026119188687626 105485666038646938 290837225979714150) (.w4 195280384233511622 196405407926916834 152354423733816158 370781771798089846))) (.seq (.seq (.w4 112812201556381686 39901047251178643 229051686128912150 150101197865813010) (.w4 345583739738591474 349813934605671178 74106445980045134 74804373864253374)) (.seq (.w4 252986697070611534 141936207351327226 105485666024756590 249323820145773558) (.w4 204568233791002030 152354165953074638 290282732854644334 363876829963692330)))) (.seq (.seq (.seq (.w4 35407236106324075 112947488850118762 133071948951784778 370781771584053322) (.w4 128715537740533750 370925402779520134 152634137724257306 125751396199371002)) (.seq (.w4 1766771540037086 241156892590286950 370467574528679994 382177174516730650) (.w4 363876830175109178 285489699786888339 356282606456999874 65940180043500886))) (.seq (.seq (.w4 69174874380635854 370917024360630166 152496428237655174 237779768381081754) (.w4 195280384233513034 196405407926916834 199642215526239070 290282732854644970)) (.seq (.w4 363876829963692330 85923627614637191 192040780571417554 148274303509140826) (.seq (.w4 1770533966129774 33426168515897446 258605137024975358 274519803583205526) (.w4 34131239894320978 68894902593851642 127723877155800982 110841468954546346)))))) (.seq (.seq (.seq (.seq (.w4 79034860957142086 299280457347832390 196686479089667638 79167201759138030) (.w4 105064415660542902 195280384233511622 102392516595881702 148271593470367034)) (.seq (.w4 1770533966129774 237784862471694438 370781771787600570 112845157060251886) (.w4 319970642001463717 34841803349893922 356285445201658226 243835882764308678))) (.seq (.seq (.w4 69174874343148366 110834158725171110 366558805330045266 151649078373976314) (.w4 24559432618938490 192323642793591446 105063822935918746 206256748797172422)) (.seq (.w4 1762343376066230 302098716213979238 85885678380455226 250585685831519318) (.seq (.w4 20481790715301034 363882645394361938 370780272598915686 222440128333977106) (.w4 69177103433935470 250590380230773466 192040789020445866 105063823193609562))))) (.seq (.seq (.seq (.w4 39308167029791430 314341868231394330 124909149089238982 299282179630108366) (.w4 110560835763248086 105063823193604146 198797996921789126 20620011590420679)) (.seq (.w4 306181224318307946 132231359490105406 55389176053305614 2191131253343738) (.w4 192323642793591790 72273354212842182 204568233714452910 363876829925152206))) (.seq (.seq (.w4 302099141417178650 382177178791777594 343057202472130066 492583397434962) (.w4 65944487932134946 200345894385423890 129839672760770275 313784763990220730)) (.seq (.w4 55240497159798786 241163631344680974 152500173272590634 200627403722003994) (.seq (.w4 382177178849976714 297985169256945170 153337125315741990 121249957131650922) (.w4 153618780590378326 111910626 0 0))))))))
def a14 : List (Nat × Nat) := [(2066,19849836165972356259984),(1779,2596428236359687755247467406630944),(2382,132386453874638111430475830),(1316,132386786195254615099375670),(2635,76472122165512260874207276),(801,162609857871646095056330824),(145,10912562826691720699892805000568881),(1681,626459927122187459467028316204),(561,740496471616556952505540993393574252249133),(382,5999244864041080068340170943400941037640065053),(1976,39879416019374232998052369412433223691),(2030,2537992225275739587402767388652044592307354611083494424621),(853,285601907898732354414647555259400839197571102294925668165219901102392202285932636977135907911105142693899)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 241165349392420985 123921774557997354 206257079381597102 102392516595879554) (.w4 302099085734903858 132085579644212538 20055094257290379 142075557501150086)) (.seq (.w4 151085570216624638 366558972680677262 105071639696839998 80857614985798026) (.w4 370780272683716822 278317314739443643 99149571615556542 123639363260190314))) (.seq (.seq (.w4 240032474637999014 123921723054563494 186694572759784366 302099141417178650) (.w4 236652498357258426 196405407753902694 363876830007855966 241157532582092874)) (.seq (.w4 112807163698817322 41589527982021543 55380203815511634 196544513367541282) (.w4 102392516595879554 199078870596649010 17807946171618846 198798924467478922)))) (.seq (.seq (.seq (.w4 249077426634951814 80902190211733 279298233871828514 244400400268860326) (.w4 68893262049251450 151648490090728526 77479150706035850 105063822962526878)) (.seq (.w4 206256748797172422 302099098466324098 79026185014937786 20484561088092742) (.w4 102392516595879046 290845124325872954 258009413320118510 329125974886385682))) (.seq (.seq (.w4 244398248733774094 77480641114869882 233275919648622794 196405407926916526) (.w4 302104123394296670 101830829392729402 126032832512462790 112807163699333370)) (.seq (.w4 249079045912074950 127019545471158681 55389966570685982 317856246663413762) (.seq (.w4 151082241390215738 192184640413834694 87198189352064346 302099141417178650) (.w4 128709086717089082 126877953382619718 290836431376551878 249073612618272982)))))) (.seq (.seq (.seq (.seq (.w4 129842150906601113 191340791174467098 87189079680947542 102392516595879554) (.w4 363876830176416950 302099085536723454 262128134687135034 249891056469476382)) (.seq (.w4 34842237351037354 268186642242798078 363876830012844210 126036255816617178) (.w4 241159753079392506 289994281935546666 381576352599443118 32871134940302954))) (.seq (.seq (.w4 198796312981735086 60206295638409454 372190984639421605 60173799777576074) (.w4 318141621697839610 351863056040894 50737344213754634 80861703848534894)) (.seq (.w4 152494907782270462 95633539328709998 241156974209731802 206256748669118762) (.w4 1762343376066230 191201097263425638 126877953382619718 290836431376551878)))) (.seq (.seq (.seq (.w4 352590193825617426 196686479051393246 79167201924684486 46524212433882038) (.w4 10485327289844762 502212678713526 278177591023830434 153590258552211282)) (.seq (.w4 350939400701020946 191336569264875858 77480641115919706 204565927383468702) (.w4 363876829925152206 148412017418248586 281097658650143342 50737348757225486))) (.seq (.seq (.w4 1770576695599982 17950105138571366 53873108662419690 128002934019401457) (.w4 148417390384973306 71006398876691054 241159688691845318 79167201759144234)) (.seq (.w4 196405407916690358 363876830007855966 198798924431426118 79066540701715590) (.seq (.w4 372184976232091589 299282080845861078 110979062503775190 20484526616807342) (.w4 130678200539357578 196404999903450854 102391176714453042 290837225979714150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223389022227339974 151757016273322990 250730666774702890 107034246713773110) (.w4 105063823193604146 200491867478100998 43276779871082054 362997792953934550)) (.seq (.w4 145034184442709938 268001775016939634 268179735929627362 370780272633257762) (.w4 137580483631422375 137297977862721374 83107898729896722 128142108129692494))) (.seq (.seq (.w4 9359332911416070 237779171301859458 199080536975936426 198943544601944878) (.w4 10345234162723114 127869759934627850 15416452531427534 20059028655112758)) (.seq (.w4 493223426719806 152490617260934362 315609652631241222 191336058145148554) (.w4 314205373082605010 266350101322338286 143064040188483550 241154298449822262)))) (.seq (.seq (.seq (.w4 237779171375786282 198938137238118474 43558263414789658 223422311397396042) (.w4 191201097094987838 313775563876008534 112811248193970954 20094930242835774)) (.seq (.w4 149114223005474097 71989924928757266 80864791699723578 279403650694322886) (.w4 98309673386837834 279304551774097546 149115885208145246 68330161687169870))) (.seq (.seq (.w4 377250211336619942 196684486195092438 107737465847485806 241156991464311722) (.w4 56234696203118890 130965808584523778 133073293339993326 91659841056740538)) (.seq (.w4 121951814766103378 145034613959888134 253257851301463882 120405562123296934) (.seq (.w4 150804773846719454 34833621575995506 2188249348771430 237779171473823058) (.w4 108306372939681478 55662319087459014 319554042981056526 302093575094994338)))))) (.seq (.seq (.seq (.seq (.w4 332637050488821050 20096274562747526 111255224465295425 141804626741888994) (.w4 55102796196417106 71994885491072030 237779171633463346 204148602507169310)) (.seq (.w4 200351129989745670 43699005218559558 315608471281148630 191336058145148554) (.w4 129837442321716690 132227408054528486 55102796234821770 24565231064778986))) (.seq (.seq (.w4 123921628525039534 370780272599441482 302099141417178646 43699005218559290) (.w4 152490617266315990 112811248193970954 147671080803833150 34554066564356846)) (.seq (.w4 240458973445951626 101545188198256210 147989366870974002 97890961441622190) (.seq (.w4 363876829961324514 191201097193426198 33707962048906798 128714008771100682) (.w4 315608471281148794 377248940043996810 193025311522883834 91552134984043434))))) (.seq (.seq (.seq (.w4 110551382423964942 250727222151154510 332636358976014402 241157128896189758) (.w4 94232013130017066 142364381296135782 65663627080172210 141660010874605162)) (.seq (.w4 368806623557128150 280427105704549778 110973620639435306 129974916714666966) (.w4 319546015665162306 237779171375780078 241156991545052702 198938137238120746))) (.seq (.seq (.w4 302099141417178650 494280162743610 43558263414785242 112811248193970902) (.w4 101226051789198654 146023444548226642 122655828757910978 74100570467405070)) (.seq (.w4 69174642428815286 110975815337052054 250735056458419270 196684606496246010) (.seq (.w4 107740438025676902 241156991464311722 374436560237209898 271838767937589182) (.w4 101307122559684662 0 0 0))))))))
def a15 : List (Nat × Nat) := [(2505,1332089376550499929682854797457),(2438,2676304503383355368411699218161844750108565515),(801,19849836165972423712931),(1587,742798179673528268705113546764),(561,2676372573150622047168650511712905792716079128),(528,10912562836967590297231435099381788),(650,10912562836967590216166641806712860),(142,1332099955684520284011755020333),(2541,344405636606223544841671619839669953724444),(1932,626460531585052230779905867804),(719,626460229353516262328111562780)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73405597555427377 325884034580811434 141091344343173090 251013752377380526) (.w4 382175740119025662 363882778692623922 127163577173479662 241156991545052074)) (.seq (.w4 55667799307004202 130965808584917006 196545741601318126 80574327692896183) (.w4 99294763016589114 128986670634569738 65944543766712386 13308250438963298))) (.seq (.seq (.w4 370780272631681078 191201097196441838 33707962048914186 382182225299046410) (.w4 128993246286358607 114074458221121506 363043567870746294 152494937884666478)) (.seq (.w4 105067791501691310 302104334070653002 494280162743610 43558263414785242) (.w4 112811248193970902 20066007933064510 37232403915778127 129693978653688042)))) (.seq (.seq (.seq (.w4 367683412240044146 376973804424208126 152494937884666062 191201097263420602) (.w4 367572468799833646 215684231969706049 126034481855792670 363427191122631366)) (.seq (.w4 278453585612181098 144474472955314546 259598107789558430 152493524678804946) (.w4 186835245727811670 200627403722003994 494279889977798 43558263394993370))) (.seq (.seq (.w4 191201097211117790 126041933546195254 105066425680202742 101826946585529758) (.w4 146585745709664174 313783862085494990 290845098573106826 196545741806046214)) (.seq (.w4 255977622262189190 146164151703641393 129690654481128566 194852197529363218) (.seq (.w4 266353803600662594 255939680363547090 74101876178488142 110973612018304942) (.w4 250724074227043398 146582455778740474 20066008088127694 199082396718146314)))))) (.seq (.seq (.seq (.seq (.w4 191197571083736598 363876830012970438 237779171375781230 130965108562398198) (.w4 196545741806046214 20101591778659462 290282174403783153 338550914483202346)) (.seq (.w4 60035561817179062 363882774111781378 36948244351746746 333724322584928314) (.w4 43137524143951482 152604808683268198 78602873005086942 13585374890764430))) (.seq (.seq (.w4 493811754018094 150941997807510798 141936207351324330 132224882536425550) (.w4 280421642657540142 129982733502713974 20063950806126582 152500173272585530)) (.seq (.w4 127159608747953046 130960208177728426 196545741806046214 20101591778659462) (.w4 137863642183444501 40322491061305742 129974977114210734 382183754268479606)))) (.seq (.seq (.seq (.w4 316982488322213714 43137524143951482 65936628036206606 148267985773078574) (.w4 127167425368625346 241156123757710966 152489818460727594 223420773520938899)) (.seq (.w4 74379829184758998 212311720623547146 130960886689762926 107174885387734022) (.w4 130253157710630574 241162561944623718 191336058145155370 213253118203991506))) (.seq (.seq (.w4 150802630429311210 370780272773898634 213288102836540730 306492128277897734) (.w4 306460397143922653 79872431032830150 370780272773898634 98874645132055866)) (.seq (.w4 126877257445739050 24288072473320518 253258791899303506 353542390088106) (.seq (.w4 43700319473958926 313783862049973038 186553611937846854 363882778378969298) (.w4 130960293887414510 79871795359586498 130253157710630574 241162561944623718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 191336058145155370 214941968064255442 348923876628695802 101403763712920186) (.w4 369650674717236094 196686474703605326 123922019302836310 128006975609573062)) (.seq (.w4 220047098239715322 105067791525806650 117590017845562262 101826946585529758) (.w4 146585745709664174 108306372858808294 112807095016826094 146264315967904454))) (.seq (.seq (.w4 99158702614849022 146026425034804562 94368422362155498 110551382419246494) (.w4 146578663322622934 196686586425053250 223001855400283586 220047098265144310)) (.seq (.w4 241156892611248698 191201097175214378 43699005187891978 290834657834377942) (.w4 112811248193968742 110517702432986430 132089612842634658 196689056016305870)))) (.seq (.seq (.seq (.w4 152500383948941414 76491406642886 43699005218555086 369478572186084054) (.w4 124907130244503730 73827668235849214 117593651326557254 79874527037560146)) (.seq (.w4 130253157710630574 332644369043753898 104362845715500166 237784862145718574) (.w4 132084218363677967 25551626074523698 363882778587762258 370780272572961006))) (.seq (.seq (.w4 494280055658046 245133517102187738 146024174598557793 382180129380700226) (.w4 43558263414787342 357693546094600970 220047098184804654 332637050213570754)) (.seq (.w4 290837225984429686 191197876030737398 107174782446148294 344740980196743782) (.seq (.w4 146019643440832290 71004234112637646 130264208801864390 147573777194323079) (.w4 315327055634075742 355717964049621058 367405734108404374 87189290216397850)))))) (.seq (.seq (.seq (.seq (.w4 237782701880838366 199078874649922474 55671308295542334 46797192751284238) (.w4 313775559580910906 191342766696240662 352762420956698066 105494062838257006)) (.seq (.w4 66508085092259286 43699005210562694 199079291351409366 132226867132830906) (.w4 105067791525812334 191342766919588550 236757077623248338 126596753180003286))) (.seq (.seq (.w4 74109143213344678 280427127158933566 47081214827761910 191336590721092586) (.w4 152500173272585682 129979946267511702 105488638398507630 241156123788645846)) (.seq (.w4 71716888284866858 363876829967880266 148409870096440015 241477713847193682) (.seq (.w4 374820553958556986 374900589246092818 1763743700553973 153028240929663078) (.w4 148834393137818290 332637050542958234 47087219316303474 152495071032841534))))) (.seq (.seq (.seq (.w4 105485666033800558 290841276146191334 775397333379694 292386128530055894) (.w4 347702532883162350 374860427191853450 196545741817588094 44024525175067962)) (.seq (.w4 264519289890605449 55245844476401786 36947626153017346 154462037144307538) (.w4 71989396481713390 147426919389142818 192183038449225862 241164791113913682))) (.seq (.seq (.w4 237779171375786282 200345507838110318 120832497952593478 276065484866523238) (.w4 80299157521633386 294500330599550522 192320043532487762 363876830175107782)) (.seq (.w4 315609652631251566 7249309943006142 130965808584523778 316167620278782947) (.seq (.w4 36663290667925762 7818247218331686 129691483199839910 107032970950678498) (.w4 146019510141653006 301396862755212826 249179758432292434 827880185562))))))))
def a16 : List (Nat × Nat) := [(2579,283142014895063146555440491539260802048016),(1508,345731368301026929791394768092197507624240399184830509),(2177,215533128872600212265451272599536323771659830272557067),(106,8721948695083647254759686508232748),(2066,2423075703854047395),(801,5151815179884363036746413755042757851298144300),(2449,42208100459291842182855936159437561900),(1715,1332096025421038786070442262572),(2663,89617781612561),(2655,1134996725959295041),(334,162609378098650549062213676),(312,162609378098650548995752001),(740,732329528454024383182498085062076921290796),(192,303434468029853567260531142882353812474420343540830266044183869246839345835060172974313795761113436393273858981346451901130111731933248402686313724180783703579499414986268430188191466043776000004)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62559211611947777 315332287668487102 633376694011438 317714894994866178) (.w4 43278115598705862 315613462026585302 108300772307051222 196545741806046858)) (.seq (.w4 193032570096391506 382179906073332382 186840331107634090 200345890078921910) (.w4 66504298242315846 338830112894192530 132232214132099858 492592240329662))) (.seq (.seq (.w4 316027363729805582 192182879649473290 186690939102893402 302099141417178650) (.w4 1770576707392826 382178716408424550 374611001423332575 24985467718144034)) (.seq (.w4 230467861673738618 316448244751599226 151086278656066514 129833376085256754) (.w4 196545741781410054 200486554558076246 66504298242315846 147011411226732882)))) (.seq (.seq (.seq (.w4 133219695897153658 151084646758908791 142083499066466102 204567898728507798) (.w4 8661190342284750 10496047522064722 192179842955258263 101966935887025502)) (.seq (.w4 238906222356273818 251576706607677818 35265300364074966 370780272681752018) (.w4 147002993281275310 346042365036138618 55943651985654257 30902442360906114))) (.seq (.seq (.w4 149545012568326854 40323088132417130 132225527040770062 87189079680680822) (.w4 186832797623061058 199219990172079690 302099141417309758 372187407096153954)) (.seq (.w4 195284928261853306 102392516595881702 43850832262272314 239571342058916998) (.seq (.w4 129269468354382206 107877735375645178 86628260150578714 36953557472715262) (.w4 31178041837028650 148410368013566198 104219552890032210 191338682234249610)))))) (.seq (.seq (.seq (.seq (.w4 192323612729611730 72273354206412850 290837552390539694 43983671660056174) (.w4 104262609815143738 80293346413718009 100279792150842362 105064501579950858)) (.seq (.w4 146721518457789126 36948240351301750 363876829963686138 137855215395048583) (.w4 384856886089941702 99294247397688274 39902520504821050 52566579630768130))) (.seq (.seq (.w4 224973541903107374 192323642798445886 100559755157112838 47081077204913370) (.w4 152772573337686134 233279995625545802 102392516595879554 1763868092339514)) (.seq (.w4 28192550901327974 218495794670012142 145175377153820218 26399727580810726) (.w4 150945515701739478 74102245522742254 74804077647698586 68331433001814398)))) (.seq (.seq (.seq (.w4 80302275771967550 36673946336168954 206260656996160658 249323579671647662) (.w4 192042137756964534 152495071032710490 102389342496691566 129974852327508918)) (.seq (.w4 143774659670903722 88033470343090422 1762399165812810 47078032388073574) (.w4 73819271579476967 85509927741361998 304778058562342850 192040247881698914))) (.seq (.seq (.w4 129974341207397722 71147187770560030 71993223393780974 237779171555747886) (.w4 129834308345338566 148271421567735774 87198537358704690 126315149457132331)) (.seq (.w4 68894863976245730 285910473258108846 264804342803532010 107315403764861702) (.seq (.w4 280421642743650270 88033328639452398 148271421628024806 47078032129985426) (.w4 196545741617310318 1770533920380374 77481878029281382 120967141956192686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 152033109807012454 55671308250192566 295628669960650766 73079284424841926) (.w4 68330153051758598 192042867797985670 127167425368626522 370780272573352874)) (.seq (.w4 288479645399058402 315608316839137377 313775563876009518 264808461551438739) (.w4 241159688696698174 330385846554569002 143380828258635962 209072988621181065))) (.seq (.seq (.w4 132084235559309006 96482113347324294 89025264166840558 43983645609625574) (.w4 193032570096391506 107315541250872894 43699005218562826 241162707997631190)) (.seq (.w4 335874526971668778 148698796761091690 147712040657420818 148834259901550702) (.w4 199078874898045638 62558842396680586 144721370136903690 123646432920275574)))) (.seq (.seq (.seq (.w4 196408427217750850 199076959107093974 125471536330642974 245912840044878534) (.w4 123645170199890550 196686633781496642 123922955870863410 370780272615427786)) (.seq (.w4 280287695406796219 285349636491513878 303504338680876650 381469681640477870) (.w4 132934604390073810 127021869257267350 73117156148185806 220331103129771482))) (.seq (.seq (.w4 192038474049724422 123930463317988698 204143607540425098 50314345739133706) (.w4 33707008606404622 130965808584785930 104360152816230610 110551382389365350)) (.seq (.w4 110832874535323582 293933631076240206 332640335944813482 290835456535893310) (.seq (.w4 152491433112309102 110877271767845114 144471500797976077 141093268435705678) (.w4 52431064658681638 146023315650840410 101826955244933214 68330161669737654)))))) (.seq (.seq (.seq (.seq (.w4 293934073496407122 191201097260665082 55671308208638890 352872406253582) (.w4 295623091049661654 290835456575085218 152491433112309102 196545741806046214)) (.seq (.w4 237779171639892678 304770718480244899 304805520498297830 8516436998823853) (.w4 129695881487913150 85781760653199398 192323638671771558 107315541182453102))) (.seq (.seq (.w4 313775559580910526 148126771418695654 237779171395443362 191342766696243978) (.w4 241162708157011410 342170637598271786 150804795181305194 7819535831728454)) (.seq (.w4 80293196107550538 280564119453765178 52432636603732186 151930639439562586) (.w4 239896745064075250 12456296586350282 43558267678688814 108307073212941530)))) (.seq (.seq (.seq (.w4 196545741806046858 107174782172991726 290841276148944238 47085711715013822) (.w4 238661430936935110 244393305305980885 133211861968692858 120967404035184082)) (.seq (.w4 249319667085413826 196405407926916526 363876830007855966 198796330204465634) (.w4 346612564763025618 268463822285117821 48484075507221758 129834943963014034))) (.seq (.seq (.w4 268316285733244442 148417326069260798 224978116065822530 195275732874498318) (.w4 372184971754410198 196545741718492854 1765212410418518 87189079643859046)) (.seq (.w4 198800577959627614 199079248388756662 241155123238740362 238659476559571242) (.seq (.w4 277194017544413377 137996957913388818 110552735498705542 85500109451233582) (.w4 55245844476397930 345160487770587138 329406148162028190 2411))))))))
def a17 : List (Nat × Nat) := [(311,10912446447330341148192392587321409),(334,19849777599932927582252),(312,76776087569322848444694592),(740,628949708630023011510556106796),(1881,5642733778724016894139505418174466736096788636),(1018,5152356016119869112918037622235190),(2462,10912567788727784390792980869554240),(1695,162609378098650548995760172),(602,5985669876670269625577038637630331186217658430998079442477898947982179011519419675468332858209661132733468471252416005296707457576427526)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89018456476033793 147004994593032166 249323579754615050 196405034251523766) (.w4 92398815041224754 186694345215511390 200345894385423894 47085711715014214)) (.seq (.w4 238622848998249786 239437021499955910 220046243666004730 191339983745257098) (.w4 87191527816107474 290841276141341590 105061971999135250 241477628108020422))) (.seq (.seq (.w4 128988019148917569 307028883321462154 195981451649031586 381195250463739566) (.w4 71856999994170114 196545741686383854 75088103973519410 117870831311194314)) (.seq (.w4 302101894526078402 128006580416094418 99152779804092202 79875892774905726) (.w4 196691955292507050 346570550204406398 295625161156529430 241481660961588538)))) (.seq (.seq (.seq (.w4 133352706885491781 115479629955540114 220052694548680366 151936269901041290) (.w4 79875892799279174 196545741594106494 237779171436598742 295628313622814794)) (.seq (.w4 191203193246647610 259872504872999551 186833669709566086 345028520567580314) (.w4 241156961484740114 306741974258919722 18508579726759922 192464384701563562))) (.seq (.seq (.w4 43699005187891978 302093102628545238 87898692945941818 241439561488732294) (.w4 147425437563687150 332641929601552606 198798984740284018 370780272542425298)) (.seq (.w4 36071350664238398 18657357291651826 127862987023253746 214984594584702570) (.seq (.w4 186551472939408926 302099094171227322 315608454191322426 43558263417144254) (.w4 241162707997631190 36279487961442602 36247731028564837 77478192988230970)))))) (.seq (.seq (.seq (.seq (.w4 115759854887045550 347700840753204590 191342766675135390 238630940941293010) (.w4 241155123238737426 357515774109624618 152493610802938538 345028520793937086)) (.seq (.w4 241156961484740114 87893212788533546 259875704357849850 147427155779197646) (.w4 238630940942607986 191334052360951314 241159555548648914 47120749858072874))) (.seq (.seq (.w4 98869767169447901 240319541411909294 290841276130724270 50745616462190142) (.w4 55663113453118218 295628669960650766 332637050540202694 38182378629829950)) (.seq (.w4 59610738042536694 99153870578450666 278875879741132910 148130748663929526) (.seq (.w4 290836435724606126 18230158636682870 47086321497088394 33707962048906798) (.w4 313775559580910658 130967548230574290 38392148048946414 144616705191644989))))) (.seq (.seq (.seq (.w4 243125108520591786 360365466550210478 82967925620678074 377250211297429398) (.w4 148973098999683834 143070267853973070 196686625151455366 290841276213307494)) (.seq (.w4 107315528300432970 302093575250580666 152498700144416058 55662318756496698) (.w4 352159441682446 241162708167886038 191342766696245546 144150843856328146))) (.seq (.seq (.w4 200766681059762346 110590316469622334 277044007191914977 266776037478440294) (.w4 241156961306875246 280420786900019498 132230599227678110 15414128993049566)) (.seq (.w4 492733732422722 152498090504029402 107174782182033562 47085565626223982) (.seq (.w4 332636358827118198 370780272681620798 65937542810340327 315605366231565379) (.w4 152775257521594762 24569796357592378 130399769449959662 286189689053054502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 362903014890218110 143774367422939138 363876830175109910 55803746982924526) (.w4 361213808664585262 38351435908842922 241162244252962478 152489818226108714)) (.seq (.w4 55804111733100062 148839469789021402 382183754268479606 325879357281970203) (.w4 79876249338061526 251005780816367278 24569715098853154 332637050295749606))) (.seq (.seq (.w4 241159684396878750 104359263676606762 104393468924992102 306176220663842181) (.w4 99714033387111646 185567066353379110 278169331649680542 51024669156648070)) (.seq (.w4 153478760156431346 198797777718681994 192323642798445886 128707093906917382) (.w4 130681052394363366 191195002702337718 24570355040583730 68331543744844014)))) (.seq (.seq (.seq (.w4 80299449800006378 128713308872313850 204568233790997818 191195002702334870) (.w4 241156892828827698 129842098218445098 1771049104255266 79879229118982246)) (.seq (.w4 141945063854376950 152775192973744742 196686479250755702 77481878232570566) (.w4 290837238850324682 204567898808851374 191195002702334870 24570355040583730))) (.seq (.seq (.w4 346256525752078574 329653822961428894 148408392590754298 128011451206536730) (.w4 363876830012970302 302093085500575306 142075591906366778 370780272573879826)) (.seq (.w4 153619038298351347 55107701076332206 196549602672051750 200345890024920534) (.seq (.w4 51023174523229766 55138564845408522 94225859525157077 375844150752513106) (.w4 105064604599650138 153379993251154170 253266874963658273 297451333904436762)))))) (.seq (.seq (.seq (.seq (.w4 192183038387882750 370780272681751898 292491073007985034 129834209356487794) (.w4 267902083381011126 317301908162552318 153621834273596182 148412116167232594)) (.seq (.w4 55102663050330802 350799548093497566 142079122323997694 186694353815933194) (.w4 295624796044596406 374864829568195046 249322420080676482 290835456450041526))) (.seq (.seq (.w4 105486280245579202 79167498021178206 196545741563562138 192464384576787798) (.w4 1770533920380366 72309775332223078 61864659599558373 302798263155623370)) (.seq (.w4 153619454765507646 125471471951219706 196547193430806222 199079248388758318) (.seq (.w4 363876829971682846 370780272573878538 379783941640198791 494280092881166) (.w4 130965808838149338 191194345611929354 105066425788077518 1763868251855558))))) (.seq (.seq (.seq (.w4 151053801301026918 372184250155869598 128989943536361994 361789011329982) (.w4 43562940684238862 316028123993408730 102671135521055498 191343346585374346)) (.seq (.w4 196686633782547798 200627403721872570 363876829971685770 382177178733843770) (.w4 378831515465197611 240629212882738197 147001863514825861 363876829971685770))) (.seq (.seq (.w4 57739920084243770 494327168311978 87470996983325442 32443042861877150) (.w4 192181105652345394 186699593619281242 200486666233517590 363876829971682886)) (.seq (.w4 195284928214927202 206431296259692266 206396214934053653 252978094316006234) (.seq (.w4 88037237001496914 77478158691933170 206116346195021766 382174679139166250) (.w4 153514099307909334 0 0 0))))))))
def a18 : List (Nat × Nat) := [(272,9372080986169405218881),(2566,76168746836808156639141933),(2663,131955221094417),(513,295784735678627),(2691,7707939609857673055943599900336157),(1709,17709887738888586502289),(1090,1617772889104942233853458561637933709398516881562495514495582500102155)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 241159555548516617 152357550471719210 153515250475532338 192323638440302769) (.w4 299288742611949747 50745496138229450 152357550477221602 107740382387961906)) (.seq (.w4 147001056404249286 153485894173399218 374864829415361602 152491274162080122) (.w4 237638034488072839 90955264494735046 149538166341831942 138003993199979354))) (.seq (.seq (.w4 380914157988424018 238906574667189726 193027338825961010 302096225032931402) (.w4 191202982570299626 147011621903076342 153485894173399218 345022606368771138)) (.seq (.w4 72270776966654366 55673266966796935 43700538470506210 351636611415089930) (.w4 238906222327438006 148414469803410106 196686633786092142 370780272596424046)))) (.seq (.seq (.seq (.w4 1763868187891222 345022636542994534 85359535205722526 238941724519630734) (.w4 129831396304823057 115624031029629126 52147768485940450 142085852599618386)) (.seq (.w4 102818311167091578 130964455730645862 147011037753446670 250732466472295190) (.w4 107741838184222206 198938515302846730 191337264949171386 192323612729611730))) (.seq (.seq (.w4 363876830012970446 101685440414159086 68049945094719534 374864829444589574) (.w4 389319727884081862 130959546828522522 196404999905027850 363876830054389206)) (.seq (.w4 206297288833310778 320224853515643705 369370196268090734 233839174761257422) (.seq (.w4 79876670113917010 327428689746536786 130959362148206486 196405000040421046) (.w4 105063904558519766 65937117650556450 152489818329385974 35401772767841842)))))) (.seq (.seq (.seq (.seq (.w4 382177174584102986 68049180866586190 290282174372448262 193026114926745106) (.w4 3176620451731175 372184198557795630 2187725622811670 65937117588819010)) (.seq (.w4 35402837848166638 382177174584102986 68049180866586190 290282174372448262) (.w4 206297288790054418 299289627063035345 258616458656163530 199639496666846950))) (.seq (.seq (.w4 24566051244803922 382177174584102986 68049180866586190 152500173272582150) (.w4 370777562559356986 312654461748811495 48767079806083950 100241816949560870)) (.seq (.w4 3175950359137882 191336521699755310 199642211232322902 133219695850098286) (.w4 363876829970367502 8561117694074938 77205711705284545 8525976415045622)))) (.seq (.seq (.seq (.w4 224969422791311378 100700093240385954 68612637308822510 102811958966423746) (.w4 68332047309015910 240602275100563126 206255120734029794 107741335668458170)) (.seq (.w4 196686633781499346 110410954138522990 345021158963480462 148273036618049950) (.w4 133219137367911022 290275723391337942 206297288790054418 46243438299521833))) (.seq (.seq (.w4 48212195751437506 196550268425797634 65937117588821542 198796364834218042) (.w4 339710745706168370 18236669798851485 184578772926530546 46654574374323215)) (.seq (.w4 251711684772173794 241159555548516426 382177174562739746 363876830175109178) (.seq (.w4 49867653191243282 265924749454540802 65941511391617662 152489818152309886) (.w4 152781858971386866 364345277619443218 219622094031619465 364308981147964626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 373447674855762078 196545535654170818 72270776955767162 199501473913972302) (.w4 152491080874137130 206255451717050426 363876829971682834 240602296380068991)) (.seq (.w4 130956256862340862 35547943563493982 290278429206839994 1765285388036394) (.w4 240601397883938918 264385252579937930 72342291021830 330244474537314074))) (.seq (.seq (.w4 372186852847584558 384288189692053958 258610849481433502 65941807711327358) (.w4 192323638444492246 73678680193702598 345020158232169538 199642215533848990)) (.seq (.w4 370781771798089846 152354398124834866 376409754985072087 1766578152875722) (.w4 370778979983763558 152630139200514507 125195855117884642 247491204866705650)))) (.seq (.seq (.seq (.w4 363876830053866518 370781771666754474 353070106481798 71719518143702) (.w4 44302839205397710 150944007954307633 13308529684587486 382177174509136650)) (.seq (.w4 363876830175109178 43558263393031698 289608650658751170 281549951862769373) (.w4 95780697840099854 351638857486239638 353752876516586 376411975642580182))) (.seq (.seq (.w4 194580935892602470 264523790994837162 192042137710561254 196686633782678874) (.w4 199501473744624326 370781771798089846 1765285388031178 59471460089309286)) (.seq (.w4 35546105329822002 376406340401431226 1765216668551010 198800560857753702) (.seq (.w4 35405590098716970 80301468214693514 146730301551087162 133070583244590558) (.w4 185005078646958538 193027467679044922 382177174562605994 198802806941491258)))))) (.seq (.seq (.seq (.seq (.w4 185045928131107606 130966246638166965 80301468085456834 375847015699516986) (.w4 222439412265721250 196404999855213558 345021159075943894 1768077330419830)) (.seq (.w4 241161131807811686 266949923731220778 240743012375792289 294919738423576810) (.w4 49751344324087490 366411573499465922 41448785901061878 188245872063219414))) (.seq (.seq (.w4 36532543300637930 196541459436733426 199501473789447082 199645372505067638) (.w4 185007573910490822 52570118451308110 110419999599034418 152491274162080122)) (.seq (.w4 370777562559356986 33435493913105643 267616940471287810 85361188755679370) (.seq (.w4 133073387933206574 382177174513584582 363880734266687538 370778979983755106) (.w4 82124346886884039 145174668648846930 36389705305106498 363876830008644950))))) (.seq (.seq (.seq (.w4 370778979983756910 3207870553325658 390336628721392817 387665378262980130) (.w4 294497623932109178 241154654841409358 370781771781046322 189653281253924019)) (.seq (.w4 224546824037138626 145177915730497358 149400731954905798 13299789426920126) (.w4 58479387923786506 12315885344851542 366269319888175314 372186852933969190))) (.seq (.seq (.w4 251711684548564378 188381605733277022 105063054234686802 148273036579117766) (.w4 185007573910497902 52570118451308110 110419999599034418 152491274162080122)) (.seq (.w4 370777562559356986 312233662325101803 387663196375820398 372180294514705702) (.seq (.w4 264523791179390198 56932791851485158 384705926589646170 199360521506987858) (.w4 243980099185743398 282148146434613666 0 0))))))))
def a19 : List (Nat × Nat) := [(1580,129364397674600761216229521),(852,10304097981033518805970331962548405),(1082,1080977174025232462),(2766,314463973724306249590126125067),(358,724159759323096659232580010571213968875562),(259,188590711206960234328920096609062280758100814813290502),(373,1080977174025232511),(1314,653413266299571595996826922855903884075013),(1896,79762361249817002568323191776622018564),(2773,3568508560985926453817184560721531791613337611),(1338,1080977174025232474),(2004,2201998351380568515220302929261008489986437642464889423745239916377286141407251272517036212565692578569363462)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187816207768166225 206116054091245386 141935138108670966 241157683089316534) (.w4 363876830014941482 320812919549503307 36521445140929294 146730103872226730)) (.seq (.w4 194717996755392738 14011100641693518 199357858567750010 302949106806625830) (.w4 187816207706166826 349388157220881398 266916006267784842 152491317369705610))) (.seq (.seq (.w4 363876829878751482 68049180620302750 152354398056286214 32303910570797354) (.w4 375841578040889374 1763425599948918 243977294531864678 76248483884243654)) (.seq (.w4 68611748300261797 238060156897798586 150100961706314522 32440938136146162) (.w4 187824978025973878 130966895362905838 243974082047055082 382177174425899258)))) (.seq (.seq (.seq (.w4 105065184544497722 192323642964518478 363876830175107782 73678680231448814) (.w4 68049945098520706 118292634656671750 381057438080378170 101966395606501470)) (.seq (.w4 106048938126935982 193027338825962810 363876829968930474 118856431823661647) (.w4 255370623231789594 343481469279341546 127159016173021782 193027467675374930))) (.seq (.seq (.w4 91411517753722954 104644552545078234 290282732854647494 363876829968935210) (.w4 363738716703074895 152634236735007078 31737293642990482 290282732854644266)) (.seq (.w4 129419225182316842 110270156543525747 374013163218078738 148274303506262398) (.seq (.w4 1770533966129774 13311212960852070 36947922310071362 131100262847944542) (.w4 109711205337075702 196686625196546558 71994584817667702 370781771798089846)))))) (.seq (.seq (.seq (.seq (.w4 377781749208514610 35681340743812122 194714646950387038 192039595055060378) (.w4 148270137411835226 363876830100138606 370780272573615646 208084707127430862)) (.seq (.w4 146727002818816498 205270014157325338 207524652963800610 125189833782399222) (.w4 152633051187187406 369366300574024598 145174599808518386 196123687973883726))) (.seq (.seq (.w4 110411727232635118 130254751001939122 148274303480171422 1770533966129774) (.w4 335167536506710118 125753505095418850 350651483289880646 141936125746943770)) (.seq (.w4 146722059616454558 143766031181218842 343476104641849390 191339842061667350) (.w4 103796292286092758 72270776993647682 31036582774771318 104640519811957446)))) (.seq (.seq (.seq (.w4 241156145284057218 363876830185721974 133353424159055930 336434871041436399) (.w4 36810650933462130 146729876166350602 152778616108286966 194575519958503362)) (.seq (.w4 192039595053878306 241156879726351706 1770881726220286 370781771465435238) (.w4 361066412711579342 363876829864199190 361108526109370990 141938316180266617))) (.seq (.seq (.w4 361069063712474082 361910306246037578 129975045606148278 152633149875228366) (.w4 369368834936081366 80576092683831294 31041474908328054 72270776966645890)) (.seq (.w4 1770533920379118 34417352235133030 372465725180285174 152633150096613042) (.seq (.w4 108027822857194454 68049180659486414 31036582705956870 76634755784714498) (.w4 148274303483842078 1770533966129774 363036681713985638 68893687305408586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109997859943425570 104644213317900474 361908463616334534 382177174443990014) (.w4 290275045063983154 35681614771497258 107878560089444290 196124727447857902)) (.seq (.w4 130819462053172694 361908463521176062 382177174443990014 152641121483034230) (.w4 143732819287539762 152630933886536726 252138355403721678 80583484248361982))) (.seq (.seq (.w4 110410954127642862 104642297651726222 76633759403678406 370781771798089846) (.w4 363008440394776626 108730754324300826 71149936583970890 191203145958754274)) (.seq (.w4 130255914974123374 148269141082704798 143774659716655726 363876829948226134) (.w4 35688453386439679 146730125462278390 241156879726356558 1770881726221934)))) (.seq (.seq (.seq (.w4 290271484315641958 100005231112726826 370781771798089846 363008461869613106) (.w4 370080270200144922 80295068944896170 137864007191825406 1766578149337346)) (.seq (.w4 68049180659492966 290273408463865862 233801100673231146 108730221940115710) (.w4 373873568175034442 31044021815290246 290275036491092086 193026119215284274))) (.seq (.seq (.w4 68049945121065218 241156025004001286 128143954097842474 84516819770312959) (.w4 346847787014885470 347837051258873350 131108521898743198 192038774832307290)) (.seq (.w4 1765221003892058 204143702031411302 200773342454811550 302099132825932982) (.seq (.w4 255407323716457786 109857161074905373 130960302458342454 43287311368788298) (.w4 196124242000019458 1770533920380374 199079248401868902 191201097264600606)))))) (.seq (.seq (.seq (.seq (.w4 14148413628318414 129696167905952134 8373964446304610 148834242724440422) (.w4 260860935781160350 227787621494361150 71689768084182 214695285450934398)) (.seq (.w4 192323638558261638 363876830012970438 370780272596029046 199219990183482954) (.w4 382178484623316542 145987754409788110 245520506339666250 492815556612198))) (.seq (.seq (.w4 273529946822741822 14153079131676814 141233357478363194 255372079214301318) (.w4 204145617745936434 200345890092026782 108725544748914246 25274042488789702)) (.seq (.w4 124909062007400014 108722903383480206 101234388482988742 371945660467980630) (.seq (.w4 275920310632260937 372887499551215418 105766316411398474 7679768866924198) (.w4 4996182984557774 80156637690265730 288030696782368314 363876830012968414))))) (.seq (.seq (.seq (.w4 200765220637185390 345023787697509950 241156978508368914 117735985695271210) (.w4 275919541855785142 105766668546805594 66790561928646942 313781181814738638)) (.seq (.w4 493902233141466 292382271649284098 148834294448721106 255371464986274122) (.w4 196686638254326478 104644552563561838 199219990183482954 345023787697509950))) (.seq (.seq (.w4 255414672308767762 143595173911665713 259453762730530702 124913310819223782) (.w4 191336517633380574 191201097263549342 288065769607203858 148128541129509117)) (.seq (.w4 107738359422323774 108722903204171710 345026742698973894 209071352191289471) (.seq (.w4 313775499513626862 43287311128659846 132082134969679914 4154919154155666) (.w4 252561224780027602 191340906960980734 99055112247121234 0))))))))
def a20 : List (Nat × Nat) := [(544,131955221438627),(2062,131955153985608),(575,125735369514812150532735120),(97,6014350222536707678225),(1814,2942744670624883086407430884578467041136337248522963853377),(1804,145080507206656822206800029),(2046,79758852274113023276934915064771117073),(543,43849688022050794107841538835088359446104318222400),(703,42801125369525988254944531267865742474887868082144589881175290035449268222387712383010642148854142787329256548316372042318599991823226175494)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200765220568369917 200345894385423894 125470788855076422 2052008897088502) (.w4 345027876403093898 147986738383325951 114075720805066322 345721779867287554)) (.seq (.w4 347410573764273378 325176988487716670 198936414960681018 191201097263552026) (.w4 80013091212699214 370780272598911222 141653418352216831 4577449686269954))) (.seq (.seq (.w4 325033961882455978 2755696338865142 345694121393725834 346717310332247246) (.w4 99013120300096482 191335903444668094 71289428738506802 199217108189252486)) (.seq (.w4 288022587959484810 80013091212699214 106757178206914806 110411164581956134) (.w4 71330037539997954 332215340362964517 7819398453727366 138274644888977486)))) (.seq (.seq (.seq (.w4 80715125105430530 191336526058031330 191201097423329990 91412256657317882) (.w4 345020557670287618 344459402138192962 325033983469359238 344036065549684830)) (.seq (.w4 1765221003893498 204143702031411302 371523100201913246 151929406593371189) (.w4 108727503240898878 91411474804967802 241156879707868122 315711848196811050))) (.seq (.seq (.w4 325041528601280886 52152870063940634 24708408158528406 200345890092028142) (.w4 294252738773325382 224689494028134133 150804215461386862 37929898029944998)) (.seq (.w4 7811332441575018 271983491977913102 128000829685043270 193027338826224958) (.seq (.w4 200773342454811550 191201097264600246 345028563495358690 68048914499833462) (.w4 144995200173279238 214846013149093478 70392687953462 192042167642947730)))))) (.seq (.seq (.seq (.seq (.w4 200345894385423894 273809208743798350 192042167758815946 253683747973604942) (.w4 75648704380606982 77619145368476678 191343239119177630 143628609262261590)) (.seq (.w4 313774674939285042 214695053532529882 277474543534023726 125752839374706450) (.w4 217235612791148238 13163338276734978 1763859554439282 82544656666536038))) (.seq (.seq (.w4 204143160788585434 302099132827634590 345028563495359802 68048914499833462) (.w4 241156974236338182 227793350020671786 186694405087371418 227608135784142398)) (.seq (.w4 5146644279133750 227678842920047802 252417150236954549 101263945096042998) (.w4 193032569918925418 370780272598911902 129408633993206791 74945519310409742)))) (.seq (.seq (.seq (.w4 137299953610465150 343050361746034794 192184743492921702 363876830009038162) (.w4 106752127331010486 199079248388754498 105766316369450526 348117413769185870)) (.seq (.w4 14150347609544150 350372924570141078 493915088817802 130263156265133102) (.w4 196551565539215246 302099145712142466 152489839757697082 346960797586889818))) (.seq (.seq (.w4 148693501153847698 292389835348971518 14151064889262486 106047808562207014) (.w4 313778227079489254 316317450075833562 193027467679045074 241156879795162178)) (.seq (.w4 302099132827642154 130263156265129274 25274042214850618 207803555475037274) (.seq (.w4 252450075266452606 252414697619656993 130263074908997890 72270776958525498) (.w4 136839727388889326 227651810409251222 217231618580088658 252416523127032886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107742340910088910 241156879707870674 302099132827642154 345028563495359802) (.w4 68048914499833462 347523837555312646 142501107254234134 38357912699609206)) (.seq (.w4 110416352974410022 370780272596028938 191201097264600650 130263074908997890) (.w4 72270776958525498 15129723571376366 200771972335599630 279720170124973630))) (.seq (.seq (.w4 128986674751675874 192042167771398558 302104123394304298 144189523543659834) (.w4 43700693392334307 130960680645493450 147425201582710654 98875887500862526)) (.seq (.w4 269170370140112898 211039757407950610 192042137752901074 69459841389887538) (.w4 204143160788584746 154463252684802974 152491274162080002 345028563554077718)))) (.seq (.seq (.seq (.w4 370780272619888698 87336151243917442 326442689585417902 147426868042212374) (.w4 344036082558244254 241164791117977042 273809230141434154 55949708201234002)) (.seq (.w4 207798903704856146 248331437794201886 108866385231683042 85363147349364738) (.w4 112522991418804150 370780272596031146 200345894385423894 81139875881227842))) (.seq (.seq (.w4 290275045046429338 152491274162079874 38080088570500507 315191382786778498) (.w4 43278248755536598 154465090917837098 248337638971904094 343474287966363238)) (.seq (.w4 255231371493314694 347269754715709086 194578556417680946 85363147349365030) (.seq (.w4 112522991418804150 370780272596031146 345028563495360066 68048914499833462) (.w4 194608621193463814 128990364197263329 192037988892351574 68049180659488090)))))) (.seq (.seq (.seq (.seq (.w4 130261404166719494 350935783293290626 37509631013490226 320399202430813242) (.w4 255227437324764966 192464384576921770 345028563495359674 104648813191827062)) (.seq (.w4 107736752865086530 198943055147244230 77619652118516918 196691263676680094) (.w4 255264958304294254 346435247162331233 241156879788091110 325044887320373546))) (.seq (.seq (.w4 374439876825785370 205830679187758526 109997859931756246 107741958419457578) (.w4 193027334531126682 370780272596028482 130263074908997890 72270776958525498)) (.seq (.w4 382002666752250094 267898175221474326 205694120685144506 107745037896067554) (.seq (.w4 104644213318948182 214670345990642374 138275336374387082 344036035265106014) (.w4 217233018515429262 144187195411205142 110411164832567590 200773342454811550))))) (.seq (.seq (.seq (.w4 302099141417178650 345028563495359802 68048914499833462 133352629386807302) (.w4 38081109880575386 13440694417031850 108301717418747422 147433018202200978)) (.seq (.w4 154461397346226462 110411164692190678 370780272596031146 191201097263289526) (.w4 130263074908997890 72270776958525498 194573647250526446 315747644424037930))) (.seq (.seq (.w4 95212847330829062 369094523722862178 268741217140418294 363882649688677934) (.w4 186553667699936134 128006580653594174 68611894337017546 204145729400409022)) (.seq (.w4 87617262320165034 192182931248187302 109992628730926426 110415970762034894) (.seq (.w4 241156974191775242 347694441174083882 76633767938559606 290281599165337838) (.w4 223843385526230487 147282513891240518 268782397266006070 0))))))))
def a21 : List (Nat × Nat) := [(576,10953132597961412637164907376025673),(2243,2576074017771166015912739952746504),(2090,72541563387443067666817041),(93,626470202991609147818672390175),(1971,38734164706954735518702209610062393794668251390016),(2464,70457035055627385400753059773903536177),(100,38689795520627300821508107),(1617,82513910127200590801412113),(898,8855360498868252049552),(103,24847312068484581215567000784471351090461018300427),(2467,46953572636934493425501119028730876630052393811999),(2660,345768926049118039579465940246679092011025),(1382,8855360482925131989120),(2442,8855360482925131989022),(1095,9298239989771064836240),(1909,13252205692892804682006034922378573456607907659047666078609095278347821067)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 267905235906010581 205830679114222010 109997860133476054 343756020544903926) (.w4 192180899558526670 110414450345579866 370780272596031146 191201097263289526)) (.seq (.w4 130263074908997890 72270776958525498 77627433372979438 238060410136758174) (.w4 146301088180804202 129831490536416482 2050329347555446 192464384576917418))) (.seq (.seq (.w4 37974466598737262 294071246236229781 345160397733168286 5136920473175246) (.w4 126878782093721730 114070717415102434 152494937884656694 130254751001938298)) (.seq (.w4 198938132956383362 128147597219010074 241157545399486702 290280288882731306) (.w4 147528157315405114 192036386935348778 347694441109984602 76640420900841038)))) (.seq (.seq (.seq (.w4 80436128259442574 2790880710954506 259460110644219741 191201097263551806) (.w4 37517791454469327 147432442868207750 259449643678765010 302099132814399050)) (.seq (.w4 345028563495359802 68048914499833462 80715404287608838 80759449259806218) (.w4 320529631921644433 142919673391546498 144336217963568682 80011725424889858))) (.seq (.seq (.w4 241159555548514542 186694405153696042 302099141417178650 345028563495359802) (.w4 68048914499833462 126456543997003782 320392889034246383 71702376424150)) (.seq (.w4 273523448503533582 196549821738194902 200345890078922314 81140997031269958) (.seq (.w4 290275045046429338 152491274162079874 153026754632814138 79597742124764810) (.w4 196544543334804078 318667288231615174 25264391551916362 25303677591688778)))))) (.seq (.seq (.seq (.seq (.w4 5286140639903945 70551467005514 4996195876143234 207800905417261199) (.w4 5000735860003034 122515417516541878 107738930424385354 370780272596033074)) (.seq (.w4 79587820748082346 68050550935849218 126456543926355974 290276904727291470) (.w4 277501597541142766 346855822972884753 265085611424943698 82550836946607822))) (.seq (.seq (.w4 200345941542112382 363876830073267222 143625040093841334 79587820956883654) (.w4 68050550935849218 126456543926355974 290276904727291470 25267015651889390)) (.seq (.w4 81140997031266518 290275045046429338 152491274162079874 79624688728608314) (.seq (.w4 345028563432050909 80433813326078010 271839128536451286 148975345288154762) (.w4 382173420922283750 126456543929108718 196550431924357378 68051229562182342))))) (.seq (.seq (.seq (.w4 302095357485713414 10319551386165306 147570031892039302 222435839008514862) (.w4 350370523616317066 186558856245220818 382178484623316502 99998303199137478)) (.seq (.w4 141234242468522834 43278326005046870 363886352066224942 302099089864730922) (.w4 24562619821528378 141512586344047407 144714365132017594 199085094024053650))) (.seq (.seq (.w4 39900290338100766 137440115289423874 35399895822831430 88316736143426506) (.w4 115483624311431230 241157004515020398 68613320199711018 316874451823299518)) (.seq (.w4 204145617590226630 117729750215724243 390485105848946790 350228763924434750) (.seq (.w4 69175587316893790 130966856615005130 196686513523335982 191201097268139374) (.w4 316909700651617846 326308768071614669 226099291338507274 141234259411413466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241156974450249782 390480625197230378 368525419090873114 244963268811888818) (.w4 80578987495591390 193032569918916842 382175843051178362 316916954720046070)) (.seq (.w4 241157004275420213 314346488543422762 263535016449741010 222437767510823010) (.w4 350370523690241030 1765216821380106 110410954138527846 107746210417153706))) (.seq (.seq (.w4 145567418869422790 8662625033198790 43708621950493438 50739813780488550) (.w4 325886143326126094 186550059836187366 290280289065702934 129974977090229562)) (.seq (.w4 207800029127575378 39232780408130686 313783849165858177 71702392014170) (.w4 186557486068596750 145988376982787258 363878973209910226 64996850564008950)))) (.seq (.seq (.seq (.w4 251992588404985865 128986670494844962 109989600623926942 363876830052555254) (.w4 106752552524518766 382176530229300290 370780272598912710 345027622856361810)) (.seq (.w4 72270776958525498 128988550778163438 192323642872238134 117309009845784814) (.w4 129690662884940918 39339965757197994 314338376709644002 68330719999361722))) (.seq (.seq (.w4 348117405213198238 205691144400346066 1765221043082954 122515151331469414) (.w4 302099089788442282 129974976887330106 241156974218259054 316871582522353962)) (.seq (.w4 68048914499839566 141342893128747014 132086455738639694 278178716049149430) (.seq (.w4 24568284563973658 191201097263287706 65938801212984886 76640421074633754) (.w4 80295390771087246 370780272819903090 31745196625527899 118860378932052966)))))) (.seq (.seq (.seq (.seq (.w4 390480626147338742 141093517656394814 125755845917615650 127159514216469842) (.w4 241156974450249326 291405870096296234 146299456107381734 147293698302608282)) (.seq (.w4 127160626561486858 220290345067810414 226101116592262314 39203806615503558) (.w4 238200649395283866 192045973041120282 152500383948936538 82544815480051054))) (.seq (.seq (.w4 122515417542494758 290273408409864078 73369087121761870 65937680362311250) (.w4 101267411204902826 73678680193697590 345021833476377478 12033461252729454)) (.seq (.w4 107744217574212618 76642877725412254 12070445155552322 350653716517821069) (.seq (.w4 71008413052905726 363876830007858494 110411727226210350 241156974212746142) (.w4 105766316367882538 204145617590232742 32309495128950583 292949426502311890))))) (.seq (.seq (.seq (.w4 64954523568249050 315603819906269662 319123803532625242 65944002591919786) (.w4 68049945118312494 186690617010489350 290280289065571862 107746210641024314)) (.seq (.w4 152489818450107078 75931583744747999 71989469619489846 71005204744706770) (.w4 142641668874768522 36384521581696466 370780272596028406 64956623869483731))) (.seq (.seq (.w4 370780272598911878 141232266767402807 55528668072970038 48493696202903178) (.w4 377110131172115874 24566064090783458 128141889034584406 152495071032845102)) (.seq (.w4 110411727226210350 198934778467256206 191200736582112794 316917302507021902) (.seq (.w4 192323638386695517 345168798454685023 55249688349189334 186554870209775018) (.w4 199219990183482554 309036154 0 0))))))))
def a22 : List (Nat × Nat) := [(179,38387564065723643729158155),(35,675961203324426329139605381145),(2451,131955153985680),(242,2074217056112651241735890944328210229013766172),(258,1188499516070008904091203559584),(1959,39879436336450994449116077904607150111),(2679,2821370972751425710434324459499921777296113688),(1716,359220665157013969362052142215799785711969404430024728),(2251,9335133477918483161119),(1879,129363770485302255091474577),(2357,395131221441655213062554404305916829200038366483390495)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 494494669677781 331825842565096494 221140490604714089 331798668415012374) (.w4 219906631293011370 130256894258776062 302104334070647710 35583063283930426)) (.seq (.w4 40043777668620849 154459400255642622 129977146033775434 2182180661176942) (.w4 71988305656095114 129834402843362419 48213836368379906 40041372659945766))) (.seq (.seq (.w4 13311355818674174 51027377978442426 35405951636410502 152492996403462206) (.w4 290280289065437314 382176556222977338 331237237712331566 62698553502017106)) (.seq (.w4 54817266798232794 199219990183486510 329011092961564222 144614050739329525) (.w4 24987473403906078 1765087856102994 241156879784814694 146017315393055018)))) (.seq (.seq (.seq (.w4 325745478096104046 315603828678395434 328983982988264802 85361940423191094) (.w4 68049945121065006 199075516009613318 345023787686502794 62031270205925998)) (.seq (.w4 325739156743986981 361810310661674 50596606973912190 13303573337941186) (.w4 126884875883086838 128994422918686278 147423608134771846 40041707437234282))) (.seq (.seq (.w4 73680728784175482 104642297651726222 302104334070646914 345021833384108090) (.w4 378760851384380014 79944695227590 494267024606966 352903287466432310)) (.seq (.w4 196541932166647378 196405150215902550 104642297726440918 198938137409690310) (.seq (.w4 200627403722003994 345020291379830842 362901232618087171 71689491515174) (.w4 132223997933454882 25552369237823782 192323642798444114 104644324991899078)))))) (.seq (.seq (.seq (.seq (.w4 25581235729668806 38352093264813725 302099089833005350 100005230810338618) (.w4 390480754933171266 76636216300212058 200627403710338230 316882118337044538)) (.seq (.w4 154462445387416279 390476911233274038 76636216135323742 191200736582112790) (.w4 264525779838635574 85367815823625898 368490523494909838 326585806673349402))) (.seq (.seq (.w4 137158314230091402 264520702878877086 152495066578620074 76633767938558330) (.w4 345023787686502794 331649094997748334 39900793846045946 317996357128488610)) (.seq (.w4 129833367540016186 191201097251886262 99467309025267310 57777152072033053) (.seq (.w4 117730858318237826 350228042324315834 69175587316893790 344598976594776166) (.w4 192181036858418854 200486554558207290 147847765944899142 99477883006682978))))) (.seq (.seq (.seq (.w4 215121758609412205 33710565070282406 211117276332242 146016473508160710) (.w4 361212339787475406 68049180696581458 198934778521257990 128147318130942346)) (.seq (.w4 35681606957076286 35538674702291078 316880984489663174 99441726803651182) (.w4 390477250338038850 7811710278897470 204145617549071826 191200736582109314))) (.seq (.seq (.w4 128151153622322742 370780272531671282 88035603621062222 52153051615533738) (.w4 330525987912879790 196544255471985430 66504160695752150 36990438180587518)) (.seq (.w4 88034350572310441 279023317293796946 142501017026495514 35540126452482774) (.seq (.w4 241156025004003566 382183179011565866 101966686537229102 348116494680663790) (.w4 103659424479382586 219910484045274554 191197876030736382 363876830012970438))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78463398238164334 68050065383558022 76634755907782662 107879187072489034) (.w4 71013378191198442 205553944948614734 267757527721116346 152500173453596114)) (.seq (.w4 114352376910776366 76634755784968078 345021833551354566 334993648640265838) (.w4 144612276886111106 191198421519375794 382176530470731826 370780272573352954))) (.seq (.seq (.w4 277609202308188130 294501357107351566 35261022440466926 130966856614741918) (.w4 493811758080726 128716036249691182 267335401120795594 35539507976931298)) (.seq (.w4 196684606734803758 193026119215284274 78463398238161274 72270776989977562) (.w4 241156025004005034 345026811260119338 97608012079271478 128710302352607714)))) (.seq (.seq (.seq (.w4 23583182497024727 106613073531965658 110131154393832882 363876830184020470) (.w4 241156136676169070 152039835521067306 148136289178815506 104644552533151966)) (.seq (.w4 78147470388173510 128988225421380410 380350198471002154 103659424574938106) (.w4 80292904008621498 196123688064060410 193026119215284274 89863280827763066))) (.seq (.seq (.w4 114352578789968774 104644552509556622 290282385048799362 97640599270133278) (.w4 142501017267146709 154469330017883859 72054721288154 186836937893946422)) (.seq (.w4 148655122230878602 148834307152223954 245378720979289134 95914967101417206) (.seq (.w4 253823288050255774 75516286398832746 133351856244721774 248339181711333670) (.w4 103660575679384634 192323638499415358 193021519149339998 80857593430349482)))))) (.seq (.seq (.seq (.seq (.w4 68331652012772946 370780272837470210 51025402366105046 148693612509462962) (.w4 264274360821813350 35824268528910921 149815122942829446 259600349779660846)) (.seq (.w4 200767728849984854 141202950245392778 248057887160085054 106329489658157958) (.w4 132229396629494618 115900923112790586 73401349782048338 191202875394164778))) (.seq (.seq (.w4 196686633782678866 69458604439306290 106752552541030446 76634755827043394) (.w4 97605328947713610 72270776993652154 241156153938220498 147534616946223402)) (.seq (.w4 191201097385714722 147432562977052815 115938341027125390 128986649238638605) (.seq (.w4 148834350103078418 233841609826307294 214419505822899498 193026119215284274) (.w4 68049945121065006 302095357461858310 80856665798025274 214459277339073222))))) (.seq (.seq (.seq (.w4 71749634033373 35968193164944150 148834350103070122 262692794939149534) (.w4 186693971379952378 191201097263420950 115943821348636922 186549536109299421)) (.seq (.w4 61895385920771258 132649620469524565 125474989486050254 137297316245606538) (.w4 58337585349984522 319966681928368414 141230136184079358 196686638037012534))) (.seq (.seq (.w4 186553242729388742 191201097264862786 2182528740655259 276905308729475578) (.w4 118434769143540214 142359214428851498 345158692354590330 325316261563400854)) (.seq (.w4 198938137409690310 191201097263552026 377954139395761227 73117534246214418) (.seq (.w4 363876829949919902 370780272573877790 137157235965855775 280846152795360530) (.w4 12458207748362298 354848386521886 71848496793318 136422438))))))))
def a23 : List (Nat × Nat) := [(2357,5111476739285074716890714926817311),(1562,990414903208799561294627995793),(2337,41875549955048892357968892566840934429),(2701,359221761461647921484384162776954060874098358016679980),(2240,5111761493302983279197668436877341),(1899,76171181996211160409686173),(923,1080976621450043423),(693,76171181996210610653863967),(1460,5152356013701611613769218574770204),(1571,5152157939969488537288256367484959),(1523,41875550195237068409562694895543631903),(823,24105615585530267010597897468699368213564204846126630850256910),(439,7707939609555441560507546027499580),(38,115353747141039311905415775817445803359783579297330198932185132753034298998798),(414,234135039819802512880941347793684092010507),(2322,2599303273526668817751966229953644131685299129066077921294),(519,13031926144484085652016705869511709520761760896890381640019324381719552044),(1040,1298826199693876829337058163260691935274523516515586928772869485302896082673284711493735323163387211263551128288259850251)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 294362505107546805 297458656831932446 1765057729334322 82544785400467694) (.w4 104642297687247834 200627403721872570 131107499590618678 186553612075204854)) (.seq (.w4 124206668456993162 267759014018877334 196542108017298610 77619652187067846) (.w4 348117405178727794 196691955292507114 109883132833240430 325315247668405401))) (.seq (.seq (.w4 147563323146044854 330384606327543950 68613221397632186 68331841229360062) (.w4 114357380645332994 8666460354450898 193027158443763358 191201097261192874)) (.seq (.w4 131108285718924266 214417439909154014 76640421100849878 152491274162080834) (.w4 34840892957690931 274127316490980966 15274237519007789 274086879393422558)))) (.seq (.seq (.seq (.w4 20619728042271414 23292056614142238 2191195984167418 5421745656369246) (.w4 95914967101417206 8657440804376010 348124792794188734 115901322522596766)) (.seq (.w4 191339158920042206 370780272837465558 110411078792843502 186553242455447210) (.w4 200345890090325178 191200736582112838 267756050275051086 196542108017298610))) (.seq (.seq (.w4 329119329278334406 191201097216626782 314902099495394747 186693971564496606) (.w4 329651993348740630 259600225104888470 2182528726929546 7816628051838378)) (.seq (.w4 267754452606067082 146025226741782479 205557717003999182 196684645134830598) (.seq (.w4 186553771010366150 35968488411338262 17804003141550142 146582421543396382) (.w4 267756561398435954 186831354581160174 191200736582112442 246333961333837422)))))) (.seq (.seq (.seq (.seq (.w4 149964347398228942 68613221669604626 66220215950708954 244119797154254542) (.w4 312650016277988706 52424716675523338 329406139635273390 363882778542549594)) (.seq (.w4 110414450507717318 76637792326846350 200627403721872570 191201097085298254) (.w4 330385894800301266 381508113231843566 286333372853850257 325597560142106814))) (.seq (.seq (.w4 198943544722138706 191201097263552026 318955965535293002 62144339277316246) (.w4 49752224699582014 196541283375580318 68613319158507622 92257110932659686)) (.seq (.w4 150804107975264862 278590216950059174 352219775311646 347844193695760390) (.w4 244955413398364998 329537393896392538 294497397021156106 23580094357508122)))) (.seq (.seq (.seq (.w4 192188681978184310 196686513523463506 85363177574039602 130254751001937966) (.w4 241156025004005034 198938137238120746 71146728230424094 191201097085298254)) (.seq (.w4 330385894800301266 22205305460691182 241157506769296217 277609326946003242) (.w4 145032934679186918 88739588593754910 220334474721037906 132083702679153198))) (.seq (.seq (.w4 85363155939164790 130254751001939010 127162155723458690 330385894746170958) (.w4 22205305460691182 215121281898064473 192036979438987822 72270776966649178)) (.seq (.w4 22211867966639690 133353394055881765 215124666456804022 22168621957588530) (.seq (.w4 152494937884665006 72270776989976954 370780272569944990 345023787686502794) (.w4 72263919177290 302797851099995470 148975169194889318 248335256105192142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 233839367929535226 80861823958591026 192323638341079154 193026119215284274) (.w4 68049945121065338 241156025004001286 198938137238120746 191200736582112794)) (.seq (.w4 71146728202112622 152032349648264634 205836833932256430 370780272596028434) (.w4 80864186333963439 241156879737099986 72053636573482 133353312468015898))) (.seq (.seq (.w4 205835992225350262 266635429084204714 73681944405674234 200351129989745566) (.w4 205549272968795718 345021919196290490 85360656160727098 266667009725630350)) (.seq (.w4 266631808414057077 152492047442187986 68049945090263418 345026811144505350) (.w4 292532409833590382 33010940619855102 70383828009922 18367378543944806)))) (.seq (.seq (.seq (.w4 150804155249272478 220328495924054894 114076253613009370 196686509228232266) (.w4 85363177377179750 204141932388486022 198938137238112386 129974977090229786)) (.seq (.w4 259601612587338742 290280288887444670 188799629585126714 640811628695142) (.w4 312657266106241170 80579537278412698 10064416546819642 152066858431742986))) (.seq (.seq (.w4 2191474867118982 7814858487833466 363876830007987762 91411277346705646) (.w4 104640528121269314 198938137238112386 302099141417178650 97604736293213498)) (.seq (.w4 148134128906476230 128748476017086062 152070925684908505 271977646797564474) (.seq (.w4 363876829949661118 72270776989978862 241156025004005034 191200736582117674) (.w4 129975591040132686 141797089353961035 38079534402839002 108305144620322886)))))) (.seq (.seq (.seq (.seq (.w4 148130134432746514 103798551598006322 104644552509556622 191200736582109314) (.w4 107738514059628062 128750932788972246 260543263632465461 70383790391654)) (.seq (.w4 186688989420266598 141237991931610170 186840331015884714 145849228686336394) (.w4 280279187077405458 259594203564679290 236373234171876542 22448301675971618))) (.seq (.seq (.w4 312658137939378526 2181433268443814 329115159853998982 200627403721872570) (.w4 186836938036945290 137155513684892883 380773690745882442 259594800580071110)) (.seq (.w4 350932807838016614 109716384896977630 128002994147628762 68612452665726270) (.seq (.w4 347832966934891454 204145617580791318 126041216400564618 242850187763586518) (.w4 242987927319420986 241156153853021174 72270776989985066 345020931382782162))))) (.seq (.seq (.seq (.w4 369087792352692354 377958786550402354 144472978440657682 128986627553041698) (.w4 363876830071555130 106751903980522314 95923393838386586 77622563955222262)) (.seq (.w4 327858602823845790 109716384896977630 73678469789978110 198939851080270070) (.w4 196686870006404278 250727840740090250 110411753023281914 97612668843788174))) (.seq (.seq (.w4 241157614119749762 345021833327094058 122206120880578618 270715196834130170) (.w4 194859627757251062 24279456811126798 193032569918918226 80856974981533214)) (.seq (.w4 73441099865329150 147703996185780353 299842281980371746 191201097421754478) (.seq (.w4 7498788625518278 30751457157251082 98309643322073218 147989422732289358) (.w4 137296057944047986 4190993459454 0 0))))))))
def a24 : List (Nat × Nat) := [(2237,23021081742072574675081050932757370558108282339339),(889,1188499515922443958148073201809),(693,9298239989771803058207),(914,8855360498868990271519),(695,411596499200036974535921693823716161729269523129942150),(2287,980892189159560551358027169428072485167026517694495178763),(2329,190081260680001214040378563647241302841903147674451984),(2513,8855360488972646473759),(521,517465828930982567532789752256574629773522232561801720351572484033606628039109707853371654189),(975,91394872579460384369748144585958401581335669583179305282997065127951261035193336331021611923360467707760175186402067729323524107)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 363876830009036605 191201097192115162 80857533305523742 370780272598912066) (.w4 191336522018654886 348117405178726558 147813738139293142 256356335197298438)) (.seq (.w4 369088016819230962 55248438636649342 316317974382837762 137296251174586186) (.w4 353748133148428326 77619712304555110 8657457984244390 347844215232203710))) (.seq (.seq (.w4 242987278894180006 80861098143590610 133070583157300182 192464384576916182) (.w4 101688726026393046 82544931433285558 122515567866350554 204143701918943118)) (.seq (.w4 370780272569944990 199219990183482550 191200736582112830 129974977090227742) (.w4 250726535211814155 150768138933574342 92114625398768562 129408719709079158)))) (.seq (.seq (.seq (.w4 198379559678581030 118151954020638886 69172988826681778 335591777241211302) (.w4 343058251789181622 56374939837858038 149956616360363226 316317450311630862)) (.seq (.w4 151789807216165554 192464380312232070 193026119059576270 104644552563558446) (.w4 186553667931151046 199219990183482554 302099141417309758 133071227460591674))) (.seq (.seq (.w4 68049945116348642 117447631255177222 223882126324861058 7671913521291973) (.w4 325889519134379702 186549544447583006 65695345352447162 117314951122324881)) (.seq (.w4 370780272615689926 291537717872463351 149261042109972774 13020221416476150) (.seq (.w4 128988603301695514 108307979338581986 223847178072434942 133078661965615330) (.w4 193026119215284274 68050314491661274 241156879795161094 191200736582117674)))))) (.seq (.seq (.seq (.seq (.w4 117447631029341726 314876313848973442 152070852677141802 302093257266889954) (.w4 212795269420346 128989977855198742 2182773506644990 151930445906641918)) (.seq (.w4 200627403721871598 129976905479561610 104648851909314558 73678414109022918) (.w4 117453592390207374 326445317189111350 345168266025570258 55239466367255946))) (.seq (.seq (.w4 109990382395661342 279999932789761838 196551269368144714 196405150215902550) (.w4 68049945163666902 241156879726348294 199219990183487786 128006580642587018)) (.seq (.w4 345020291422160894 194717417164017207 196121596395858438 1770533920380374) (.w4 72270776955775078 117455963216219766 68612195091123767 348124264276102762)))) (.seq (.seq (.seq (.w4 352903751151193774 88456614642258018 219906231964475158 196123559274943954) (.w4 193026119059576270 72270776989976622 370780272596031146 71991157457363002)) (.seq (.w4 128046459214957834 215121281898710241 146580780870475514 294883326843229522) (.w4 328702439504809554 2182988028642530 191201097219509066 7248192272175038))) (.seq (.seq (.w4 316448420837261314 150804644876190686 276481491086936858 241156879864899818) (.w4 302099137122609450 137713829351462202 132086129405630019 213296638075677502)) (.seq (.w4 10064119890780290 204143465808210022 302093085427040478 145031985493775674) (.seq (.w4 146584212444613070 137715568825276594 80293840344516850 85359625406582330) (.w4 152497927070353294 370780272617785594 49715757327001166 319122811099747498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 345168455091823506 186689599050679690 43318041752966678 151785619682696001) (.w4 128988603304707914 193023744091687462 10071666235870918 200485192914632706)) (.seq (.w4 191201097261059702 128144586468560966 117450087700963386 137713837884770682) (.w4 129973520907045106 370780272617785594 319131528877811278 129692552744871514))) (.seq (.seq (.w4 253261180131679042 133077777436315310 10064416464769170 200485192914632706) (.w4 101686123341353030 80576539391240090 128004656302196970 196543868999895038)) (.seq (.w4 196405150215902550 152500173272585686 91411277246436718 104642297651726222) (.w4 186558856130922626 302099094171227322 91454712349270074 1766015490140701)))) (.seq (.seq (.seq (.w4 370780272596035686 128994469228678686 236232510858792622 196120965288236446) (.w4 152500173272585686 130254751001937966 79871847069191070 143624799792732870)) (.seq (.w4 378550998234761766 221736386235407389 79317147658291174 105766316367874970) (.w4 196686474867844774 130258436359389234 127162447597344426 370780272572959766))) (.seq (.seq (.w4 145000740672833530 71144915771523762 104642259166890018 370780272572960286) (.w4 194713675114973178 108863640615725574 130967548230568158 325877669359854294)) (.seq (.w4 73679956012112966 91413381908336334 110410898411431502 290275723397236622) (.seq (.w4 128855682848041479 73258335980946638 75512004088113654 196543156279117926) (.w4 82544656825647154 104642297689213434 79316271482347914 370780272599959774)))))) (.seq (.seq (.seq (.seq (.w4 105766316367874042 204145617590232742 493915088817802 127167958180111406) (.w4 345024749613025326 68049945093019210 143631465378678790 55239466505144870)) (.seq (.w4 146545653279435270 329545829225929714 20761522091790558 55380203815511634) (.w4 130256447803164194 199219990183480222 79871846976921994 222721145149135558))) (.seq (.seq (.w4 254667854851151434 91413381819345494 68048824106559054 173857535021221894) (.w4 32018738688369326 175293878406419298 175716112346714994 176701300555977614)) (.seq (.w4 178108718370067366 174731065895490514 174027395629519858 173323725366825986) (.w4 172760792592749586 172197868408607778 171634944224465982 170931261077263446)))) (.seq (.seq (.seq (.w4 170364415587719130 169950174581424130 169802182892916330 182470755868026550) (.w4 169385450718433498 298016057627969706 222156369588588134 216955142843341222)) (.seq (.w4 141801392657205218 68611628033583622 130966856614742978 259731475286135554) (.w4 6404017454253274 254674430176198818 71850381400673998 175863129015257310))) (.seq (.seq (.w4 1765092155265010 184019873275258982 152495071141238530 110411817420523566) (.w4 200764232667958398 186553006442223174 196123387466421614 182050171222954990)) (.seq (.w4 200345258727773722 370780272569944990 168256810709226174 199219053869340146) (.seq (.w4 345021833384108090 79307976805550630 219201865902262174 129690057265981094) (.w4 78322798124533906 75965376544973870 0 0))))))))
def a25 : List (Nat × Nat) := [(893,691495977704279324034719541369005495722147),(307,10425737930602908244123580736184331),(649,131955153985567),(1582,9736190497622390982496869842927624),(1196,1080976623397003328),(539,419659502550430923053117103497012293367793686455517316682777393344580696646281782719886360592)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 217089820028635245 204145617590224890 241156978507713438 241547340516763946) (.seq (.w4 267339584490121694 217091941689399402 110134220850400810 1762510763010618) (.w4 73681965843687526 110411817444116662 104644552509556622 290282385048799362))) (.seq (.w4 168404067885983310 198230438469209083 15139813419188226 325886143290082722) (.seq (.w4 142641750175720166 344462684417494734 141241706845378746 73680728851550114) (.w4 130254751001939010 370780272569944990 199219990183482954 127162155712455050)))) (.seq (.seq (.w4 168404067885983310 194018200589732859 191197717145262650 104642297923305522) (.seq (.w4 71850368653662918 68611945884616862 193027467820338110 347133556063311530) (.w4 350365979524408894 132230599407502882 43708565885883786 196540652263505934))) (.seq (.w4 370780272596029046 127871671332577674 253298421645774542 148831579770529417) (.seq (.w4 380206390094796602 241159680106764222 73678680193706282 72270776989977562) (.w4 200627403607838326 345023787686502794 132226940147272230 307441058382124615))))) (.seq (.seq (.seq (.w4 36803615590392878 298163061538099210 74948835345898482 77619145150113514) (.seq (.w4 348120098157823902 193027467679175998 370780272596031146 127167958062017134) (.w4 200768824048814074 290281598930328606 69456199021561986 191372453455529870))) (.seq (.w4 380210006618607625 43699005470212806 253262949425423062 152500706054311630) (.seq (.w4 106751633397582202 104640528121269314 200773342454810754 91419527917543482) (.w4 133348785552526299 107321910602958042 313820729976229514 255654052209566781)))) (.seq (.seq (.w4 241156879788091626 255689197870852394 106327458189875785 32300217931865274) (.seq (.w4 14007557219880922 255653609991643682 325877669324456234 71991127445545702) (.w4 347832958022779886 219906687117370070 241156879960969186 193027158443764010))) (.seq (.w4 191201097261192874 65943207862767155 143061853908045518 73680728851549146) (.seq (.w4 76633767938559042 382175439531483194 125753340771275442 307449948956987366) (.w4 140811145017885150 233558262200205314 132083689828591186 278172003042534934)))))) (.seq (.seq (.seq (.seq (.w4 88316001744003814 347839413418004050 143064061729253030 108725986950059738) (.seq (.w4 196543194682037962 152495071028909398 122515151220315502 204143701918943118) (.w4 370780272569944990 199219990183482550 191200736582112830 168404067885983310))) (.seq (.w4 142922950510677403 128988135100189570 108723049411448838 103798551598012106) (.seq (.w4 76634755784968078 191200736582112790 241157425140273122 382175439531485482) (.w4 129831532474110642 24559772195036258 132091754644875886 142927361429409794)))) (.seq (.seq (.w4 76633767938558330 168404067934085178 122514421082034082 91419528144427718) (.seq (.w4 142779163695161015 279023317118553706 276620282895601670 143063954155441030) (.w4 128143920616245490 241158825581153690 199075516030331178 91419528069453342))) (.seq (.w4 213287665759326899 35969021939089646 140811677796859966 144330690329512938) (.seq (.w4 65374584367819322 363876830012968654 104644552563561838 191201097263289526) (.w4 370780272732082178 352903287476758631 368946025244856226 325459807723003670))))) (.seq (.seq (.seq (.w4 192323642798450790 104644324991899078 250728235877081482 324164726111410886) (.seq (.w4 144327434639320214 109993762544357070 344037156239641270 142927116452829154) (.w4 192323638454724710 80859522054556574 192082802548874198 52707342886831905))) (.seq (.w4 198941680598983830 186729160134956214 186688735799742517 79312165451793998) (.seq (.w4 348117405178726838 147566437101014666 302099248787951710 370780272573879610) (.w4 98874499166865402 101128188720941522 236233795051523130 116041076562663582)))) (.seq (.seq (.w4 68611628041178010 130966856614742978 196405163224802070 130254939981813206) (.seq (.w4 191201097175471786 126175657355708666 200768824048815598 192040183718944458) (.w4 241161337860589614 72270776989985066 290281598930326194 193061303428253826))) (.seq (.w4 343049313700882001 198933150904948770 200381113117382170 142507476713415741) (.seq (.w4 200344356945332690 192323642798445934 130258547872568774 71852322799815582) (.w4 66949214 0 0 0)))))))
def a26 : List (Nat × Nat) := [(1378,2942690789807276182458388534571342233980671155597660635144),(2229,79758182984307571958578305958198976560),(1196,131955154223267),(1364,43849822023888250448813808290759220167932125978654),(1047,104502195547396839253532847773724455282150203361604241558167978014),(702,1064686770913318042229437218862),(1423,4868095255914022047343755403829259),(510,741126821808389900195321267202570338438982950581484832396984708252315503416647710)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 45 then (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc476a0ed21c72380c6cf0d9c1b1836206c10d1219522a3c5398a5c14b4291c51f09181224236044388200e4e1bb433505b10a70145023c044c08140acc14f81fc038c036000c0014 else 0x28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b) else (if page < 3 then 0x29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b else (if page < 4 then 0x29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b else 0x2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb))) else (if page < 8 then (if page < 6 then 0x2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b else (if page < 7 then 0x2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b else 0x2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b)) else (if page < 9 then 0x2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb else (if page < 10 then 0x2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b else 0x2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b else 0x2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb) else (if page < 14 then 0x2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b else (if page < 15 then 0x2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b else 0x2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b))) else (if page < 19 then (if page < 17 then 0x30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb else (if page < 18 then 0x30a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182a305260a0c1318253048608cc1118213040607cc0f181c30366068c0c9818302e6058c0a981430266048c08180f301c6034c06180b else 0x3130625cc4b189431266248c489890311e622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3c987830ee61d8c3a987430e661c8c38986f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185e30ba6170c2d985a30b0615cc2b185530a8614cc291851)) else (if page < 20 then 0x31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c2318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1315e62b8c5698ac315662a8c5498a8314e6294c5218a331446284c50189f313c6274c4e189b else (if page < 21 then 0x323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de else 0x32bc6574cae195b32b46564cac195632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f else 0x33be6778cee99dc33b66768cec99d833ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f) else (if page < 25 then 0x3440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e0 else (if page < 26 then 0x34c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a21 else 0x35426a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a61))) else (if page < 30 then (if page < 28 then 0x35c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa0d539aa6354a6a90d519aa2 else (if page < 29 then 0x36486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835cc6b94d721ae3 else 0x36ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b25)) else (if page < 31 then 0x374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b66 else (if page < 32 then 0x37d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a66f48de89bd0379e6f38de69bcc37966f24de41bc7378c6f14de21bc337826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6 else 0x3850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be9)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7110e219c41388070ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c29 else (if page < 35 then 0x396072bce571cad395872ace551ca9394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c70 else 0x39ea73d0e799cf239e273bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce651cc93990731ce631cc5398872fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1)) else (if page < 37 then 0x3a7274e0e9b9d363a6a74d0e999d323a6274bce971d2c3a5674a8e949d283a4e7498e929d243a467480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf6 else (if page < 38 then 0x3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a else 0x3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a))) else (if page < 42 then (if page < 40 then 0x3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba else (if page < 41 then 0x3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa else 0x3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a)) else (if page < 43 then 0x3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a04f401e7f3cfc79f4f3e1e7b else (if page < 44 then 0x3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27b9cf731ee53dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc else 0x3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe)))))) else (if page < 68 then (if page < 56 then (if page < 50 then (if page < 47 then (if page < 46 then 0x3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e else 0x3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e00fbf9f7e) else (if page < 48 then 0x3ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf else (if page < 49 then 0x407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a000 else 0x40fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04440868109020a040))) else (if page < 53 then (if page < 51 then 0x417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a080 else (if page < 52 then 0x420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0 else 0x428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101)) else (if page < 54 then 0x430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141 else (if page < 55 then 0x438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181 else 0x440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1)))) else (if page < 62 then (if page < 59 then (if page < 57 then 0x448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201 else (if page < 58 then 0x450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241 else 0x45808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281)) else (if page < 60 then 0x46028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c1 else (if page < 61 then 0x46848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231a46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a302 else 0x47088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146de8db91b6a36c46d68da91b4a36846ce8d991b2a36346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a22343))) else (if page < 65 then (if page < 63 then 0x478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e211c32385 else (if page < 64 then 0x480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7 else 0x488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407)) else (if page < 66 then 0x490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447 else (if page < 67 then 0x498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b491492252442487 else 0x4a1e9439286a50c4a129421283a5064a0a9411281250049fe93f927e24fb49f493e527c24f749ea93d1279a4f249e293c1277a4ee49da93b1275a4e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7))))) else (if page < 79 then (if page < 73 then (if page < 70 then (if page < 69 then 0x4aa8954d2a925514aa0953d2a7254d4a98952d2a525494a9095192a2a5434a8495052a0253c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca5184a2e945928aa5144a269449288a510 else 0x4b2a96512c9a5924b2296412c7a58e4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95ad2b525694ad0959d2b325654ac8958d2b125614ac0957d2af255d4ab8956d2ad25594ab0955d2ab2555) else (if page < 71 then 0x4baa97512e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a64b4a96912d1a5a24b4296812cfa59e4b3a96712cda59a4b3296612cba596 else (if page < 72 then 0x4c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca97912f1a5e24bc297812efa5de4bba97712eda5da4bb297612eba5d6 else 0x4caa9951329a6524ca29941327a64e4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba616))) else (if page < 76 then (if page < 74 then 0x4d2a9a51349a6924d229a41347a68e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a6664cca9991331a6624cc2998132fa65e4cba997132da65a4cb2996132ba656 else (if page < 75 then 0x4daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba696 else 0x4e329c6138ba7164e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c1138127014e009bfd37f26fd4df69be937ca6f84dee9bd937aa6f44de69bc9377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d6)) else (if page < 77 then 0x4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6c9cd539a27334e649cc1397a72e4e5a9cb1395a72a4e529ca1393a7264e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a else (if page < 78 then 0x4f3c9e753ce279b4f349e653cc27974f2c9e553c9a7924f229e413c7a78e4f1a9e313c5a78a4f129e213c3a7864f0a9e113c1a7824f029e013bfa77e4efa9df13bda77a4ef29de13bba7754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d else 0x4fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f153e227c34f849f053e027bf4f7c9ef53de27bb4f749ee53dc27b74f6c9ed53da27b34f649ec53d827af4f5c9eb53d627ab4f549ea53d427a74f4c9e953d227a34f449e853d0279f)))) else (if page < 85 then (if page < 82 then (if page < 80 then 0x504aa091411a8225042a08140fa81e5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fe93fba7f64fea9fcd3f927f04fde9fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e0 else (if page < 81 then 0x50dca1b5436286b50d4a1a5434286750cca195432286350c4a18542fa85e50b8a16942ca85850aea15942aa85450a6a149428a850509ea139426a84c5096a129424a848508ca11542228435084a105420283f507ca0f541e283b5074a0e541c28365068a0cd41928315060a0b9416282a5052a0a1413a826 else 0x5166a2c9458a8b0515ea2b9456a8ac5156a2a9454a8a8514ea299452a8a45146a289450a8a0513ea27944ea89c5136a26544c2897512aa251449a8925122a241447a88e511aa231445a88a5112a219442a8845106a209440a88050fea1f943ea87c50f6a1e943ca87850eea1d943aa87350e4a1c5438286f)) else (if page < 83 then 0x5206a409480a8ff51faa3f147d28f951f0a3dd47b28f451e4a3c1476a8ec51d6a3a947428e651caa391471a8e251c2a38146fa8de51baa37146da8da51b2a36146ba8d551a8a349468a8d0519ea33946628cb5194a32546428c7518aa311461a8c25182a30145fa8be517aa2ed45d28b95170a2d945aa8b4 else (if page < 84 then 0x529aa5314a5a94a528ea5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949c2937526ca4d549a29335264a4c5498292f525aa4b1495a92a5252a49d49329255248a48d4912921523ea47948ea91b5232a46148ba916522aa45148929115220a43d487290d5218a42d4852909520ea419482a904 else 0x5334a6654cc2997532ca6554ca29935324a6454c8298f531ca6354c6298b5314a6254c42987530ca6154c229835304a6054c0297f52fca5f14bda97a52f2a5e14bba97652eaa5d14b9a97252e2a5b54b6296a52d2a59d4b3296552c8a5854b0295f52bca5754ada95a52aea5554aa295352a4a5454a8294f))) else (if page < 88 then (if page < 86 then 0x53baa7714eda9da53b2a7614eba9d653aaa7514e9a9d253a2a7414e7a9ce539aa7314e5a9ca5392a7214e3a9c6538aa70d4e129c15380a6fd4df29bd5376a6e94dca9b8536ea6d54da29b35364a6c54d829af535ca6b54d629ab5354a6a54d429a7534ca6954d229a35344a6854d0299f533ca6754ce299b else (if page < 87 then 0x543aa87150daa1a5432a86150baa16542aa851509aa125422a841507aa0e541aa831505aa0a5412a821503aa06540aa811501aa025402a8014ffa9fe53faa7f14fda9fa53f2a7e14fba9f653eaa7d14f9a9f253e2a7c14f7a9ee53daa7b14f5a9ea53d2a7a14f3a9e653caa7914f1a9e253c2a7814efa9de else 0x54baa97152daa5a54b2a96152baa5654aaa951529aa5254a2a941527aa4e549aa931525aa4a5492a921523aa46548aa911521aa425482a90151faa3e547aa8f151daa3a5472a8e151baa36546aa8d1519aa325462a8c1517aa2e545aa8b1515aa2a5452a8a1513aa26544aa891511aa225442a88150faa1e)) else (if page < 89 then 0x56e2abd99912b2b562cc2419ad33495746d6c59f5332e5602c455a5b35a26b10c4d9a63b0af6b5cc161ae5b20a6b60ae399e630356068be696252b836302b15569635ce6b90b139565aa815500a9e153baa7654eaa9cd538aa7054dea9b9536aa6c54d6a9a9534aa6854cea999532aa6454c4a98152faa5e else (if page < 90 then 0x63d2c069a8baf4d646aba21adb321a62e6cf0da2b2b7258b4b0659472f7f67b6b2a1897ab745604b05d59e34a16b58c1197a4aeab5d58bcf1620ad3b59becdd5a5d2e105d88b30d61f33295c08bda572fae625d68cc75a6cb54d6376c9016c5303665dcb5058a1accc64ccccc99f12af569a2d5598f3b1fc else 0xb3a183cada85e02c0f97cb339f6098c4616b9ac1d5ccecf656d0b3a75910b285a05b104683eca45a3eab0d573aad4589dab4e675ac7d95a5ad2965f0b429adfabed58a0d6e171f31976adab3ad921b54966d6b6e593b311d68e0ca898bdb535601cd0e18eeaf256afec7b59fd2c53)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10986 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10986)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 59, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5819) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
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
