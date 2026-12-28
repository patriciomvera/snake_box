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
def prevDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3a00dd03700db03680d903600d703580d503500d203440d0033c0ce032c0c803140c403040bb02d80b502c80b102bc0ae02b40a702940a1028009a01bc06e01b0068018c0620184055015004c011c046011404000fc03e00f403c00ec02f00b802c00ac02a006c01a00640180058014 else 0x67c19a0664198065c1960650193064818e062c18305e017705b816c05ac1660590161057815a055c14e0528144050413e04f413b04e013704d413404c413004bc12e04b412c049c1260494124048c120047811b0468119046010d043010b042810904201070414104040c10204040f5) else (if page < 3 then 0xa4c28209c026f09b82690994264098c262098025e09682590954250093824308fc23a08e023508d0232087021b0864216083820b082820107f81fc07e01f407cc1f107bc1ee07b41ec07ac1ea07901e307881e107701ca07241c8071c1c607041c006fc1be06f41b106981a506901a3 else 0xc002fe0bf42fc0bec2fa0be42f10bbc2ee0bb02eb0ba42e80b9c2e60b882df0b782dc0b5c2d60b502d30b442cf0b342cc0b2c2ca0b242c80b1c2c60b142c20afc2be0af42b70ad42b40ac82b10ac02af0ab82ad0ab02ab0aa02a60a942a40a8c2a10a8029f0a7829d0a602970a58294)) else (if page < 6 then (if page < 5 then 0xf303ca0f243c60f083c10f003be0ef03b90ee03b70ed83b50ed03b30ec83b10ec03ae0eb03ab0ea83a90e7439c0e683990e603940e2c38a0e243880e1c3860da03660d943630d883610d8035f0d783510d4034f0d3834d0cd83350cd03300cb83160c503130c183050c103030c08301 else 0x11ec47a11e447811d847511d046d11a445f1144450113844d112c449111044210fc43d10ec43a10e443810dc43510d043310c843010bc42d10b042b107841c106c416103440c102c40a10244080ff03fa0fe43f80fdc3f60fd03f20fc43f00f9c3de0f703da0f643d80f583d20f3c3cd) else (if page < 7 then 0x14e05231484520147c51e14745191460517144c50f143850d143050b1428509142050514104fe13b84ed13b04eb13a84e913a04e413884e1135c4cd132c4ca13244c613144c213044c012fc4be12f44bc12ec4b912e04b712d44b412b84ab12884a112804981250490123848311f847c else 0x18cc63218c463018bc62e18b462c18a862918a062618905f717d85f517d05f317c85ee17b45eb17a05b616d45b416cc5b216c45af16b85ad16a85a916a05a7169859a1664591164058f163858d162c58915fc57a15e457815dc57615cc56c15ac56a154054b1528546150053e14f053a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1b706d61b546d41b386cd1b306c81af86bb1ae46b71ad46b41acc6b11aa86a81a9c6981a586941a4c6921a3c6891a186841a0c68119f067619d467419cc67219b866c19a06671994664198465f197865d197065b19686591960657195865519506531948651193c64d193064b1920647 else 0x1ef07ba1ee47ad1e7c79c1e5c7961e507921e4478d1e3078b1e287871e147841e0c7821e047801dfc77e1df07791ddc7761dd07631d887611d8075f1d587351ccc72f1cac7271c907221c7871c1c647151c507131c487111c2c70a1c247071c006f01bbc6ee1bb46ec1b986e41b7c6de) else (if page < 11 then 0x21c086f218c8622184860217c8492120847211884520d482b20a882920a08262094824208c821207c8071ffc7fd1ff07fb1fe87f91fe07f71fd87f51fd07f21fc47f01fb47eb1f707db1f687d91f607d71f587d31f487d11f407cf1f387cd1f307cb1f207c71f187c51f107c31efc7be else 0x25989652590962258495e25749592560951253492f24b892d24b092b24a891e247491c246c91a24649182458914244c912242c909240c90123f88fd23ec8fa23e48f823dc8f523b48e623948e4238c8e023748db23688d923608bf22f08bb22d88ac22a88a922a088e21d087321c8871)) else (if page < 14 then (if page < 13 then 0x28e0a3728d4a3328c8a3128c0a2f28b8a2c28aca2a28a4a28288ca22286ca162848a112840a0f2838a0d2830a08281c9ff27f89fb27d89f527c89ef27b89ed27b09e2277c9dd276c9da27649d8275c9d527509d227389cd26d89b026b89ab269499e25f897d25f097b25d497125a4967 else 0x2d04b3f2adcab52accab12abcaad2aa4aa72a94aa32a84a9f2a74a952a4ca912a3ca8e2a34a8c2a2ca8a2a24a862a14a842a04a8029fca7e29f0a7729d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca64298ca622980a5b2968a58294ca512940a4e2934a492904a4028eca3a) else (if page < 15 then 0x3088c1e3068c173054c13303cc0d3024c073014c033004bff2ff4bf92fdcbf52fccbcd2f2cbc92f14bc32efcba32e84b9f2e74b9b2e64b952e4cb912e3cb8d2e2cb892e14b812dfcb7d2decb792ddcb732dc4b6f2db4b6b2da4b672d8cb602d78b5c2d64b572d54b512d3cb4d2d2cb47 else 0x43c90ee439d0e443890d9433d0c542f10b642d50b042bd0ae42a90a942a10a642950a2327cc9d325cc95324cc91323cc8d322cc89321cc85320cc7531ccc7131bcc6d31acc673194c633184c5f3174c593154c51313cc49311cc45310cc4130fcc3d30ecc3730d4c3330b0c2a30a0c24)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x489521c485520b48111fa47d11eb47991e5476d1d8475d1d547391ca47251c246f91bc46cd1af46ad1a9468d19d466d196463d18d4621182460117945d517145c116e45ad168458d162458115c4561154454514d4525145450513b44d913144b51264491119445d10d442910643f90f3 else 0x4ec53ab4e9139c4e4d38a4e0937f4df53734dc936a4d993624d613544d293464cf53394cc132e4ca93224c8131e4c613144c293074bfd2fc4bd92eb4b992dd4b6d2d24b2d2c84b092b94ad92b04a9d2a44a8529a4a5128d4a1d28149d927149a92654979258495124a491123f48ed236) else (if page < 19 then 0x516545751554535149451514144f513944d513144a5125448511d4455111443510944150f943850d943550d143350c943050bd42e50b542c50ad42a50a542850954245089421508141f507941d504d4125045410503d40e503540250013ff4ff53fc4fed3fa4fe53f84fdd3f24ee93b6 else 0x55d957455bd56a55a1563557955c556d55355495475519544550d53c54dd53454b552b54a952954a15195461517545951554354ef53b94ed53b14eb53a94e953a14e753994dd53714db53314be52e54b852dd4b252c14a4527948a5225487521147f51f147051b946c519d4665195464)) else (if page < 22 then (if page < 21 then 0x5b9d6e55b916e25b816df5b3d6c55af56ae5aa96a15a7d69d5a716895a0167a59e166a59796595959654594d652594564f59356475919643590563958d56295891623583160b58255fe57d95dd57455ce57215c656dd5b056a15a2566d592564158c562d58a5625581560157f55f5578 else 0x6161855615184460dd83460c582f60b982a609d82660918135fbd7e85f997df5f657d25f3d7c85f157c15ef57b95edd7b65ed17ab5ea179b5e697975e317725dad7695d697525d457405cd172d5c997245c597135c3970d5c2d70a5c257055c0d6fb5bdd6f55bd16f35bc16ea5ba56e8) else (if page < 23 then 0x66ad9aa66919a36671993662998965dd97665d196c65ad95c656d95a655d9566555953654994f653994d650993e64f193664c99226461914644990d642990963fd8fe63ed8fa63cd8ee63958e4637d8da63658d563398cd63258c1626d894622d88361fd87a61d1864618d85d616d85a else 0x6df5b7b6dc5b6e6d85b516d11b406ce9b286c95b236c81b1c6c6db1a6c65b186c35b076bd5ae56b81adb6b61acc6b1dab46ac9aac6a71a8d6a19a8069e1a7769cda7269bda6e69b5a6c69a9a696985a5f6979a596951a516901a3868bda2a6895a1c685da0367dd9eb67459bd66dd9b4))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x75d5d7475c9d7175c1d6d75b1d6b75a5d60757dd587555d517541d4b7529d437509d3f74f9d3d74e9d3874d9d3474cdd3274c5d2d74b1d2b74a5d22744dd107431d0073ddcf173b5ce77271c8f7201c707191c617155c4270b5c2c703dc0a7021c037009bea6f65bcf6f1db9e6e15b80 else 0x79f9e7d79e1e6f79b5e687995e567955e4978fde3a78e5e3578c1e27786de1a7851e097815dfe77e9ded7791de37779dd87759dd57751dce772ddc8771ddc6770ddc27705db676d1db176bddab76a9da77689d9e7675d9c765dd967655d94762dd877619d85760dd8275f5d7c75e1d76) else (if page < 27 then 0x7fb1fe67f89fde7f49fca7f19fc27f01fbf7ef9fbb7ed5fa87e9dfa47e8df8d7e2df837e05f697d69f597d61f577d51f537d45f4b7d11f417ce5f367cd5f337cc9f157c51f137c09ef07ba9ec97afdebe7acdeb27ab9eac7a95e9c7a6de9a7a59e947a4de917a35e8b7a09e817a01e7f else 0x86c61a6860e17f85ea17185c2166855214e853214384fe12b848a121847e11a8456111843610a842610783b20e4838e0c983160bb82e20af82ae086820607e81f207b81e207381ba06981a206681960608162057815a054812e04980de03480ce02f80b202880620117fe5ff17fb9fed)) else (if page < 30 then (if page < 29 then 0x8e1a3858e0237a8dde3768dd63688d963598d5e3508d3a3428ce63348cca3308cb232b8ca63228c7231b8c4e3108c3a3098c223058c0a3008bda2f48bba2ed8bae2e38b862c68a2e28a89a225d896625789522528942249890a228887621b884a1f4878a1e0877a1dc876e1d6873e1ce else 0x936e4d993624d593524cd93224bf92c64a3926a498925e493924a48d9222485920e48191e647591d246a919e4669186460916e459916245790f643490c242b90a641d9072418902640790164028fc23cb8f0a3c08ed63b28eb63a78e8639b8e623978e5a3958e4a3918e423898e22387) else (if page < 31 then 0x96aa5a696925a3965a590963e58d963258b962a589960e57f95fa57995e257495ce57295c2569958655f9572557954e54c951654194f653894de53694ce53094be52c94aa5299492520947a5179452512944650e943250a9426508941a50193f64f593ba4eb93aa4e9939e4e6937a4dc else (if page < 32 then 0x9a3a68d9a326899a226869a126829a0668099fe67e99e267399ca66d99ae669999665b9966656995264f993a64b992a6499922646990e63e98f663c98ee63598ce62e98a2627989a621987a61d986e61a9866617984a610983a603980a60097c25ef978e5e1976a5c396d25b096ba5ad else 0x9cf27359cae7169c3e7039bfa6fa9b5e6d59b526d39b4a6d19b426cf9b326cb9b2a6c99b226c69b166c49b026be9af66bb9aea6b89ade6b69ad26b39aca6b19abe6ae9ab66ac9aae6aa9aa66a89a966a49a8a6a09a626979a4e68f))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2100 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 52, refAt (2048+i.val)<10045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2100) : refAt i<10045 := by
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
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4991, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2100) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4991, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129127051447443661 170925780813684934 51018553015864658 211324367482061866) (.w4 171774345980485190 140952307801825479 295200882811412286 211324367482061866)) (.seq (.w4 171774345980485190 492901364572359 38073431268589782 197244004507650878) (.w4 63122887486413254 294638095930957782 140955936956547166 37506624673482474))) (.seq (.seq (.w4 125333762131428778 138984718774898562 174593175963112174 273246005403816722) (.w4 65094294619234038 120965801892842002 49334410379726250 51868355102316518)) (.seq (.w4 47922624622824850 230318065986240514 164171493542265914 172901225136460350) (.w4 171775432607080006 194965624122707282 106329949349284062 68195651848046350)))) (.seq (.seq (.seq (.w4 94795449461966682 172619763044652026 172479029851394806 65412989881750318) (.w4 247493901989911445 29767973806604550 130678685960569210 170929929701755710)) (.seq (.w4 174590178177785414 65411460824109842 164320034973620625 121672886844065602) (.w4 123778850969519939 230322966450216658 39759897610095422 65376375241511486))) (.seq (.seq (.w4 121672800853368390 63264269381830467 194009864070303086 17246911521951518) (.w4 168396135044552698 38210230280586622 230318044511405114 164316027771225514)) (.seq (.w4 171070130156015462 174590178170704690 65408432872166162 120965801913687797) (.seq (.w4 136169440694963626 215962202215220602 49474366199104962 38070656683803986) (.w4 174449393343076590 39763350560640338 164318046403757482 171774337390550598)))))) (.seq (.seq (.seq (.seq (.w4 119137099309553659 171209330045556030 179765430058291962 99856475837630686) (.w4 245102807852452362 94795449461966738 171634634986426142 176841930646688550)) (.seq (.w4 176138213143548690 167129497646964943 226383059847025546 71590707004798) (.w4 28499863248241194 230318044503417038 164316023592125866 171074030054608778))) (.seq (.seq (.w4 174449436394462790 119983951096517474 352446291214974 168392926700569118) (.w4 164316027781716370 295517202796319582 47921714116367025 35959529933963270)) (.seq (.w4 93247288943414610 26251636959288215 247490685294551242 130680403685081978) (.seq (.w4 272684099952779470 22451291012272990 122233732100065226 104921723960367078) (.w4 295311457753436978 170929491520725158 104921723946078994 78463844975681751))))) (.seq (.seq (.seq (.w4 243268766593648978 133919762509010754 120967846360845830 295346323327884182) (.w4 171916238811763450 64952530683630494 79168039156779154 70165933772441354)) (.seq (.w4 123751020573297354 170933262574362482 64952530683630354 214526700561827586) (.w4 129411013277584490 38074595400159022 352232451277362 168393545175865686))) (.seq (.seq (.w4 39759897618487698 295628120317170234 105907723999317394 197252177814816514) (.w4 62284282200135674 172901242316459446 174590178079088198 37404649150029750)) (.seq (.w4 129411013307340753 35085440898240302 130256400218653430 282433658771279214) (.seq (.w4 248480653818269117 204284121714461946 53133506586673198 38493345908589626) (.w4 228205848117444666 122238125917930842 90566714998332974 97181415503890230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 281407809962968834 171071633394570726 171775428311978802 294213276485356882) (.w4 37515549361505386 174593175956953490 212744956974767 29911855435417026)) (.seq (.w4 119984032597220286 51018553009963646 174589868893602858 65378797687184279) (.w4 37371045419883414 292954069496701126 295730882894569602 197252177825964242))) (.seq (.seq (.w4 138700456294682486 109849854223684370 120683210286893462 35396550164024690) (.w4 185003158634830714 105907625079936998 130676684289936074 281407809962707898)) (.seq (.w4 171634596331328998 295659520923996978 179935316360370129 172619745818379130) (.w4 172479029851394806 220330028337697582 171071629199479546 168363812307014438)))) (.seq (.seq (.seq (.w4 252414147933311562 241441373951819778 174452670497758014 120824686498485090) (.w4 180073618723740367 272686251757869338 123220994829393694 94793288185775526)) (.seq (.w4 245096481531827194 185001556658292630 101551123911344514 172619745789938510) (.w4 172760530597909238 22453013294158754 101580995247541678 135182603242768789))) (.seq (.seq (.w4 266630867620922102 184999842940388326 171634596236822950 101548666116739858) (.w4 247493086001826754 174452438476591870 275888365673972350 70298382132383054)) (.seq (.w4 203584256769721346 68330818763558002 106048929497548546 122239324257457146) (.seq (.w4 170790210055773190 172901276677509886 171775501326556742 123216356214117270) (.w4 120403521052050258 238447091482301186 134193648487039150 212585047800482166)))))) (.seq (.seq (.seq (.seq (.w4 70300937611972262 283945220936764818 68047389716585226 64952706745175082) (.w4 63122685654797250 126736339567447298 95498995335241630 121675261828728646)) (.seq (.w4 123217223713628370 204284697154357058 171493845819655206 272684160215356158) (.w4 176419683825685342 294502203189174402 37409704435720326 136307150207000769))) (.seq (.seq (.w4 171071693561862118 120823402426439343 140527943371265710 164173941880064830) (.w4 255547807640391530 185429661983641225 171774341760880210 3314985919810382)) (.seq (.w4 281413621077317294 19774079060874726 27936453770936614 48204052198391810) (.seq (.w4 215261718851031730 172901225136458690 37511550837789534 174593175956953490) (.w4 106581261803917162 98589868425548966 90847970790280182 79871937198361098))))) (.seq (.seq (.seq (.w4 172901225138949130 171778821336276550 281442685163082518 192325098659710341) (.w4 175015654670796362 289576343775809314 119984028300805378 230317000660161082)) (.seq (.w4 285632060778025534 171774341653792174 278875089170898983 38072258833486702) (.w4 38633958883401158 215258003570622526 223143017982526590 140527943613094838))) (.seq (.seq (.w4 171071633427990478 37511546593415986 174593175956953490 121672800820076470) (.w4 76061944094759 29766208576487710 13581268827704914 197247466259942786)) (.seq (.w4 104927277507615418 63122844503836702 164316027948702814 37369623661055870) (.seq (.w4 272684112970846970 171775501326685022 292954069505610646 36065123044630550) (.w4 62282817649967110 120968121225383554 70729231720716986 2887))))))))
def a0 : List (Nat × Nat) := [(2097,2843671717285301763432624106794195290400595984),(1972,10953127650130227624004991814099085),(2099,155187536811519437063323644894681535627276),(1758,6510935765141440898610823482851340),(1541,73445019405558343802753583200162234396),(1765,326704970093576925220083876400446793072652),(2101,601661598625456236887163647419277749248031),(1534,1094410026647305891841495892026),(1715,901203170419699604717594728024570640629603103506795175967),(605,16086659813950048469139),(265,5172608722417129030127439980109836),(721,1366925179678751046830036476700993972041571140760105230759748040680599243532370886746342664111742739504468247789453983772)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105907187022497757 68048501971290094 128705118331799442 163470829839125982) (.w4 118719100144255046 294502203112231442 171071650673008774 174452438476591878)) (.seq (.w4 171778924519035746 59186970925506695 70375223919954 13588973762839554) (.w4 240732274964898006 122233611875452650 121671250294148982 70869969209070730))) (.seq (.seq (.w4 101825799830577162 63263680810256910 68048660885210878 83811135143348114) (.w4 171211395992194526 172479021261460234 174311700988236590 295798652000605022)) (.seq (.w4 255230804614909689 13585336128048386 58761756246214154 176701304724591846) (.w4 127297472853480679 281830555080923158 36241189633068458 48202600510981786)))) (.seq (.seq (.seq (.w4 249603074568552690 92960841311917678 215264523485384046 109567525626251230) (.w4 63263680810256910 68611610838632206 171212998150391698 172760530597909258)) (.seq (.w4 171916084196086578 119276166142823738 272683898277265502 71254520245195618) (.w4 280843820613307618 119139517469887030 48204297066550503 174451734097761514))) (.seq (.seq (.w4 54115081645298234 51867517794059038 8378869337099666 188240189756605306) (.w4 202032497850385826 3308475622167314 174593175956953490 120267894527860662)) (.seq (.w4 124487670830799174 227930351976911538 64250496750519714 171066518215789870) (.seq (.w4 171916084196086618 37507754127856182 174593175956953490 295059942349971382) (.w4 179795871627154666 63263427401812934 95497732659546142 125611990133835170)))))) (.seq (.seq (.seq (.seq (.w4 172479021262902026 285635054277301038 188350756154708758 131382420429931938) (.w4 72978957088918930 68048501971291074 288728800927090578 171071650607863406)) (.seq (.w4 285635054277300998 283237297543417218 68189239467510606 172760530498426338) (.w4 288761854843228946 79592798703259089 106189211860929938 102247333684905742))) (.seq (.seq (.w4 171491732791823190 172901276677509886 62843001709862470 47504431111704034) (.w4 249606781124804622 175860361976448106 290555665050047946 123641506441003418)) (.seq (.w4 90854344726486830 288021204867024886 125047176201701350 119139526088531982) (.seq (.w4 272683898277266538 202067562171405154 163466594897953537 62283375956136482) (.w4 136449296397049830 64255474734926654 170227195677576682 37511782767597166))))) (.seq (.seq (.seq (.w4 174593175956953490 64252677650358198 62840837061779431 125330549575847378) (.w4 122232937665208294 90989988320318950 63122853127856122 71848667560347406)) (.seq (.w4 171494795255285750 285635054277300990 113929175633988922 288731725805455250) (.w4 119142837588135382 285632898318113479 56936909531224774 130963850051781890))) (.seq (.seq (.w4 240735633638493722 121676369921248658 283236358031613486 105907186992881674) (.w4 63122685584148462 188238471650281366 171493854448525286 272684160215356158)) (.seq (.w4 171774341653531962 285634092231757286 292953433848225814 120972441975559791) (.seq (.w4 352159573941862 168392651817813338 271838189055712182 105907723863791590) (.w4 68189398373566214 140250230919074558 164318046371254842 171774341685517894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 215261400874521831 171071650612185614 274904311490220814 140534334496899934) (.w4 249603272248726102 122233818182131606 164033307379438426 7530600238223930)) (.seq (.w4 230324521239906950 174590096441676350 140253623943106130 9184047913573958) (.w4 50455306591608030 30334226818207642 130956462927974178 217794890390773466))) (.seq (.seq (.w4 164177308882900198 137293356306207294 170929959659048810 172760504828105482) (.w4 174590178170704690 171775501433249718 292809719834940310 188277740745727586)) (.seq (.w4 230324199032164233 285632060778025534 130401222330581855 239327816270678026) (.w4 123080953009345070 89726099676398986 229193767988035602 106047280217917190)))) (.seq (.seq (.seq (.w4 171071650714030918 174308655855244038 176138213139223390 2604788180390458) (.w4 174593175956953490 63123965493583798 98592285580828686 90849783266483826)) (.seq (.w4 111821073510242646 94795294898195466 174308617200404690 176138213139223390) (.w4 2604788180390458 174593175956953490 118859815343857590 18368323402012718))) (.seq (.seq (.w4 281826831169554178 79590449176446306 50178212597664778 172901225136459158) (.w4 171775501326553946 120124821622952854 230318044455181922 285632060778025534)) (.seq (.w4 44831205917368535 65520604542602630 63263586425179442 168396135196724166) (.seq (.w4 63405449267583318 124490247824678906 172901225239613202 171775501326553946) (.w4 164178631894832022 230316979185321066 285632060778025534 217797282858835783)))))) (.seq (.seq (.seq (.seq (.w4 38073117813310674 40462042970528506 63268310750006186 215259493924275810) (.w4 49895169849360890 229197964076716722 280283984586281722 171775501326553946)) (.seq (.w4 39763350692500374 164318046371251242 295803732949540422 123921293447992305) (.w4 124626879454191610 352159560569610 273808667344733530 69738825199849286))) (.seq (.seq (.w4 68329976948268874 27059899368802194 27132534786693166 10348403981880981) (.w4 9191551107137546 249705660920831726 250164744784773522 63404371208505318)) (.seq (.w4 171071633590919162 2608885803193134 174589868893602018 10351822672692642) (.seq (.w4 50178053571936266 292810510211162326 188245210663427682 164178996965088838) (.w4 9218741542887083 124626879223634614 102105874840225606 79588520691564838))))) (.seq (.seq (.seq (.w4 173607309167627274 122372794507399774 171075013480358102 171919661903844146) (.w4 292953433848222606 2608653789238894 174593175956953490 273101471151792054)) (.seq (.w4 5559455064458238 27654935789240690 28641034535895842 28253280580472170) (.w4 121668883864293249 90849384043675783 120964788478480294 18093286322768727))) (.seq (.seq (.w4 185703422975082546 104926882121845590 94795509591508922 7530316895029458) (.w4 171210781745155726 273667712023859962 230316979185324598 285632060778025534)) (.seq (.w4 27132358687134382 121104610902999813 82683517101080862 4717134790991462) (.seq (.w4 215264523454192070 105907513410390958 63122702764017418 68189406968350618) (.w4 27129708558751790 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2081,631421963185684696060478513197),(1338,343025896039822013255372130065590518243362),(726,174243515654645092405831522334765899595808),(2041,990412786407879491540674027536),(1713,4077239752205959243490750578032656),(1435,631421963185684696060478595219),(2051,1342004079022799554976725229626),(1337,631421963185684696060478513264),(215,343041848418869451136025690819620625440797),(2101,23294979595332484718447704045075051850887044767760),(505,386587024239535122955905110484867805822988),(2001,42374010654041121014803988321690820637),(200,968653928406269296950241200371902576871745448780178227211),(33,9736188019927263403265955639959581),(725,347122245957476067121935703730316978397213),(192,2127889846265562194205998446437473745543388613433225642928196354517212404293964629798528953188363)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170648398691634665 171066496815141614 176419838548972338 273667712134222614) (.w4 230322644400414854 285632060778025534 243688337743060807 68334697169094470)) (.seq (.w4 122237077887846150 40041278081274546 174308655854715986 164034926584337246) (.w4 164318046403760698 129135362364743238 128846538808656643 38072696906520038))) (.seq (.seq (.w4 106047280217917190 172901225177748294 176138213139223390 230318044339311162) (.w4 285632060778025534 271842959829601878 63410757636789370 2041254342623278)) (.seq (.w4 249879421432824170 168392664704681306 170934108594707382 120124688481325914) (.w4 37507754127859298 174593175956953490 276236398777540534 184440174577913405)))) (.seq (.seq (.seq (.w4 48202600510987010 278597475480700162 215266284282644694 63122694213797822) (.w4 163333334985410454 65517194474491182 174449393343073586 230321909937148834)) (.seq (.w4 285632060778025534 27091968691474006 12744165498658402 95490396705332974) (.w4 82683542889106802 79590964760089266 214139362312916370 105907513410394086))) (.seq (.seq (.w4 68329976948524806 27098613033797534 129130564838951246 164316027948703558) (.w4 174452438476591870 176845474099827554 120128382150841238 188242556373638754)) (.seq (.w4 12462691782008647 35966560795433362 130675546071571558 28643774788603650) (.seq (.w4 136023209921682854 238344582378096854 83670565184018374 63122702764018626) (.w4 217793344205424534 174593175964947198 120124692778128290 83814416450916206)))))) (.seq (.seq (.seq (.seq (.w4 95212263174739911 25826143135403890 63404371036542090 120688536050147322) (.w4 59045657992958542 70675867829274 171348766127627738 138986986648048398)) (.seq (.w4 165864372162068858 118720590496832119 37794030726742530 256782576281780226) (.w4 62277255789872898 287881425221001230 170925918200206330 172479012671263530))) (.seq (.seq (.w4 174593407986111278 13303319878896982 285633267470896770 171774290103176670) (.w4 273666475011935634 62277255801249191 280287493588324214 231724285368667570)) (.seq (.w4 174308703100014446 135151959876509622 126740196404168858 117165889881704646) (.w4 138700821435586414 44828573186857254 11900123880557958 12604790590079866)))) (.seq (.seq (.seq (.w4 211336046772374 227227652338548738 122233818157618174 174311700986794754) (.w4 176419838442410846 118857050360845210 214134087961608570 128708245150441058)) (.seq (.w4 12287496793165626 35958589347798610 70375190888734 227227652277213586) (.w4 171071642085299198 174449436387382066 13305067961258850 273136514630484782))) (.seq (.seq (.w4 199924858612547869 273108597445562950 170926553662554330 13303934092386078) (.w4 273141522653056642 47218795330870765 242707818065629030 185425332547159786)) (.seq (.w4 252843468521148278 273106587343194758 170790210056295162 280283980292625166) (.seq (.w4 13303934089892698 90710553372462722 106047628158503850 273141501219379174) (.w4 187398225694228785 120967627248311018 252843468521148278 238344427719428742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 197106475500896478 106047628127177234 130675164061046758 83815709219030854) (.w4 138982455312846410 273670211707805510 172619763044655238 172479029851394806)) (.seq (.w4 285635286205535022 292809590985793558 9223405817077895 70392375871186) (.w4 119134647027827062 202064087387935338 199923827820396829 282641806693045082))) (.seq (.seq (.w4 245098585904450726 202028666792123522 188243419392317714 119275427285631198) (.w4 176841982286437958 44970689277924246 172619745873170298 172479004083163902)) (.seq (.w4 116040134954291986 94648179472402458 171353125611964230 214172656806204322) (.w4 39900381515154737 207805792960839682 104926444211211570 282673171718015854)))) (.seq (.seq (.seq (.w4 7819527008751478 214135728529802134 170790210055771130 176841926351459070) (.w4 61855713252021142 139409198893961834 243271776524800786 174588494301961698)) (.seq (.w4 255755453050719546 95068600859165406 72974515936236682 68048660885079814) (.w4 8237131006941230 10063827782140274 227503990319941326 281687042921792302))) (.seq (.seq (.w4 272684112970843390 52006743391802274 137152936624988086 35966233566483218) (.w4 14007505407509214 121813941994592578 72979433671034898 68048660885079814)) (.seq (.w4 136029428986610478 170929667684108102 171353112764420874 138983653657091654) (.seq (.w4 137152936624981446 17809624331948818 211954701506315 230317000818360678) (.w4 45250738358656482 68716829992485242 118715320798743242 223143018156857318)))))) (.seq (.seq (.seq (.seq (.w4 12596011687680354 172896234228356870 119139667798987610 262405049195364730) (.w4 89831941710484222 63263341493685674 92112696964744902 122234758544300006)) (.seq (.w4 164598666865875142 179935303561711538 262405049195365982 214133469377004438) (.w4 172619763044654918 172479029851394806 174311700988236590 52006743390098270))) (.seq (.seq (.w4 137152936624988086 197076265631290130 171772189804926270 174169112364750791) (.w4 14004288630365590 86485551096698763 121108734158242542 247493073306452966)) (.seq (.w4 122236979219333190 106051343410725262 214134019185379754 281694434528002894) (.seq (.w4 171353112764550458 174452438476591886 138981935771489122 137152936624983518) (.w4 213293879756296978 131943832788076882 135179163039239810 35119318479471510))))) (.seq (.seq (.seq (.w4 172619745894800794 172760530597909238 273669288230850362 216095034744219) (.w4 73225188447165306 69737424855041798 121105594597052034 171495138773114266)) (.seq (.w4 137152923936428806 203761050490310110 181208361793029445 101264855599088886) (.w4 62982201505680770 79871932781890058 28500254240083830 170930904624991598))) (.seq (.seq (.w4 171071629199479562 272684155921437454 61855713252021086 137157033987083850) (.w4 94649947912114962 163753559071333894 44966213954768206 227221274131500334)) (.seq (.w4 211121448486586 68330818807332866 63263135300781566 106050853741074346) (.seq (.w4 170931896773186374 172479012671263530 176138213140271918 61858367629364702) (.w4 22455951021639110 5791 0 0))))))))
def a2 : List (Nat × Nat) := [(2045,190835395904028353733611618319122175198498102891200541),(2081,77077876365440026374570131),(1435,190077058360960417074700665899770536882387786666197004),(1337,174245675670343886915791631811146800119813),(58,47525661278967145363944087579242258461),(1474,94905362794664010656751627),(407,47190169998661709953115353834059980829),(1452,150422043459415913877614680503077496826383117335109643),(1521,11115258167593759123956697649987600),(2001,345761116489804692667995443756323674759184),(1894,1961770158547596821672567540264309206838605586032916373520),(1515,6510935765141440898610823482851339),(1447,57450358134129086523695952230253345644605949586785396171957718825290340368395)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137152919577239137 179903912691569426 17101604210150018 118712485909958274) (.w4 217121506525742 53693437082404790 168680384580749054 173602928242660034)) (.seq (.w4 172619763044653030 172479021261460214 174452438476591918 124908762359599894) (.w4 171774341777785470 244251764552275851 207803151474164562 63264707304822146))) (.seq (.seq (.w4 13868288466683838 94649948838232450 272684155921567090 138983593525190430) (.w4 139402370120091078 137152919408418950 185534838152437890 220330553302386638)) (.seq (.w4 90566659061123954 69596816206792454 13581590852865894 170931170839563582) (.w4 170790214350869290 209459459553563430 118716098084542146 120966669527221670)))) (.seq (.seq (.seq (.w4 214558551051405650 286754709405112438 63122685585721870 65515519248107546) (.w4 79876167746260610 172619763044652026 171634596331328246 124913074503619366)) (.seq (.w4 128708618676405982 292813284626997062 250485896624283670 171492617499117585) (.w4 207803133383512838 172618169465509250 272089415693177646 130675202528054666))) (.seq (.seq (.w4 59468819537272710 48205796050796554 211885427706237562 53696997740578750) (.w4 35676959746752930 28499863429126034 203723984995812222 285632056490139206)) (.seq (.w4 139402369970409326 289013372574436938 137152919642374782 203757657466151042) (.seq (.w4 227503019657338733 94649678326730522 65515515138477426 171353125611968786) (.w4 124908762461576774 212058446229737338 193734049939394405 119276402225774686)))))) (.seq (.seq (.seq (.seq (.w4 103092329958938506 139261675374054314 215265481108687806 162487647385223658) (.w4 172901276676199210 52006743488536134 281690337165909942 273664731423383686)) (.seq (.w4 171779040344870762 29914084519483039 121671808756286886 176419765438191354) (.w4 59047727949878170 174304365213057026 272680771486551918 180503669311313051))) (.seq (.seq (.w4 39899501046471530 174452670497754982 137152919408414574 179935754543993867) (.w4 196545217622904578 215263634186640794 97182467756591050 170928881604036354)) (.seq (.w4 172479012671263530 171774290144334638 94230338210471522 174166333490009082) (.w4 184999843155744210 105907723863529446 102952610264319742 180502479745391098)))) (.seq (.seq (.seq (.w4 71466152166898 119276402243212966 171071629199479546 272684160216666918) (.w4 52006743496659802 22456569496930014 292808530098200162 174591071401612050)) (.seq (.w4 167695393031298998 209067151741753598 174585659778995410 163049343151965638) (.w4 16541974366458438 211589460983810 164738553888703830 121111448668902611))) (.seq (.seq (.w4 72979863313125146 68048501971290638 131943957464418194 293931797190481106) (.w4 4011578929774698 122235647609864202 69738661910222822 130681228367169286)) (.seq (.w4 141375830170605618 171074768680720030 174449436387382066 124908762307433314) (.seq (.w4 139402370120091078 138846128759443258 171778924525723782 219481966595970719) (.w4 56513590053897470 91975678945985406 215261701568400750 105913767081609182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 287317663447844846 281690010880509730 124908775128893150 171211391698931514) (.w4 272684160215094026 285632056391442206 292954017851056150 131386170005692231)) (.seq (.w4 178246372031370911 182751320181247646 126316012538107038 128284439239658126) (.w4 63270080280856510 68048661098333950 282675044381562926 81981569178736286))) (.seq (.seq (.w4 176841883400868602 210165165634294546 217795062243854978 79595959633381266) (.w4 38073225121701474 167126942129258790 60306024612305122 163185218724633534)) (.seq (.w4 218217102958596650 171073171164435122 176841977892773662 164175286115177234) (.w4 272683898277266474 285628319644586850 163748889385864594 94647144309527082)))) (.seq (.seq (.seq (.w4 72979433673788806 171071629198430970 170649408249729798 51026085208624782) (.w4 217793318626594138 53974551272294286 211121290806366 131098828033296198)) (.seq (.w4 170507292037947362 176419838548972266 164318046403764358 281687296434052678) (.w4 286015486479238598 67351239853933034 176419838340831278 60870774255950655))) (.seq (.seq (.w4 121812095126274554 171495061342063234 73257094710629126 172902573695764230) (.w4 54115429565174526 72413155109181058 245382461815064402 52007821423874826)) (.seq (.w4 272684130155041606 63263736609837918 171071693663701958 202737443867368255) (.seq (.w4 211121302346066 174449436190115530 230318044455178806 249288237480219198) (.w4 207802498591821222 223146355402671218 174308599902700790 164038478522028950)))))) (.seq (.seq (.seq (.seq (.w4 105069251741818694 103099150375128354 49296916450972462 228065106474763650) (.w4 118715681403897538 170933167998442954 176419683825688598 230318044455051398)) (.seq (.w4 52003715438154302 164175655479739794 285632056483058454 63263526156443462) (.w4 171071693663701958 60311067001658175 245377191782587046 230325839827899182))) (.seq (.seq (.w4 52003715438154302 164175655479739794 171074738756064022 245419591962661726) (.w4 203721313551584717 189928867638482990 176419838533770738 57211509265466822)) (.seq (.w4 223140518295832262 72523223415981654 45250712493688658 22455981207784838) (.seq (.w4 72016096331238 223140522627760142 90707547004012118 106047228690499478) (.w4 56515011684799302 172901233726526218 171919661903844186 164175286223704974))))) (.seq (.seq (.seq (.w4 174593175956953490 285628319869895786 121810506042345031 118327279024804618) (.w4 123779306280525409 65520712006831570 171778924449303858 174593175956953490)) (.seq (.w4 292003820649776234 248479103253548693 118714496191635598 193729127896915534) (.w4 112101019666943426 90708517534107682 105906890633971606 171071685073767366))) (.seq (.seq (.w4 285635054277301038 281695023077597206 56507087298956658 78320869819976995) (.w4 147427022462062670 148693672743473242 149538217933607122 150523345993142474)) (.seq (.w4 151367740859420850 152212140020535446 152775055614873726 174026377702346838) (.seq (.w4 153619416121282618 154323082088747042 155026748056473618 155730414024069122) (.w4 156574826069954538 145854434 0 0))))))))
def a3 : List (Nat × Nat) := [(1604,8397422712878253503443769232031774),(2017,5352829509741023214203567806630632013284253727),(1282,151404097553811706864118946431740997327795934817027466739702816773),(2001,72543150140755861925158988),(1447,8965449042158159024586913950941214),(401,326705303942190044218759238349328375881790),(840,21925134027577842602028087959269985048362671243329),(1112,66039410788020840800143714305626349669552342479053476219989216783979790340)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 148271305667842401 55101155627962726 60455102947987406 34273970150903978) (.w4 209070639246410710 180363206858709290 15834129278113538 1478205568909978)) (.seq (.w4 212280956223646 351863048306702 47922590151020554 163190114987345250) (.w4 168399064327721514 118293589347867574 145879644552499978 174308149150290686))) (.seq (.seq (.w4 171775501433246506 155875708439827354 230318044462912054 173744748096462406) (.w4 170790270158049854 52007885725831482 157416605184492414 158686352253587842)) (.seq (.w4 160093770088124842 177545257300070862 176137826593214950 164175127303099230) (.w4 90534808719662918 131384662514142374 203757970998366986 286754709343505873)))) (.seq (.seq (.seq (.w4 181764693210236670 172760496238561298 68157045564183458 130259192198007974) (.w4 123081150681910722 48202600538375330 168396032080810538 165445269331712950)) (.seq (.w4 177541889943471506 174452670404694782 292950465917820950 230318044455178806) (.w4 285632060778025534 32300213615533894 294921798999049798 83954020206710450))) (.seq (.seq (.w4 120965419831987502 217797278394288686 243552947597414310 90573324815898598) (.w4 63122685623863094 65515519248107546 177544166355701390 56509797423317910)) (.seq (.w4 171353112765076218 171775501433246514 164318046403761046 281687296434052678) (.seq (.w4 2751962766614454 31495341079468434 2607597137627101 188384754005511470) (.w4 105911529253704370 171071650673002478 171775428311978802 164318046403760698)))))) (.seq (.seq (.seq (.seq (.w4 178948929934663238 129519092881231278 197111620727938274 273669464266966930) (.w4 125754188107023230 271975489543574494 206955376426160014 131526323494518998)) (.seq (.w4 65517254606261798 104926444298378798 172757347932638062 176560563043242914) (.w4 174593175956953490 278630503739498422 69882199604004761 13307988509396634))) (.seq (.seq (.w4 185703397323899286 261280459251712838 64255306165751098 352159584554594) (.w4 122238125917930842 63122943321905126 174449393343078126 272683898277270074)) (.seq (.w4 178951554263094114 283236121674424047 2611123340773266 245134904249093422) (.w4 92257154071203633 105907114113961326 171071650673002478 129554319335953202)))) (.seq (.seq (.seq (.w4 136868077189634839 141093027983721206 193728736932337510 271840800519032358) (.w4 69596919323102118 129551948487264002 230324379539936042 285632060778025534)) (.seq (.w4 215230718748852862 168394335518788550 259312458197047238 22456578004557994) (.w4 259738514704768610 56509939294606262 172901225136456810 171778924415488858))) (.seq (.seq (.w4 37511550998880386 174593175956953490 10592221764198326 8093885376954386) (.w4 14010997372683462 271841028029091218 214134019185380294 172901225136459066)) (.seq (.w4 164318046521725790 125190275989577286 105485523310321250 92255577626707962) (.seq (.w4 230180420796091198 171208428231003562 174308651560276746 164318046403760694) (.w4 249599307960357730 48202600538375490 164175604032410290 90959516527562642))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70582592813730742 42858853833050686 171634600626425218 71252660385287762) (.w4 101262776881974498 130960491460631346 230176576682921882 79872830385233098)) (.seq (.w4 171493854644866850 37511546593415982 128991236137621906 42151730545886462) (.w4 272684022661709834 259348286754591582 140530073694832265 63123527605885046))) (.seq (.seq (.w4 136306256867562542 167266773502201482 172760496238559474 140529197557519407) (.w4 63124519690635790 271838764527846562 259312982088812766 59462875342118538)) (.seq (.w4 44967098556154650 171493927635587762 172901276676723454 176138213141713754) (.w4 230318044455178806 140250235306971710 210724752584150942 121105594546718534)))) (.seq (.seq (.seq (.w4 73257094710628254 61121687204333318 49330330108364290 92261933262409106) (.w4 56367110121393954 40609574118854058 259310344902475794 90711743089935738)) (.seq (.w4 17246911574771462 181766196438697374 171074768825159250 37511546593415986) (.w4 174593175956953490 181801943519399826 197813585885333389 45251361088276294))) (.seq (.seq (.w4 170790158470415606 288586155267822334 224132625889824130 122233397158940450) (.w4 105907187128403986 68048501971290094 119277020891252626 172760496238170890)) (.seq (.w4 176841977892770610 37511550878815126 174593175956953490 275607363247214482) (.seq (.w4 249603074539192562 215266284282646042 63122694213797822 172901225040775062) (.w4 140249917378204510 164318046371906454 271666013524794950 204429613686392406)))))) (.seq (.seq (.seq (.seq (.w4 287319519073730774 130957218612714290 140672666692820414 174445841376415206) (.w4 164175286223708182 272687480218524050 215224529836512098 275637607358598546)) (.seq (.w4 277886271748243670 281127129703452242 172901225138036158 164034930878911326) (.w4 281691097532011066 123505862830530118 33433973316329190 61576939738042238))) (.seq (.seq (.w4 33462062558678942 48210984275608345 122238125917929722 136306183863605222) (.w4 285207700661275558 273669464328309566 61576909746406326 172901225108276962)) (.seq (.w4 176423261531214682 230321909925614490 174593176066265662 56514594987515830) (.seq (.w4 113930197679186054 129551948357114646 244007896240427926 633844849776009) (.w4 29772943290077874 278598209810799382 61862052611431222 39759034155599610))))) (.seq (.seq (.seq (.w4 56509870667662262 171778924415488858 230318044455182470 285632060778025534) (.w4 272122467506691910 118859378167318278 293094742415969682 273665603035144318)) (.seq (.w4 171775381064323834 174593175956953490 124631599633997750 63404370135060290) (.w4 217795122321759790 242848727463166354 241157605494955226 61714752344366646))) (.seq (.seq (.w4 124630680371010754 164318046421454654 171071633606516550 280287029719798574) (.w4 176845474099827554 292989202227467026 48491166467425377 174451734097757426)) (.seq (.w4 230317004955128378 70694001139847742 165581574471486282 171216081896672558) (.seq (.w4 287743067175457546 164318046372044574 137438753802752866 56545471646343094) (.w4 128428384927421665 121107505811628246 135783718284369818 0))))))))
def a4 : List (Nat × Nat) := [(223,39880977794626089504404770068413915170),(1400,1741105018150647222034113566184918872934779202672764485643),(1497,80257292571825597187295735599537332287),(1842,345748155015774147815547856751082997268522),(2081,8855365007416487051411),(2001,4178458662837266724785311107637282),(401,5308138176822732992711354800505203123292733487),(964,37460006547060416692366536745397215008129237977284682468696339498457394426774645106122610682389200910)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 176841870482675757 52147433587282838 137153696991084642 285632060778025746) (.w4 135778517031521978 21325872253967969 44550224772792334 71568124585119110)) (.seq (.w4 17669124039837446 259035943808861586 164316023711013266 250165079714893498) (.w4 172901225136459582 174590173882818118 292809586800009142 34130461255245958))) (.seq (.seq (.w4 21323376786473542 38180965423186486 167549141895153342 493816220160646) (.w4 170934031174014346 37507754127725402 230317438875538310 194047140230795838)) (.seq (.w4 125049190506110833 636503629696906 286050467763128042 170927039120611490) (.w4 39763728661156698 175716120886707242 122233714896339574 272683898277265910)))) (.seq (.seq (.seq (.w4 60033263202308962 45674956429926290 352494458706342 223140522628022286) (.w4 122231047835688898 164175286110851930 174593175956953490 22171516846411142)) (.seq (.w4 72417626229347723 38075351193554290 48202600534966874 249603074568557190) (.w4 68330075741820298 174449346098828026 176419683825688598 37507754127859846))) (.seq (.seq (.w4 174593175956953490 22174871215738246 284786178706998854 6407444928204286) (.w4 187251857677025742 31596616370295834 53274128059794394 38075351132476686)) (.seq (.w4 5560399959754094 71543437460986 48485527175102482 281687459635594586) (.seq (.w4 122237262705136306 69738661991094246 171067093733934854 174311932916470534) (.w4 292950324288361310 39763350692496966 272683898277266474 285632095047586658)))))) (.seq (.seq (.seq (.seq (.w4 123499996008191371 7430274144210646 70865403571013257 68189239467515762) (.w4 7392388209379190 2744460734697010 38493345925631278 48209296353461914)) (.seq (.w4 168393764330214022 171071650673007542 171775501326556958 39763350592361366) (.w4 272683898277266474 124068812784997218 7432722498917770 28781905254880481))) (.seq (.seq (.w4 132505159437721386 121107505809523582 284645339141574358 129836773408446202) (.w4 44544791726069862 174311933009396990 176560563043246006 124063813332050050)) (.seq (.w4 63264707272450070 69462246350195654 122237077887583998 194011848391590098) (.w4 43421575099818118 64247825341945710 22449680494431534 176419683825683802)))) (.seq (.seq (.seq (.w4 219735134353165766 208789769963640594 493760228040642 105064609041548414) (.w4 122237077887846150 172901225157951698 171778924415360798 39763346297397382)) (.seq (.w4 272683898277266474 285632094997255010 127861969087141259 70165933791977062) (.w4 105625411394013166 219770107327220646 272684104336740054 176560563043245854))) (.seq (.seq (.w4 29490169952968290 188097996211031774 15414772995265478 121107518589046522) (.w4 130260841466760710 70159886487981522 68470817529596106 63122698500644706)) (.seq (.w4 206957678622608314 176419838439133942 73082058792965018 94936247088514818) (.seq (.w4 171492939683008302 63122993820701446 140107066876430346 141234186412560158) (.w4 119838196840989166 21181307694678062 167549450913644602 249603074568029442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165441975140554898 194008176081044882 170929397065520002 280283937341641482) (.w4 56515041818252126 230318044455178806 285632060778025534 37506646090093963)) (.seq (.w4 69598164834228695 64249513398175710 190910843307232770 171493854512612658) (.w4 79734661371825667 236755866504465742 104926444224318302 281828746786047890))) (.seq (.seq (.w4 133774382265860306 38779931992065498 176841973696500474 39763346409067282) (.w4 165723441386423338 176138264566373986 47363385525342998 353040086011606)) (.seq (.w4 174445648129099098 272683898277270074 221346433412567906 108586400593809077) (.w4 72978063678836442 63544898081852446 68189406968088322 175992330322906730)))) (.seq (.seq (.seq (.w4 124064174262783282 353039908542934 173607309167625562 51018870838730338) (.w4 171071650627519906 172901276676723462 171775501433246558 292950457323295638)) (.seq (.w4 230318044455175750 285632060778025534 288586120982795658 38492865066372482) (.w4 132475117005242378 133633052012516586 2607545776146398 122235647746706734))) (.seq (.seq (.w4 171209334378797030 174308655854719754 39763350699709278 272683898277266474) (.w4 188381170983342946 70865403544012522 272684117265555314 218644055879159346)) (.seq (.w4 176138213102652042 133069213060339783 219622588017219378 133598912494113378) (.seq (.w4 290278695651972914 90992462224625154 71848422747343602 47359451223361526) (.w4 133772943379202058 127865306245436082 239331535798207942 217794890550281294)))))) (.seq (.seq (.seq (.seq (.w4 63122784372984742 172901225136461226 176841977892773662 176138213143548690) (.w4 230318044339311162 285632060778025534 22448499398710699 174589868893601870)) (.seq (.w4 53129988969111759 92262127483161850 127861651270995638 168393876055982090) (.w4 39763350702199642 133639193778652202 164318046371388310 52749695420273506))) (.seq (.seq (.w4 61862756981612337 243550306076265278 65094294619233878 118856045232850838) (.w4 122237945388537830 248478742407218650 273664731427307598 172901225136461226)) (.seq (.w4 39760065049730846 272683898277266474 221315621317186402 195176531964923334) (.seq (.w4 17247500042175865 208788141204278674 64252403921784154 68330234818797154) (.w4 51868333710182150 223144426834824594 48063366461982194 211108415734902))))) (.seq (.seq (.seq (.w4 124066050993751122 174449436294451966 56515041709072406 37507754127856182) (.w4 174593175956953490 126282667678834614 69460631578149046 63263423098063078)) (.seq (.w4 105767978463074494 34692755131796422 197666431779933554 17668681759922338) (.w4 223144426890136978 49610130021484010 53556139832051030 633527041852782))) (.seq (.seq (.w4 62847232092864526 39055853498728450 3455170403309874 221315655431554506) (.w4 171071650672743818 280283984586806022 56515041711559514 37507754127856182)) (.seq (.w4 174593175956953490 102393748167958454 139690296065202222 286618266793742246) (.seq (.w4 39763724366582522 56506778301173226 292951002748224970 105062521543270326) (.w4 123505969174513502 195170896808316838 0 0))))))))
def a5 : List (Nat × Nat) := [(401,8855365007415480311872),(1653,827006210091731719494320906251),(52,265664005346963548134616580936453807454173139168231435),(2099,2312474501304618076436342482772002),(1765,4036886809814859019896591420606319485683867659),(1378,594273485953004459747452002381),(1572,91059582232274367061631255965061709901),(1386,359213355864529496157692112860539399273557525823103072)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139685150694380969 104678895165051666 121113364224610085 171071650635646986) (.w4 195171781712220934 195134346565061533 38915764730400134 53972828932211282)) (.seq (.w4 105062770793842162 3449659802714742 230325839848607438 285632060778025534) (.w4 68194058557102227 94514034614798170 273668210315169550 280003918311133746))) (.seq (.seq (.w4 119275998498854022 60596248437654794 170926059731617038 176841973594788598) (.w4 125331803641942934 292949151496347670 285632060778027410 217793851010352399)) (.seq (.w4 189048220189135778 45814216430912094 284783692926749322 85078399649123646) (.w4 119699168792741730 123360177551641518 53134189372181406 48907911493525458)))) (.seq (.seq (.seq (.w4 280283924339818498 164179216008418138 272683898277266538 289008257160778594) (.w4 133350361554682486 69742510294638726 194010890658973446 195136167809942799)) (.seq (.w4 66501059624241514 63405204290471834 53272349928920266 61151093770360078) (.w4 635124776895986 39476871926185998 232710628885202014 174452670402987278))) (.seq (.seq (.w4 125327946861584514 52144963885670422 292951002748223586 174593175956953490) (.w4 163889167083216822 131097947520701574 12878135433956190 70383777154546)) (.seq (.w4 232710624590627938 39762603257826694 3449659802714742 164318046641655502) (.seq (.w4 232155203840843334 194013381592811454 286198309139416335 189508888757345890) (.w4 3449659785024254 272683898277269198 283383283560584034 288725704066796910)))))) (.seq (.seq (.seq (.seq (.w4 121105560192093290 73115051577778130 232713154331481514 20900704635650606) (.w4 53552252849291270 45537483271771102 221311631125321702 172901242316460810)) (.seq (.w4 3449659802714742 230325839848607438 285632060778025534 31181752606300307) (.w4 105907724065773542 44830845081421570 38915764730400134 22171430942605906))) (.seq (.seq (.w4 133348875491935814 272683898277273734 50740166227858274 221311257619273098) (.w4 14429309894170027 69596919443431306 136453621461092186 121105585863855758)) (.seq (.w4 46761421115297486 119277918404021638 217798347998953882 66219069247653918) (.w4 219066647453042434 171353112765076218 22167367908529058 164318046372038090)))) (.seq (.seq (.seq (.w4 121957750458621510 133357675998021370 63122994830286803 171492793795026906) (.w4 135574142144942854 132366517651971326 69601240031762886 62981952408455194)) (.seq (.w4 71707925784495882 28360564681547634 17388731321618006 44828891070401898) (.w4 39478740453625222 211125560607510 286612537153225318 71466152166670))) (.seq (.seq (.w4 62848194332005802 39767276299424522 174593175956953490 289008257164972782) (.w4 133350361554682486 165440652301770886 273669966766608294 45361562517046698)) (.seq (.w4 61439015662980486 633342356686106 244115858688901734 174308600020009846) (.seq (.w4 3449659770733610 174593175956953490 54115429589557174 102393624774247518) (.w4 217797604969614726 63122784372984742 139689406940520290 165722694203023462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52149993318974890 170367933123727054 164318046549512818 285632060778025722) (.w4 292950465917820950 102390776050583110 20482946025197186 32024106316172994)) (.seq (.w4 102395226651430474 61858376132135482 168398218170402538 166141118268513890) (.w4 138983593616801890 138700851419349622 212573077312274 494228349060802))) (.seq (.seq (.w4 61291195518224074 32162173419426419 102388724079074894 112104056047606346) (.w4 63263586306819934 273667776486509510 141375834488902322 494047960437362)) (.seq (.w4 170927537237852166 174452438476591870 138983653657088866 56506778301173214) (.w4 285635672715363786 166181710147948390 29769906629052373 106612382090333550)))) (.seq (.seq (.seq (.w4 106752711542901774 62981960988166898 171493854472899094 70963645710966) (.w4 292949138638182054 139402206702932826 138983297174147910 172901250907051402)) (.seq (.w4 285632056388427334 120970191549402139 167975292727265786 119843157675285050) (.w4 280283945931969470 52143916162159454 172619745873170278 172479004083163902))) (.seq (.seq (.w4 10066486519730706 32164741644354586 138983589340712642 171774358755411678) (.w4 109044690868442506 164738197442469741 15522629243699486 117449679801357590)) (.seq (.w4 20762707391356842 207098905656623950 167975292625945026 51303953601594710) (.seq (.w4 175149425722331846 289009760505629722 139261585232167542 170931170877971010) (.w4 170790214350869290 52146956883137318 53552188587184714 132927539341623298)))))) (.seq (.seq (.seq (.seq (.w4 61858367574712454 138699919492712006 272687600505262866 57070518416212419) (.w4 15833609751560198 139402369884030642 56511425440582494 292949138656792430)) (.seq (.w4 166144322426838966 172619745886278650 172479004083163902 15873179224576786) (.w4 268324493466735933 64958977381173090 103232874060121866 193729402687130474))) (.seq (.seq (.w4 174311700942101058 176419838545826654 171071685032481786 171775368179159854) (.w4 92262126514703750 66505208720820023 170790158420739902 181630079418602258)) (.seq (.w4 90005281080543802 4859568752367014 185005448057392514 69878935467793966) (.seq (.w4 128704839181207306 280283945931966262 138700606687089498 171071685032481786) (.w4 162627431436063534 130675735308992614 256182957067800258 119845536072565114))))) (.seq (.seq (.seq (.w4 64248808990378490 215266176978324882 90566659061122910 69737351831817154) (.w4 171071650672740282 285632056390128398 163049347553629090 182045468098206599)) (.seq (.w4 29907521606720058 22166569130329066 48907374625620878 105911528244348402) (.w4 69602253635390570 172896599475688586 124908762468258654 179934470168322070))) (.seq (.seq (.w4 172760487649678074 285626842299437814 194010684416131982 247945994812199698) (.w4 251290021819517457 273667703472065078 237641053901884818 171496195145925202)) (.seq (.w4 174452438476591886 179934470168317806 172760487649678074 3593833372914422) (.seq (.w4 132930545658568630 56515041709069706 13307516159302535 174310945032831830) (.w4 164593169218346934 230917006 0 0))))))))
def a6 : List (Nat × Nat) := [(1378,72543150140747614715256909),(1180,63641658628691248433594645091091095648),(774,1851444701843596360304386272272367324087424122507948572677),(112,326708128653157508065733158251826709479429),(1680,157156985374439061366138481671656833794786065159684292488580284474),(461,5192923324204199817651219388850272),(1570,91388603384295808475789933506540478480),(1290,105325098507169953911609175317213580464820736667381121672716353541),(1730,792319408243763261819368759325),(1359,25913347303082801626852979237534462493459351001133366640754693),(1761,104912968943958980530825706287259355757928408460216421747364454405)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194010684525317761 247945994812199698 247913335711929385 32024996423207782) (.w4 164597519905525378 56506778301173214 285635672715363786 194012118968242022)) (.seq (.w4 172760487649678074 15873393980281590 273667703357381605 71019648324742) (.w4 12877860373725198 261420114413160202 102669980002490506 124913074502570762))) (.seq (.seq (.w4 138700851419349622 174593176018423174 232609126008561590 221036413911506641) (.w4 63410865009264482 102811885660866302 176843751732349806 179937111668888470)) (.seq (.w4 172760487649678074 232609126047486710 90990911625693693 71850733439751446) (.w4 92255405810060554 171493854499638078 170931170852410126 170790214350869290)))) (.seq (.seq (.seq (.w4 189965667045020454 86345075550787625 63404164869589414 171071629123324430) (.w4 21007440045085446 273664671283742358 90007574566210894 171492754964940958)) (.seq (.w4 22170395950125838 172619745873170114 172479004083163902 278169456082591443) (.w4 22171478043596042 29492588271732170 122656060471578342 185006757817811678))) (.seq (.seq (.w4 63122887491128394 117453923290259298 128712904974733170 60309761233851670) (.w4 139402369884030638 280283984643558238 176701304830628702 138698386080206702)) (.seq (.w4 171071685032481786 121813559813018414 174593176018419810 232609126010658742) (.seq (.w4 90957991715215165 70864067790441398 209350941735979574 59045189756850810) (.w4 163889112314349042 74124947950926 60311797099337042 171210919333534494)))))) (.seq (.seq (.seq (.seq (.w4 174311932915290890 52143916022436702 171071685032481786 3453332106187566) (.w4 132931885912496530 105485523321849578 91974111390271482 119838484838024994)) (.seq (.w4 119139521765118722 64248847491047123 29909952788236038 122238632767720814) (.w4 48063508160647858 21040913786798102 171210790532612678 272684160215094026))) (.seq (.seq (.w4 132927234338397982 35923904311923474 261427317072529086 102390510675758666) (.w4 22171478204813178 172619745873167818 172479004083163902 272685912405642630)) (.seq (.w4 54576203241165666 32162504061685625 232572949428110222 292813061314118082) (.w4 132935377583277638 194012118942687366 172760487649678074 166181031543771894)))) (.seq (.seq (.seq (.w4 53692814421332657 212309894970408962 79731478932555174 215264712322387346) (.w4 63123999869575182 123500859160725254 282257616653846558 32021766545416094)) (.seq (.w4 172901233726918002 138983593623887430 56506778301173214 285635672715363786) (.w4 172619745886278650 172479004083163902 53978639211664146 36380642887800066))) (.seq (.seq (.w4 184999856030942206 128710873463326654 138986591308022374 21643630966014582) (.w4 128713059801833057 116885686037710594 282249692303791866 174452438530064482)) (.seq (.w4 56511489775440738 52152059267321710 138705511683133122 172619745886278650) (.seq (.w4 172479004083163902 284755738100306706 116885888009833098 170931170852408798) (.w4 170790214350869290 244361008045953830 79731478932555174 90573384995903606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73116361517242342 94936122534463238 181625978823576894 172901233726922582) (.w4 289013149136264774 292949138628874094 194012118942680646 172760487649678074)) (.seq (.w4 166145847171683062 211038670633606999 106049354699311634 174732161209146570) (.w4 273665667570930538 230181872633582258 171634600581732826 52143916055466802))) (.seq (.seq (.w4 171071685032481786 164597756273038126 72002997391946 138983589125494438) (.w4 292949138660852626 285632653389533050 118856134508912198 104780982189496738)) (.seq (.w4 179941505558975770 170790214352311034 122237185325732646 104921723960367078) (.w4 176421466202117882 172900237289526170 56507989242745598 132928149290946414)))) (.seq (.seq (.seq (.w4 282253287327735942 270397701110436626 44969615410004354 189789998674810138) (.w4 215266340175678866 97182467935504330 206957678623000322 272684160270143350)) (.seq (.w4 176560563045733210 132928149057638254 179937111818576006 172760487649678074) (.w4 61859196501693174 194011869968273274 118718802929616454 21044182520496134))) (.seq (.seq (.w4 122231022061690594 105913586629680738 206957678583416814 176419765519323954) (.w4 52143916022436762 171071685032481786 171775368179159854 21042065035532027)) (.seq (.w4 174444630241510226 212478687483795 174449436153026838 244251764368906519) (.seq (.w4 228633188803482918 220646521143362902 200062366432434285 71709497735055650) (.w4 58478589052657634 191756788622361418 36945392627027530 166422082177138974)))))) (.seq (.seq (.seq (.seq (.w4 211888558841332998 54819109465167126 211555090236918 192041729704663166) (.w4 212310852822178070 280283941636738450 22169966328877918 172619745873167818)) (.seq (.w4 172479004083163902 3452322659763934 132931885912496530 190488196981365015) (.w4 172901225138952318 176138213141716550 220606552244000895 230323215572605206))) (.seq (.seq (.w4 139402369884035470 272684104375934806 292813164401205022 52144963885666158) (.w4 138705511683133122 180887928372007698 21180998440261994 217794890521838166)) (.seq (.w4 288871179084698182 168111464610465358 176841977991470662 139261336142418838) (.seq (.w4 106047628127179538 17562222366103526 173606428695924657 272684160215089650) (.w4 176138213141844830 17558593117687662 119283660818815705 68330075876432458))))) (.seq (.seq (.seq (.w4 6690676496336646 36240219177557614 230457647919341154 168394142176314706) (.w4 220751064933405694 62277216934366610 174311700986400630 176419838442410846)) (.seq (.w4 289008244250583170 31182070355395190 171776025273897586 199460741221392518) (.w4 16116377422334154 185000049130933574 53132084794823538 176837743081883118))) (.seq (.seq (.w4 132928149057639326 36241546096218898 207802026365845695 68331256851404846) (.w4 285169957640803234 14009660481047134 69741071288307274 61858380316215046)) (.seq (.w4 106891687927680438 292809560953003618 138697471500684766 292949138762957686) (.seq (.w4 180074151188825670 51721630423126874 164738369093173258 122239225435201094) (.w4 19814043674283886 123500713208909689 222049446398336938 0))))))))
def a7 : List (Nat × Nat) := [(551,133897611176188992390586422),(1976,18943791047834437366903936870305210379),(1487,4237582640858517959037430174949011507499974668),(1972,5172477486868694414662536108793867),(1508,1393951761946514967360075559625081889711472651),(1180,594273485953004459747384754234),(124,623994322949972406163873865824),(144,745941322565069521113813071715328930750602),(562,5192923324204199754600824605663328),(140,39881606749896384941296342648060608517),(1577,104089463284356762769171509878210682377361382932412893851157913605)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 285627336172705957 292949138737661510 166146525775859558 19316824907252210) (.w4 285206936073866606 118717313564478778 25825756495781803 95351776642929802)) (.seq (.w4 130675378825922310 201466588614172258 168673929451605578 168393558024065730) (.w4 48068829459842046 3166651479556654 139400488658993154 61854768249766482))) (.seq (.seq (.w4 17387816644185526 122231112294006882 174590178170704634 289008244250583170) (.w4 138705511458865782 194010684449162102 17523542002438930 68328671473730099)) (.seq (.w4 65128297911355194 118858600882314849 21327499960848306 61150445133301078) (.w4 173601437846668994 227502152123749670 121810282723739358 63263586320193298)))) (.seq (.seq (.seq (.w4 17522420943621062 170929912452547446 174452438476591870 171916225932235618) (.w4 289008244250579854 132928149089616502 285635672751543690 290413488941339251)) (.seq (.w4 180079180481237646 41167152060368222 60307850050995606 204004781398622210) (.w4 189507342518391370 280282472628421878 183455037822931802 62839965261956554))) (.seq (.seq (.w4 206080660198593374 14433625410994986 90425758330852490 128708421066497018) (.w4 171634600662471690 174590178079088414 138979487648124298 179937841950951162)) (.seq (.w4 172760487649678074 209950390422278902 69458196263015561 90426205001419826) (.seq (.w4 258223348893420938 90005281080546341 121105573190374822 48912567350662990) (.w4 47498913057408506 47922474147184846 180073631486772570 289854155266790502)))))) (.seq (.seq (.seq (.seq (.w4 170790210056295162 172760530598433534 176138213141582642 62840506222445174) (.w4 233840364338351994 138982326601454430 50319254015939346 162767881220325858)) (.seq (.w4 171774161182851702 91099476558414958 285067031890037450 171634587741788134) (.w4 73121793783862066 63404164910352226 130677530423663786 44544842307834642))) (.seq (.seq (.w4 128711448943336974 40463477694077946 285067513112756238 31174318058441826) (.w4 230322683127729522 183457107964402166 172619763044654690 172479029851394806)) (.seq (.w4 174311933009400622 138987205592945502 194010684342993526 39902799810728722) (.seq (.w4 56511171842088886 106195117440932343 77625394278501574 90003644653439510) (.w4 135181761412663042 31599554180489058 170929375456723830 171071629199479562))))) (.seq (.seq (.seq (.w4 172901276677509902 199463717741072066 182748704641584486 284541409573802914) (.w4 69744069160667121 14429520476309282 285318619339489686 185001999046085666)) (.seq (.w4 182751311587905190 22171546912097258 285384120811982530 118854739567515693) (.w4 169384136553728966 53981672318897554 36380642887795282 272684160215090174))) (.seq (.seq (.w4 39900669398422434 233418293479899619 15974355666149422 39900669396718430) (.w4 42722634666121707 47505712034155906 164599615835276414 284082337810943922)) (.seq (.w4 118860035309636246 71567037973993518 174311700986398614 52148623341851490) (.seq (.w4 285349382993677706 138982326368141794 233843881846972342 289008244275873530) (.w4 171779040489965126 76776325526951306 85644407578886894 134198797990561726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203155640442618538 292813061266538978 292949138628874094 166147741352396538) (.w4 194015447573138910 76776325526947398 85644407578886894 171774199901390782)) (.seq (.w4 136029622286977411 141373686885454406 291541347374006286 118860035415941170) (.w4 63263586284148782 285345990058248578 44684670285579242 280002835997590418))) (.seq (.seq (.w4 174311700986403318 176419838442410846 289008244250583170 194010684342993526) (.w4 39902799810728722 56511171842088886 497604443937271 58626009630186630)) (.seq (.w4 182327037685735454 268465643210479510 121954357532892742 101655844747019374) (.w4 71427383017934210 128710078900274946 16967060010238362 22170395857064742)))) (.seq (.seq (.seq (.w4 139261662544070090 19638588726678290 70375318291794 183452950356235530) (.w4 272679401486882938 22170395858768734 139261662467655114 187118613641138962)) (.seq (.w4 59180713210614450 70375223919954 29913444391650806 174449436394462790) (.w4 224692538219267530 40041277928578446 291115496810677190 280287029608646134))) (.seq (.seq (.w4 62843010302284634 47506781520958663 173599706992938090 171495112985354286) (.w4 174452438476591886 22170395860210454 285627950364165578 172619745873168122)) (.seq (.w4 172479004083163902 42574886795449106 59187134185283614 164597519928067410) (.seq (.w4 187110492916089798 212444872957435986 31599820506209890 121105585864770422) (.w4 62846424768512482 132931628074075246 272684804430302686 289013149136261978)))))) (.seq (.seq (.seq (.seq (.w4 56515041821790994 44545015149925771 40041278081274546 166175894764720986) (.w4 71568124627197961 221594411793450758 234540564290412130 172479012671393170)) (.seq (.w4 164174560262427438 164318046372037674 174593175963897706 21752589011619738) (.w4 70588202086761902 71427382843875338 127023879034832642 202878915600780882))) (.seq (.seq (.w4 47083826175476978 166140607169102910 171210876210316494 56511373807653642) (.w4 164038482776625042 138842546851353146 285632060778025746 38041443570618266)) (.seq (.w4 224794515572458926 140670815479465214 63545752922819074 91974381805176826) (.seq (.w4 188380751088652066 170930904470722714 164034862154978058 164175603935281250) (.w4 249599243463368290 230318044433158034 138842860423418430 283094336274467663))))) (.seq (.seq (.seq (.w4 102388732651965066 119279280000799498 52566824352121651 140250226594087826) (.w4 63122943289232203 28789455763475822 119139517469887806 56936785989640047)) (.seq (.w4 45106625086816302 140250226623976186 164318046372037674 281800285212450374) (.w4 188661062115855550 72975598266294154 62981960988297046 68048665287264002))) (.seq (.seq (.w4 22031251763824530 170790175696293210 176701158802395902 64255603532695110) (.w4 63263912712407902 119138542474829690 283559674559925734 91974381823532069)) (.seq (.w4 73117285002577666 283094336176587650 64255311472828282 285631970489470266) (.seq (.w4 138846352094463558 292951002748097298 271836389411037047 14006504798361454) (.w4 30056003152318090 256085586 0 0))))))))
def a8 : List (Nat × Nat) := [(462,91057290352181338026588509730002575498),(1348,39879821702230441516413192067491422253),(1464,90671834813565539793084421),(2025,5071181817606836204607390644068410),(817,42374274325365968449684558281144016959),(2021,21293890831147525938555979952951308371407918970441566123327520),(1566,2676289531125607804844397145556573532402868269),(1378,8855365007415480311921),(1180,699654776322783254608123509287028877705227),(1661,623994322949972406163873988705),(363,6734265105730709440099676890439691),(723,2035342668982300561539373234794512663519583949849195192367),(204,3163380611221615012673619214001074657127354009292435062800),(722,3958728039503798985811114886063620695869890607),(2013,1779568763479072479992881823835899234194817919158967710191048484151308),(1953,1741105770002453337282272870544906436132607760142895775755)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165721495916191365 51166428675902870 48343337987932218 173604830854579546) (.w4 174449393343077302 140246631739495190 164175286223703754 272683898277266474)) (.seq (.w4 171774341788930914 194013763915943834 28746940923445534 118717906390682970) (.w4 121669119939255906 105062560202560998 106049633872185238 221175532309254046))) (.seq (.seq (.w4 38211536019850650 176841930645115642 125190275879605142 3449213226393622) (.w4 171774341675948434 133216749527047750 233839595493335174 50461159557535114)) (.seq (.w4 49476247437774226 164175286113338706 221209475382450578 29908878851382881) (.w4 203015624516504942 58938111933354754 130964421329624669 218922821868915338)))) (.seq (.seq (.seq (.w4 56791869498136038 101966107871872578 90708517499898086 106047628127176690) (.w4 171493845912590310 176841930645639934 289008252763706262 59044704425023890)) (.seq (.w4 165160478651912062 221168965137797998 138846472361021338 272684804431483666) (.w4 117172648900927414 241016945406315146 277608632146403098 171774341682102318))) (.seq (.seq (.w4 72944559554760602 94929611364042494 167974188874009438 351906222375154) (.w4 188378599284608802 165297900440195762 139542527675535958 174449346098829814)) (.seq (.w4 164038362510067270 230317004955128378 72170645557822 292949147329042574) (.seq (.w4 194010907792707434 263643637477482422 94931595587682554 239853173686078834) (.w4 27937699378038018 48204065083293710 174308651632890546 37511550856663902)))))) (.seq (.seq (.seq (.seq (.w4 174593175956953490 130922769910665066 104358155546466978 28078363827837126) (.w4 231023823393588998 171068137344145382 176419761131426606 164175286081491866)) (.seq (.w4 272683898277266474 139546461841199970 268317982456709919 185424765609643658) (.w4 101970329807296590 90708517499898086 136307493788911510 122232108564813798))) (.seq (.seq (.w4 171634587741786874 176560563047961394 133216852560252818 138842546851356806) (.w4 285632060778025746 140669024559107510 140528106769942230 90954714741806474)) (.seq (.w4 70864067790441398 171211090981620278 197282934137754378 280141967126765469) (.w4 273666479389605962 136304268211460558 168394142287856986 123078045503001414)))) (.seq (.seq (.seq (.w4 174449393343075066 289008252875117334 230317004955128378 70675996938814) (.w4 138846472361023630 272687600455193362 140669024559107510 140528106769942230)) (.seq (.w4 50455245442618762 139545512619083330 123499050907140966 56514818341673462) (.w4 171774341792075238 233879461429579466 136307661322131533 171634587741786874))) (.seq (.seq (.w4 128987868993979239 217798489540861542 165441974932807266 68329775190184866) (.w4 80152024779917298 62982145858539034 166140607160323006 233837323454710886)) (.seq (.w4 122237077887846150 289008252870398770 174589868893606650 171774341675684410) (.seq (.w4 194010907905560266 38738929152892854 40463232848299250 231022109701636114) (.w4 139542428766116002 140250226622269242 164175286220033510 164318046372037674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174593175963897706 194010692933196278 106047628329558150 171071693577066470) (.w4 273664709844960103 283234201817383510 221879073561972306 52428444594671506)) (.seq (.w4 138842546851348982 210509079770111558 29484634816320873 223702665215279106) (.w4 188098056341227654 200765675825598126 225540176894694334 165160491473372574))) (.seq (.seq (.w4 30614696567052126 69456358085692954 63263423077222386 17669124039838654) (.w4 171071633447519698 176841977892770610 125190275879605150 37511550878818326)) (.seq (.w4 138842546851348578 285632060778025746 233844277057490634 243407468364858215) (.w4 165018641549168510 225116615624688742 140668101060134142 164031267269841710)))) (.seq (.seq (.seq (.w4 164318046372037674 233844277000868706 353705628474294 272679818000663898) (.w4 138842542607897438 225150717739471634 116884466214702881 174871365260608674)) (.seq (.w4 230318044463170662 138842860423418430 79173187698266898 167552238563560698) (.w4 170925948079113458 164318046372037674 233844277000868706 42152073912720310))) (.seq (.seq (.w4 30615542690545674 164178996965088838 194010907792707434 106891691369404670) (.w4 16823466610202966 170925759278291322 3449213235827502 123220999115053458)) (.seq (.w4 353422166523922 174452438472394074 42439054157910586 268322397558346998) (.seq (.w4 63122853090888614 283236383667455754 119981970910414262 176419838440706810) (.w4 164318046637985254 38499320304440162 48202600547288238 243410848586863282)))))) (.seq (.seq (.seq (.seq (.w4 176138264714874450 272684160215880250 233836271220232958 140249144404152010) (.w4 188843241817576210 29352139390256121 178388118837595914 41028746820127958)) (.seq (.w4 139541659982173830 116187092561235482 63122883191311518 220327297621100286) (.w4 38072387641478550 8519722741075594 21744455415961858 175716516165124174))) (.seq (.seq (.w4 128986176739806618 225113377266931550 38493148355429550 168393875843776570) (.w4 170926613995393862 174449436294451966 56515037418165014 37511550878814098)) (.seq (.w4 138842546851348578 285632060778025746 233844277057490634 232427981348307815) (.w4 249603074682979682 37511550888514298 272683898277265506 57213947835028322)))) (.seq (.seq (.seq (.w4 65099663397554750 106049955994733374 52429875016048758 273664130075266450) (.w4 140250183672730362 230317005189352934 272684125825339966 292949147464176482)) (.seq (.w4 194010564063861238 119838501946695475 86063617812370919 202875999342758298) (.w4 139545353623766326 140668882889807642 1623525591287254 47358811278349798))) (.seq (.seq (.w4 48202600501019738 249603074682983054 122234384967735338 268324317390768474) (.w4 69597890065012710 106188464408824242 63404177740597146 283236383667849198)) (.seq (.w4 170790158618658594 172901242316722942 56511485480866654 164179099998424978) (.seq (.w4 164318046372037674 174593175963897706 123224611153584054 128986842347674102) (.w4 21749668477769098 14426960711583010 14460826356096610 0))))))))
def a9 : List (Nat × Nat) := [(1571,155351580019952069734948898),(1661,9298239990323370786963),(1495,2821364166937325218378843592260305389896458269),(217,8855365007415480311930),(1651,363991550225190024469620842541),(1996,72543150140747614715101212),(102,22695396540673797607835792545081900077467822116327856436694790478531553952501002674472157543200292875)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64250921907719705 283240537087479086 62982210127726518 38633546515941126) (.w4 355080077246526 40463258610761742 223143018123952630 121813632824318902)) (.seq (.w4 171493845918883634 292809664001282814 289008252841690694 230317004955128374) (.w4 272684125825339966 194010693150380898 292840463268520070 19499802258512333))) (.seq (.seq (.w4 2608967354875906 164171424934466102 174589868893601890 139513696734090074) (.w4 174872769620411602 2607279259323782 171774341675948434 136277649238597190)) (.seq (.w4 72132255655204942 292527128203167546 80156646300786482 63263586306819934) (.w4 122235669240286150 172901242316460810 289008252875379618 38213863892916726)))) (.seq (.seq (.seq (.w4 2608967354875906 164171424934466102 174589868893601890 251013662299591514) (.w4 292949147226677378 194010907792707434 257450698375628358 63405552163165350)) (.seq (.w4 63124528150809618 136312883967762062 229618553155158510 351863263528566) (.w4 106891593477326262 217798880516051634 71943083466338 123083869248624854))) (.seq (.seq (.w4 3455204667622246 164034552971985962 140249144255386174 170934619634603402) (.w4 174311700988236542 171778821336404830 279126564992914198 74949719910325510)) (.seq (.w4 139546564971397934 170934624089480134 634463468723998 9218865992369506) (.seq (.w4 168393875843776806 2607923622384478 171774341675948434 119137928335138374) (.w4 229613313454282123 232428531229855434 122373030731776846 10345783803188618)))))) (.seq (.seq (.seq (.seq (.w4 48204069378261010 168397513837187726 174449436292619190 37511550856662338) (.w4 164318046371253562 174593175963897706 44825120062608779 290835228760014942)) (.seq (.w4 140253460701322182 138842546851348554 58516938944615186 10066422095479045) (.w4 39054655425807438 249738679748464418 74946709233533142 172760483466252158))) (.seq (.seq (.w4 140253847231730522 119135428770729446 138842546851348554 285632060778025746) (.w4 130958520114644407 1619642911753426 40462042936575050 51444888646654150)) (.seq (.w4 164033822775382778 230316979265012778 272684125825339966 169945690634654562) (.w4 215261224756251154 289008252891762066 171071693729243270 120972442103481783)))) (.seq (.seq (.seq (.w4 9224213345799970 271976521441287782 74381203687280154 228350571323787346) (.w4 175856836939153502 119421078240953782 230316979261345682 272684125825339966)) (.seq (.w4 63264269279630178 194010358077393862 285635672860724710 12562606627689266) (.w4 130963352066392070 292530503980877906 292950401589646074 2612463366508434))) (.seq (.seq (.w4 138842546851348578 285632060778025746 130956462696859063 139541234806489150) (.w4 38076300311200894 38211798061879958 133208138163355650 194011788259296894)) (.seq (.w4 174449436292612170 289008252841697414 230318044455178806 285632060778025534) (.seq (.w4 168363142291197802 32022939222612486 164175286113345658 230317000662123562) (.w4 169977069670830654 267336157246328733 171071465987447990 171916165799023406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164175286081491854 39619898759906346 138842546851348574 44830218202059538) (.w4 75369183543234186 125194936047177298 292348733584777238 133209817560191698)) (.seq (.w4 137293699936752350 164318046371907674 174593175963897706 139543476831585530) (.w4 292951002744162398 169984418466434534 38780176746349653 173607403657957154))) (.seq (.seq (.w4 172901225055330450 176138213141713754 165719537300083254 140667203617886758) (.w4 258607430640803246 140246116337652322 3309631061296378 194010564104228490)) (.seq (.w4 230325719525433478 174590096441676350 293407751175086006 38773571081798749) (.w4 133209010051940690 44830076366299282 137293416394588254 75367220743180158)))) (.seq (.seq (.seq (.w4 292948726472052306 164038362510069650 164318046403760698 138846249061260870) (.w4 165725162661319442 17662561277254118 38778317006638482 174449436292618758)) (.seq (.w4 3449213226390070 174593175956953490 17667692860514230 75368861399718266) (.w4 172756476143275902 140253847282979674 37511550995205606 174593175956953490))) (.seq (.seq (.w4 194011869834715062 137291715670741591 234684900790704506 174308651617682898) (.w4 125190275938194270 37511550878818326 174593175956953490 59322076699795382)) (.seq (.w4 8093589051737174 292528008715503058 139545156044265850 234683758369376310) (.seq (.w4 174449436294320726 289008252841697414 194007772459504182 138842546851348578) (.w4 285632060778025746 284644952584131159 136307987739645926 2611999625908126)))))) (.seq (.seq (.seq (.seq (.w4 271976521285567734 139545409565036058 74944995393210434 292950358538260106) (.w4 230325719525429138 272684125825339966 121811962192139106 2181479653020246)) (.seq (.w4 128985923112468694 223141587758810238 44826266708155318 170925784988065690) (.w4 125190276099806042 230318044455051286 285632060778025534 273633903112687466))) (.seq (.seq (.w4 38632490214293994 492660673151038 223141587780046418 44826266708155318) (.w4 164033822775382778 272683898277266474 288482003416978274 72271936631539745)) (.seq (.w4 140670849879185382 139542579103079350 288445478921111366 171353112765074822) (.w4 138841812451398450 224547243833922322 119841662906076506 195000300848879670)))) (.seq (.seq (.seq (.w4 63263423098067994 215261392299822014 136307171721285530 273809076571932398) (.w4 211739630901204614 39625533882434770 137293678470827546 290836306825250882)) (.seq (.w4 171071650672742026 174308655856292622 164174560212620126 272683898277266474) (.w4 288446724521136994 7530780865105547 164318046371905610 140500074411266914))) (.seq (.seq (.w4 258466302190362774 3312603289552178 121954361719855506 140253782816130150) (.w4 294642282602798662 203862540494512278 170933567428297934 164318046371906602)) (.seq (.w4 140253782816133986 40187361763106374 11892702419288070 83816886056321914) (.seq (.w4 2749434204069474 171916161503927474 119276166142692674 174589868893601886) (.w4 106047628148017138 171071693577066470 75228377326748774 240750162))))))))
def a10 : List (Nat × Nat) := [(1783,2981818779443760547261357301800989),(2081,1080977173756772499),(1378,8855365007414607700080),(1657,34230602707765148553024234621730414623),(1173,8855365007414607609903),(2049,4868276009668638746458477959045199),(930,39880917071205488610987856939197259806),(2066,2312459643304616969076133983412253),(1836,7040590156879968936877270481878262323015553780346416131051087155863740444)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194010624435756209 138842572530720774 272687600455193362 258508401568587910) (.w4 202734192369796809 140673551382414798 128988203865545906 164174560138305610)) (.seq (.w4 130956334114997290 125191916658298570 164318046641659926 174593175963897706) (.w4 172899734824099766 112809606357684990 210617940072270394 271697490161114846))) (.seq (.seq (.w4 176138234585093990 164318046533391258 90710639405895530 106047628159552426) (.w4 109989574876269638 122237077887715074 280286342523327282 110025691327566610)) (.seq (.w4 120968160008410269 83812531066575890 17241525841891922 1622138438750926) (.w4 136304272506553438 2603873547917678 75648700064271954 63264269159042942)))) (.seq (.seq (.seq (.w4 170929409987120070 172760504828105482 119421005334385458 3316133546758034) (.w4 194011667966004874 230325839937080806 272684125825339966 139507245705270114)) (.seq (.w4 42153177756271798 48209592706207314 39625220253352178 165159508040158858) (.w4 164177308915406218 140248727648801342 174449436387382062 171778924519035746))) (.seq (.seq (.w4 634608392183942 8515913023292578 174449389121245874 164318046403760698) (.w4 140914702089788998 26671451898486810 253685466842334346 111536385910312166)) (.seq (.w4 122516147853402070 11893501142303610 12456455333021234 47358166979248138) (.seq (.w4 172615957588280638 3310971121111854 123361607759891850 37507754033486610) (.w4 174593175956953490 62982200418213814 251993288335496866 171634600594049670)))))) (.seq (.seq (.seq (.seq (.w4 63404426979745819 294642283704027742 121672611978747930 62846729584579322) (.w4 164318046403757162 289189070996840006 90854400356327417 38353858471992654)) (.seq (.w4 8373887266131750 46796917876658722 127158238659026970 171634600506363714) (.w4 164318046403757162 121957750458621510 116468013399973915 288022965797587830))) (.seq (.seq (.w4 137571283803118338 355582604936954 273671938363170286 167975292670646790) (.w4 249603074732793982 64677700068380074 172619745775650902 280283984587854590)) (.seq (.w4 119278665820869470 37507754127856182 272683898277265502 289184076053287778) (.w4 129552807520177729 272546373480941306 292668707563445430 170511084428662934)))) (.seq (.seq (.seq (.w4 280283984587854590 176138213139223390 230317000662258234 285632060778025534) (.w4 55943891585830282 4299844253450534 170649399519150902 635029220331094)) (.seq (.w4 257058270213375534 120408461234216166 120686560315377202 92683167542609674) (.w4 171493854655356922 171775381064848126 291683643832865558 117026861665815154))) (.seq (.seq (.w4 33256764037730114 33566253908820110 250021314146926946 127163852209069390) (.w4 137432723692259954 39761980556382970 43417745050239070 37510481281621958)) (.seq (.w4 174593175956953490 273636394148634550 294357913778195286 171214685867934498) (.seq (.w4 164033182774137690 170647926223078506 164318046375837770 43426231956348486) (.w4 61720828830781014 167971483219596254 37507754086178842 174593175956953490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 267761984996220854 3308475587566842 62845333917834491 75226479018970654) (.w4 53551007551786582 38351276990727482 211108380475446 232710628885202014)) (.seq (.w4 174449333178402250 140246120747175234 174593175956953490 132610842335453110) (.w4 290976674996619354 42296715765292610 289146112803807046 292948726451344174))) (.seq (.seq (.w4 230317000755840106 285632060778025534 239185124757643291 132506645345668658) (.w4 174308651525019750 52151793022343318 39759485221935622 174589868893601886)) (.seq (.w4 168393875843778166 164178996965088838 229476230766041191 37511860124588686) (.w4 230317000784550038 58203505024897598 272684022661709834 30932073411449694)))) (.seq (.seq (.seq (.w4 274653153534745585 26394801007166826 82967113883910786 123217571678062926) (.w4 171634596331328246 82932841113652598 48769437476128922 109849554831217622)) (.seq (.w4 116885746214444642 257482969520082526 116182084526609574 63404611551037862) (.w4 90426608728475390 111818371975815182 128849124226174522 172901242316460810))) (.seq (.seq (.w4 292948726455407382 171778658198032274 92256874688711671 201895784803405074) (.w4 98594352444673230 102953018337462250 90847975084853002 79871262952196618)) (.seq (.w4 64673151666031722 219762530912503902 243270377289614214 12738385554905398) (.seq (.w4 351858867373514 8516089116826118 249603233597167766 171071685033005826) (.w4 174449393344647950 292948726455407382 39763350692498750 230317000660160402)))))) (.seq (.seq (.seq (.seq (.w4 285632060778025534 280287532302929270 26670824768639762 109846294736342946) (.w4 116885746214444642 140916699253640566 31740441925457546 12878590489067858)) (.seq (.w4 59641245323431230 48765851358139509 109846711451582470 115619787570351094) (.w4 12423372385225978 196546231156016830 18791742619190150 22448537944657830))) (.seq (.seq (.w4 38078009708449106 19915533621067822 492647795458574 164178601824814750) (.w4 129126875349192054 108442398836854102 24243852475569118 276901732050732598)) (.seq (.w4 134616316252979322 106898620100976226 260297513160085410 257481053979739882) (.seq (.w4 63405784091399334 90426608728475390 108440672255287310 172901242316460810) (.w4 39763715772060434 94790579068797994 164029622161313574 230320539681362674))))) (.seq (.seq (.seq (.w4 129131973726900798 171215871382721262 60735511722169310 1626832681633194) (.w4 89723840462522578 106047628148017662 170928572426557414 172901242316460810)) (.seq (.w4 7533336164897338 164029622161313574 230320539681362674 129131973726900798) (.w4 171215871382721262 54113956346958814 238803435338794078 140950495151593881))) (.seq (.seq (.w4 164318046371251242 243799552743775814 230318044339314406 285632060778025534) (.w4 123359812463533799 238765218691096294 129126725049192230 170648467456329822)) (.seq (.w4 289152804335063790 171775424115708674 119279301588880706 164318046371910198) (.seq (.w4 289189070996840006 84656406082553809 82685441291914586 75792813377915178) (.w4 71286546575984458 66219314073504110 79136522 0))))))))
def a11 : List (Nat × Nat) := [(996,1080977173756665968),(300,2981816303564678190768725433098271),(396,29910794325047907145105535907414614028),(219,280426568638542305470397879864337767850013),(1696,34229913036503402877711165616503889931),(1638,5111672344088516512911635304161309),(1977,5152326312811484841101711234310175),(2054,4868288396926532909893611778842655),(603,170249424087119492638244661472002184323049994349977147450140951033532930273500819877475520846651033056125201280106510)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 90847975084853613 79871262952196618 30895677707848810 170930904548185210) (.w4 171775342409356042 172901250911114054 171074970729520334 234399878256725402)) (.seq (.w4 140246120509280822 223002181809671538 12737114437386382 8518258075172874) (.w4 164318046371912630 633488621636930 289148994651227490 164175604032413718))) (.seq (.seq (.w4 5603031960589154 273672926218493985 250169816975613950 124060265904410070) (.w4 259449570569028930 168399162993089030 289148994726859590 174452670404825854)) (.seq (.w4 176138213139226646 164175286223703362 3308475715748970 174593175956953490) (.w4 115338547758473142 33288081954511378 41734251017342378 253680617963854502)))) (.seq (.seq (.seq (.w4 171493846066731974 280283980291838762 42011671466939154 80153145766380478) (.w4 106047628171873302 171071693577066470 243265120141512050 292948726402449650)) (.seq (.w4 223140488231190894 243688152940872822 168255947298635870 230322219163263002) (.w4 285632060778025534 251993279929811903 127863794254677806 240068208634433206))) (.seq (.seq (.w4 234856978684125253 75932030426618893 75825966290503786 194995546288623197) (.w4 171491054294731254 128254358270186254 75794458367038786 119280267843672742)) (.seq (.w4 90707396550526730 215261224756250746 136839349353255730 234827824512178850) (.seq (.w4 121250974802576278 5002986323116990 243265120391728498 90712120923593622) (.w4 40182066906464622 211121323836478 39055853560725506 243693530449910418)))))) (.seq (.seq (.seq (.seq (.w4 168255397556192658 230318044305367066 171071431622984810 174590173875737394) (.w4 119421001146245046 289183994313515142 180501826807991825 94224296188117630)) (.seq (.w4 121248990751821142 17984172788747626 35258389422735801 22171744428164590) (.w4 17948086450978918 18225992240665166 35959555747546610 78698833444878))) (.seq (.seq (.w4 278734252909070026 32301141457176242 280287029688600150 119278665823490910) (.w4 122235570368483182 278766929011872426 285488458378320869 62278909301034870)) (.seq (.w4 35964606850207398 171634600626160086 121249158166156194 171774229977563766) (.w4 220927893037586566 213573066396995429 3589186093915466 75650266723884982)))) (.seq (.seq (.seq (.w4 139268538851331942 220890372248112226 47081721628270178 22172332726486042) (.w4 170929736207500174 280287029718618890 138987209836532574 289009674614541790)) (.seq (.w4 168114617224334710 285627881651504578 80152024779917206 62982433466943238) (.w4 106470875688537022 171071693577066470 120967275262678651 128711612330479478))) (.seq (.seq (.w4 164874274810958638 168119483422278682 138705588849383967 47083868962888698) (.w4 120826778192646922 181341758277257862 122238830349983902 49469779108500138)) (.seq (.w4 42717519406733859 111538387353010398 162770088745443494 62840471817228210) (.seq (.w4 171634600596145262 165863371418178402 120120595263327594 235242713969658502) (.w4 95775282026845818 215261224756251154 124909741609127314 292949362215821334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210866684219298578 212168792412717126 119840396098470526 174593407986111226) (.w4 139263500862527375 7817405448522230 41876143807073866 202453769878700034)) (.seq (.w4 90708234074660594 37653847386294022 171071650627392170 285632009145357070) (.w4 124908801123093826 120831953628373018 200059029162199715 134194266817366570))) (.seq (.seq (.w4 90423967270242046 10628418523043178 637074720496170 94792795368267518) (.w4 41869774498891426 53693145086231042 221731915063034882 3308484175270590)) (.seq (.w4 230324967986895590 62283539137889482 171634600626163574 174452670497755950) (.w4 121249587609408354 7814596470837866 278453365252656714 213155376704720614)))) (.seq (.seq (.seq (.w4 211125609890094 2468917084488250 29773437212366726 63411028409516670) (.w4 272681643289544446 285632060686540574 128708120459808658 2471900964950802)) (.seq (.w4 164733915381694558 92116343490813538 196964861668429166 171493845887028322) (.w4 285632060778025742 120827413960789314 89826315209346634 60308438355086762))) (.seq (.seq (.w4 774741290458722 171634600479234526 276938080461856326 173603383498446841) (.w4 4860470782791426 276908432201289650 174452438476591870 120827375144342370)) (.seq (.w4 61855111875592414 10068628739166074 204005665897779854 118719674852938586) (.seq (.w4 279155619308437550 22447687391714914 12603115526360410 278456149428082438) (.w4 63404736126457830 276903767940204286 139402069236451038 172901225136456250)))))) (.seq (.seq (.seq (.seq (.w4 171916170095435334 120828195501446030 43139967935778134 95774160851242514) (.w4 140253731425553886 285631974897552706 10345912856773835 166989344408277578)) (.seq (.w4 128704671511807026 285632060778023006 124908762468388162 165867949902077978) (.w4 224691156161955019 59188259290416290 52003723904484974 70375236901866))) (.seq (.seq (.w4 492682176176178 230323365810603326 42721788481314598 280287029719662814) (.w4 165864458096153434 20092194431632494 33854222979368553 251429329229120674)) (.seq (.w4 53974048741459566 47217442375663622 165860558364673338 62982200624121594) (.seq (.w4 294073797353736146 276904721377988470 211889185792135034 162481531273150706) (.w4 272684155920519938 165864453801058078 128706351069856878 138981957109482042))))) (.seq (.seq (.seq (.w4 90427377535189511 92256831757158354 280568977095200630 48343337987933506) (.w4 173604830889051482 64669432229204554 39900995670314570 171493854428860262)) (.seq (.w4 272684160215618302 171919558824760158 140253847231730574 171778928664317806) (.w4 95775548209700886 167835972605740235 39199318265628766 244390659294167402))) (.seq (.seq (.w4 236233013244527962 119421082735415882 3590397367881022 132927234238783414) (.w4 206817001366264379 62981961027619786 251290498541881878 119839734504424610)) (.seq (.w4 189503653092073058 21325979485802354 61862069713307250 232990918415156970) (.seq (.w4 8522041908199790 22173363733070898 132928149040333710 171071650602747082) (.w4 95812321726108430 0 0 0))))))))
def a12 : List (Nat × Nat) := [(1668,2274876115225664191897791960882010396769656864),(538,311311452030226198588291452508136898397686754372747322),(2054,72543150140740464332611615),(1438,2843671718116596670304815022124199484485804063),(1672,1732275311020505853070305167621720970878944414944753611971950178205701),(1507,9391617070988723176716978086514619338601369238301211772559386),(1399,182252436561928853493970868076003855522501368954872785304876736537),(1978,1557132214271949325124331735549367910705301513438786437125),(142,1373270165545346571360898608723602625073005318842098114589),(1967,50665057788806299432091002671540388469993469746350970783867282708847514566670),(680,29842521045326466186978027363213653041471604916351540335073566356541848168524893697335302)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 174590178170702497 140253847231733686 289148981738933566 95810732696474386) (.w4 189226584647992345 43179778234323466 139408722168321285 272684052870140862)) (.seq (.w4 95777008498577262 32026495240308170 289150411957404278 213573370384322450) (.w4 11896245669922910 352232451939658 32023957068121434 174452438439362662))) (.seq (.seq (.w4 140253847231733686 289148981738933566 95777008613266194 39900995912898171) (.w4 167270432728092518 492969914859742 119417229940817930 177862062657441086)) (.seq (.w4 633557080408401 60307987354816074 139402988386982822 92115922621892358) (.w4 273670615337470162 139263474954998470 177830644999067370 172901242316460810)))) (.seq (.seq (.seq (.w4 119421005334519366 122376488261979454 83816889342857914 50033712690830946) (.w4 171634587741785490 185992447662461746 89722921286961906 173602129384377354)) (.seq (.w4 121105594554588070 172901242316460810 138986986549485126 189402622586457450) (.w4 63405247301885077 111819243854170646 171634587741784710 176138213139223346))) (.seq (.seq (.w4 128677107519655274 22453485650772814 232852062169797642 36241481891778426) (.w4 48202600543225338 171071715094890718 285632056483058482 120826833996816518)) (.seq (.w4 189365956493774230 140253731425553886 232890601023673230 242561961155301093) (.seq (.w4 128706960696480998 78185505458165166 68330595449113622 61856056810473758) (.w4 106048946696554706 215262238564487034 122232035544341414 175992330251737562)))))) (.seq (.seq (.seq (.seq (.w4 120125225381989682 120826056592266874 272684160215094006 176138213245260642) (.w4 138982549958626626 289009674614541790 46795217069443747 39900995885796738)) (.seq (.w4 191055373322489138 119418058884713054 68333292720426862 3315655885293554) (.w4 120690515080742498 256361940244434450 28648404806082046 174311700986794754))) (.seq (.seq (.w4 121250588355138402 57492219631440490 215261216166053814 206431931738951058) (.w4 268887765448459577 191057318863507318 8660417282246990 106047628127175546)) (.seq (.w4 171071693577066470 206395454490873702 191091566938361154 22448499397564045) (.seq (.w4 206216475675788398 132926667293924858 39899947934487862 206395454490873702) (.w4 285635054272841154 138982549958626626 31319153047178718 289150411922804506))))) (.seq (.seq (.seq (.w4 72003227784939 272684310630044338 165863371418178398 191088242554504058) (.w4 35260438112703565 36381905651965298 232990927015837850 272684714270466094)) (.seq (.w4 174590178079088414 121249587609406786 39900033587024490 190775168570459898) (.w4 51722519659611570 74236461778426 47923406279737354 168396332833113434))) (.seq (.seq (.w4 164741190886036294 141370822236770838 171071787955593262 174590178170704690) (.w4 138981914194678550 273665963846996754 203860186832209403 128707283079989038)) (.seq (.w4 139404195254964086 47078276888862718 268884110431297586 22170211062715326) (.seq (.w4 62840158536406326 174452438429140078 140253847231733686 165867949858426734) (.w4 171773027389604730 47891762096971802 269165585417307838 167131433607729738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 224406764874043942 23299860450312926 211413356184342 243272954168934402) (.w4 28641721919799390 75648700064009802 31320389906534246 165862052878680310)) (.seq (.w4 285632060686540358 119279301588880706 171778928664317806 11860057305849878) (.w4 351944660418922 174308874954545554 206430351192560478 126738036038245213))) (.seq (.seq (.w4 39903310709459038 492583393363022 166427154496029026 37936932888056450) (.w4 280283666602459374 51866894908461914 119420000178869994 187925563084316230)) (.seq (.w4 181206115645986094 126735325945730662 128706733125865318 47358480553025022) (.w4 492591992473086 164599302339888250 191055454888464918 31320389885167042)))) (.seq (.seq (.seq (.w4 174590178079088198 171774345929105334 132929115659474231 118852918605845978) (.w4 239046856672872186 119420992398100574 68329633404882238 122237077887846150)) (.seq (.w4 494228488524594 36241348519855230 164599302339756042 171774345980481458) (.w4 198232846748717914 35258767392312666 120690748028945394 266065645685511246))) (.seq (.seq (.w4 75929092649454902 280283937341771622 51865464684350786 69457186820130938) (.w4 215261216166054082 164597713325329810 90115297788890698 204142151456197998)) (.seq (.w4 180355767962373826 171489812982072806 292948726453834510 172760534892745722) (.seq (.w4 168116172008657654 90714028011750850 122237077887846150 49188952782869298) (.w4 36241138055054846 89687716492279818 49330914265337258 22167771594953762)))))) (.seq (.seq (.seq (.seq (.w4 170931170883080970 170790214350869290 53031200415617830 134197440980127397) (.w4 29485317731323766 121251546036247666 90147693542809287 119424217828499042)) (.seq (.w4 172619745873174662 171775368179159854 90714028011750850 62982631035438854) (.w4 172899734824094654 494099497423614 40321301184971902 244673190996902415))) (.seq (.seq (.w4 62284282350998554 10907303649804814 75653789600258542 239046551966911882) (.w4 124910351444680478 162631107899629590 40462042984813078 352159434736962)) (.seq (.w4 71625028469882 141375830224995442 171778928677426018 239086525142076066) (.seq (.w4 277749090451529313 18969614428214694 126705056052352589 138697522841584362) (.w4 128707227154714342 200911116451520302 170931170740866934 170790214350869290))))) (.seq (.seq (.seq (.w4 163049351835882278 273667703289451819 120964904442600422 132930812093076778) (.w4 32018764421732650 23580824414258054 633926445105838 40602780423225346)) (.seq (.w4 223140522628023410 141375774334456390 174311700987056906 176138213245260642) (.w4 95777691411484526 292949362215685598 172760534892748826 90710553413227254))) (.seq (.seq (.w4 122237077887846150 139229537308185394 278879684843864914 170931170835898158) (.w4 170790214350869290 60729734860477222 111535965037336670 219519027902352810)) (.seq (.w4 75365249518603849 293791330284535826 119419519171364486 7535929272143726) (.seq (.w4 59747313950854730 171489155898870262 170931170834453262 170790214350869290) (.w4 204444454 0 0 0))))))))
def a13 : List (Nat × Nat) := [(306,1639259959130270744277778418143544120155684875),(1769,347125901395311704450581960771445793316940),(1345,172127261507673549948566184925147642958765005776347167),(1829,631420755329798770000057983123),(1938,17780331215454958890327328985234776075),(202,326690016035193329434971917438600255651872),(382,212355140607793513654647354480923829837829),(680,594273485952945883813694152735),(1466,18943649108112969397401829115978579999),(1357,2297250369225353906522739288566238315433910303),(1969,326283165812329304182550319455406930567037300219551769),(134,40377328187443300991001375471614039589047190716428),(1427,90673605921682344372445189),(1158,4868288396926532738750226922463242),(212,8965456455895747694167700902748218),(1559,247509225667556127363819055610693906717910685218752794601176138320093249388317054485753871295980429729796)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162483013158246493 205237141497250870 89720378665274794 277747857898147702) (.w4 29913414531882762 135182414291735814 121105577274704790 171919558822007562)) (.seq (.w4 140253847231730574 170931170992393694 172479004083163946 106047628148019986) (.w4 171071693577066470 219520376416178818 132899906464325129 61859767701537618))) (.seq (.seq (.w4 204708622312505990 205274085725373406 246506699459330654 12877512403125246) (.w4 7535784317884322 75368792752200994 219488645171841126 268039634116481654)) (.seq (.w4 85362262558441566 105766153145485842 168112512736365510 280287029719797138) (.w4 119424475668222810 95777691411484526 292949362215685598 171071685032484890)))) (.seq (.seq (.seq (.w4 171775368179159854 287881841938567707 273668296106903886 29766895792754370) (.w4 171634600660114694 170931170883343154 170790214350869290 180080645067707174)) (.seq (.w4 231724285326332770 174308703100014446 90960388532936630 203859164630158262) (.w4 52146952564707010 39907975142245830 128706733116165990 191054784834772982))) (.seq (.seq (.w4 174308874953228382 71805573337950 285631974754163002 185851662957911622) (.w4 46803244367943682 138698012649398366 119424312407820382 174590349929939038)) (.seq (.w4 72170526803174 231724285368670522 285632052096601966 196970590235893318) (.seq (.w4 213153040254963574 179937159058234818 172760487649678074 174308874899362550) (.w4 72170532836190 285631974754163002 166427965345734214 185849632438293122)))))) (.seq (.seq (.seq (.seq (.w4 132933363253186426 261420256164250518 255935050328774406 119421134181179146) (.w4 124910351501036862 170934619712593942 170790214350869290 180080645067707174)) (.seq (.w4 227220677106537314 231724285368664426 211267456144222 138986986538867042) (.w4 272681806573674522 241576029938032395 115478448629157606 109848987761314882))) (.seq (.seq (.w4 132935308873369346 261428670088414086 75368792752199430 139404727895001190) (.w4 61862069803880294 279578789509662458 3307638107603306 231731303291093002)) (.seq (.w4 179937854749612346 172619745794790710 172760530597909238 174590178079088198) (.w4 119421151365373878 124908762326179974 95815865073213466 284222752995740085)))) (.seq (.seq (.seq (.w4 61719926761430442 168395800118630347 40466153218704734 262550030214824078) (.w4 258886998535242074 3307560800945650 231731303291093002 280287029726484794)) (.seq (.w4 119280349450539866 258923011984920430 61722234179362597 135149004722210246) (.w4 12177488566750298 260294085871472498 12885608671418770 119280349450411590))) (.seq (.seq (.w4 42718889371963246 163084806759186654 238588623492025433 63123905404148778) (.w4 171916114259156682 253685465895768974 41731807174135210 219767073212162)) (.seq (.w4 12181689051848290 135186820802875162 62139846813748314 172760534848576742) (.seq (.w4 122512222095089438 132929428974404686 3308531454908342 48348466331851154) (.w4 174590178068594702 165860433727262586 285630974017215678 96162285324148294))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117032123012155834 273668296222378570 33292312503976698 12175066205064962) (.w4 33567168959676706 47217429490893154 94086406180767034 3308484373974722)) (.seq (.w4 48348466331851154 139405457936024670 165860433556608310 174311700988107966) (.w4 138981909898269534 39903263655403506 258927036329172918 164597554502506897))) (.seq (.seq (.w4 247068755237376866 139126358188429174 197952244687634714 36945027513390110) (.w4 7678024988295454 272684155920651010 128708674543492894 291401218445382314)) (.seq (.w4 270568123262537582 285627950369807942 40187569000579355 28921921088454662) (.w4 135182452821132186 260298230537198974 253824211341869338 272684121560780030)))) (.seq (.seq (.seq (.w4 285632060686409502 171774032414707006 106047628148019882 105766144599853434) (.w4 171071693577066470 33006688429179163 154042362939115190 154604814763364638)) (.seq (.w4 155309124976447746 156012163878818042 156856571629867242 157560229007659222) (.w4 158263890680287418 158967548057817246 159671209730576518 160234116734849126))) (.seq (.seq (.w4 160937774112510018 161500698296782890 161782156093886486 162063613890990086) (.w4 177685453623857142 117590537506328550 197951634745659358 47360026750947274)) (.seq (.w4 215455019241454 162486393292652554 157141585551492214 170930904475048326) (.seq (.w4 171074738730898222 174308149051727646 174589177321427754 138983189779780342) (.w4 155871022675202866 248197369456726822 37226287801242190 280561619703365634)))))) (.seq (.seq (.seq (.seq (.w4 160519362689041714 9926247276021466 253684998706763062 63264647170952214) (.w4 51868333759335366 128712333807129258 75507958307163666 250165071034386310)) (.seq (.w4 138982081623564274 171071684984381466 280287029719798574 171775501433246554) (.w4 176137826592297878 292948726557381470 74806159581089682 277432960556142210))) (.seq (.seq (.w4 74030290115710 38212158870586226 106049324727992338 215265292244812858) (.w4 171071633447519634 164030760463700786 269590958971356202 230322171925830874)) (.seq (.w4 43422843318506046 51025690183311286 173608636276613066 61717402455056198) (.seq (.w4 43425742356418198 131100863793274074 75507945347812862 172901276676196230) (.w4 176138213139223390 164178833861840194 174593175956953490 51025690183311286))))) (.seq (.seq (.seq (.w4 173608636271239114 272684160215097158 171916084299633502 164178833861841806) (.w4 265645798772280810 185703405898104958 239327326768531198 286334150284744678)) (.seq (.w4 123499029491817678 46942143678841998 259880072312856046 74102060863127626) (.w4 176418266437191750 119421035397714686 230318117577760754 272684125823767102))) (.seq (.seq (.w4 277437556320834402 90709003006319742 63267168253968386 163607349663958078) (.w4 229199926911634374 122232039992924818 37511546468242266 269586857528459338)) (.seq (.w4 43423706410458306 172759461111340250 174593175956953490 171775321041474302) (.seq (.w4 63123303180112690 83811603382077742 122372803139542626 293089867610393610) (.w4 8945605481286 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1559,2676369849893852803530789000590857309721452555),(1522,13577375657532091801679),(1922,4178493325460856424756996179509279),(1131,8855365007414607462431),(974,61661157314008753346166800),(2044,280426071111151104534742940845629291872272),(1932,18819075066890608122490730888320682468378618888217),(2082,259753546350634435826357966545413477076405369794468157055378669057934875874618618713703989260)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61721293784424585 43425742356418374 128426817154784474 130395540035798862) (.w4 230325680882126294 250165071150256698 172901276676199162 174590178177785414)) (.seq (.w4 171916084302782390 140253847231730574 290555664197587374 42475858842813622) (.w4 252981641899740713 249322166670003546 73995894326594 292384217265274890))) (.seq (.seq (.w4 63262735856370802 106052507300594898 50179483969855558 171067712142378434) (.w4 171775424108630834 164034402706459970 62843010405827690 252805420526673906)) (.seq (.w4 79448238665178498 136453621480360578 263961515393490530 38915085918345686) (.w4 47078130816450566 2604968709790106 74381770613263902 62844994536802358)))) (.seq (.seq (.seq (.w4 172901242316460810 159253408208589586 37510820618641394 174593175956953490) (.w4 74946712411676598 79452261815783298 133071450823920258 90705416726711642)) (.seq (.w4 62988334838384102 105765805241206534 170932248921705414 172901242316460810) (.w4 164175655478170462 139965702177752170 140252855251049698 74944969674522698))) (.seq (.seq (.w4 272684211748411794 186970923818622902 210162206510354862 94654712154621698) (.w4 232717792978341662 355578231456038 122235647609870678 39763350702199642)) (.seq (.w4 2611582911972394 171775432597641618 252806129319616438 133071450875693390) (.seq (.w4 3453061619193214 61862434931543950 210196736882443666 172901242316460810) (.w4 119421134181176158 126876853686571578 2611582911973442 171775432597641618)))))) (.seq (.seq (.seq (.seq (.w4 73961482303905718 287746116589913154 210232329367652434 134336773857938585) (.w4 139831128073641570 123499033912346214 123079205031714374 76774977990071719)) (.seq (.w4 240878265201659654 218080462832075566 53134958244728154 114070339391264514) (.w4 123076864213191186 49331726024900902 58342258076090370 36100662609249674))) (.seq (.seq (.w4 122231739182026438 163753060601102354 249604745432727650 43002606497110386) (.w4 139969846816346718 128849042504752354 170927966746511426 174449436294451966)) (.seq (.w4 164038323849990930 37510820618637882 174593175956953490 159250173973831606) (.w4 87755726544150662 198373456360310918 193482755531020990 130254970067683833)))) (.seq (.seq (.seq (.w4 129693265763308922 170932003996375002 208681279125132042 129973911718928193) (.w4 131246141283966562 260300412327626342 110555664507143902 114070940601092474)) (.seq (.w4 10347961401935614 71874228980670 49893220086382602 129831434712581622) (.w4 637048914248818 3453065811525638 249604745379517322 43002606497110386))) (.seq (.seq (.w4 174308655808713310 164175286062093150 75650246169134186 230316979392679574) (.w4 285631974787322430 231585837162499986 292950787911389950 210196298882162246)) (.seq (.w4 273666603995399803 168396367104773522 272263635516068394 172901242316460810) (.seq (.w4 39763350702199642 2611582903977002 285632060677101970 185676241454698026) (.w4 249598182801474374 273808758841083282 37511864420995886 164318046487642186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131527899666783814 50174377191837339 174444424091729922 178355649870369338) (.w4 129696160499174666 62982523668338014 173608090798852618 172901225091237266)) (.seq (.w4 111714356527177286 259310044266043589 38215367048364034 111676359011141094) (.w4 273668012587288786 129836000397427526 242842641536324138 130256310060123870))) (.seq (.seq (.w4 260440789097844378 2611582903977594 75648700063354410 186970923854404022) (.w4 171775428311978750 292948726455407382 164175286218854830 230318044432893034)) (.seq (.w4 285632060778025534 28648589473912003 204146282249031022 123643331798961590) (.w4 125047536951694402 210191720292353234 63264269219989538 49335058935647174)))) (.seq (.seq (.seq (.w4 49048653268323730 638457741509634 3453065811525638 229197964186817418) (.w4 171071650736445786 174449436294451974 287746735028114194 37510820618637882)) (.seq (.w4 289010138317131242 230316979261346222 285632060778025534 94648192324376923) (.w4 124062022394514738 232718063634553590 47359940916479594 355599696462938))) (.seq (.seq (.w4 8093876820443398 165445269358056114 171495598192919954 174449436294320902) (.w4 39763350812560706 119139143763690538 230316979392679410 285631974787322430)) (.seq (.w4 287746116558327698 223111073247600662 198791704489428082 174303458997633310) (.seq (.w4 230321905608495890 285632060778025534 228390579118083562 53974272225122285) (.w4 40039830469804034 234827309029196922 62840583531595154 74241278050110906)))))) (.seq (.seq (.seq (.seq (.w4 125330515311791550 171071422917317826 285632056391442206 292948726451347478) (.w4 187013718861090706 268040050766320693 174449436289992130 93101188146305371)) (.seq (.w4 26253817861475574 72277292477513850 63404478432873646 273668102792486906) (.w4 214279330797522810 168401250459652798 174452438475150090 128706441127600054))) (.seq (.seq (.w4 62841558558902326 159248456020987750 171778924369354886 48347607452947650) (.w4 38773854502685779 169241788438486330 168112512748559810 4152956354759762)) (.seq (.w4 40180568087527430 258045897939292018 196404694954614034 35959864986895858) (.w4 280278916380951214 119421086938895194 73961477939597166 285627950309641746)))) (.seq (.seq (.seq (.w4 130677045137180410 289008244393972142 140253688380855058 163612310236463575) (.w4 166703561613836578 229901496943055430 71590906109202 174590173875732950)) (.seq (.w4 73961478007754050 130677045137179758 289008244393972142 285631012726182674) (.w4 28640995909599703 79593617896082858 63123265444451894 134199605472200594))) (.seq (.seq (.w4 9226343648267566 131945452082109786 213716235021520218 214279330997535906) (.w4 8097536075961014 171073445963433010 280287029719798574 62840506303320930)) (.seq (.w4 171774032325055082 180185529274269986 187259687219429950 22168076583635322) (.seq (.w4 38779747197848510 228913255037342714 164741191092737638 208366810201264662) (.w4 16678893511443470 3871468527224430 211121265246226 3637250))))))))
def a15 : List (Nat × Nat) := [(2044,8855365007414607462464),(301,2981831158845407910283102070087712),(272,5940513700602010402846),(1412,5780991851035309743529316892033036),(1493,8965444067729609616973916195233808),(1328,8855365007414607462477),(1622,2256102842060333202540099773260062277106219593543906328648),(117,8855365007414607462490),(1162,935920755401477859411289939997),(27,1002108890734311057353124918030254117404460871720639220277016914017067417891259829760056712187969057129655670658000550253277807341415806430363269283088874952201932659359750)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47500347580024137 42715255836312894 39900995667038826 65799008616254994) (.w4 130677045076887618 287743500935957982 170790210055770542 172901276677509886)) (.seq (.w4 174449436394462790 171778924519035746 159283932653882690 211180413130444645) (.w4 74946944362451518 132477943165161090 124486283569337846 63263586306825190))) (.seq (.seq (.w4 119844540729854918 1625389684825698 47926253887101142 171071650672738354) (.w4 174311700988236558 2608653768397662 66219219771234519 124490934980511490)) (.seq (.w4 215090737114058226 76776305075625190 64813081739727822 251289545033582870) (.w4 130256511978900730 171493846063320726 72242186523579150 282674142375905310)))) (.seq (.seq (.seq (.w4 249461469581608782 279156474171952774 633879404678478 173601162957750282) (.w4 38073225120912050 78720343678194 29491330841248558 260440788851428718)) (.seq (.w4 170929315299794146 172901233726526218 171916165800337182 211183630102369166) (.w4 164178996965219910 128816432049364978 171070409500330038 74242801579302686))) (.seq (.seq (.w4 75368817397565522 130854672039611842 44548528456013682 289012985806914818) (.w4 121812576379278098 174871691711419270 46479916226253230 71814232867978)) (.seq (.w4 126031651367616522 249600227171042706 123923346492822070 121952678101982790) (.seq (.w4 249317708352753151 40039826174575938 249604745315550330 73820624540996150) (.w4 119421078440446006 40885658936249738 351845912484782 50180634839942258)))))) (.seq (.seq (.seq (.seq (.w4 164037159871912134 126035534100630974 121952678101982790 123780903903202815) (.w4 74100544740429379 75228079959674434 62843207823726706 285631953271721470)) (.seq (.w4 38069501373353471 223140818945639546 164316023671691666 262652513553027930) (.w4 132930709077033774 272682579596741258 180081876886062842 63123995690732946))) (.seq (.seq (.w4 62847137670694942 171071650555170682 280287029719798534 175714471668290394) (.w4 257238186470740842 130678943444836338 272682729867513310 175716103704613650)) (.seq (.w4 215930338992132970 166709441322222382 10064364836296582 227226170360404370) (.seq (.w4 105907723999317394 280287029719798526 171775432607077210 184862746729745722) (.w4 163472358830311758 197392679180504366 53551260718798206 70379696095518))))) (.seq (.seq (.seq (.w4 272685818128962558 174590178079088414 218889996505781010 29912207520894050) (.w4 171493845825422166 171634587741131562 180326627666236198 249043444772967726)) (.seq (.w4 172619745873172574 174449389049418486 174871691659383574 75650267651182458) (.w4 292949314971045342 105766144576393898 171071693577066470 250164585845296834))) (.seq (.seq (.w4 280287424844072186 188907499876323218 266776093349711150 246501713003481466) (.w4 230325079613969014 75650267771376378 53692848637284198 80156719340781574)) (.seq (.w4 215261224756251154 139404212554371890 262691652464608518 124912782343735186) (.seq (.w4 289008278522633158 174867688674497410 171774384620901238 285632060796898626) (.w4 231829882708107038 162627139444736318 211318871883826 90707757433953622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168117499091683078 63122844683668882 174308655854722574 250166247929484130) (.w4 45251356782305054 138700606628105746 292953901844333818 175293878284911686)) (.seq (.w4 272687600455193006 11195761288385298 11227450537614050 192607316670612481) (.w4 95213062082069294 121253899899439742 60728433584213306 25825705124102498))) (.seq (.seq (.w4 166285493703606410 174311933005075074 230317129587035454 53519582269349446) (.w4 168116953743689406 262690217845002010 175716120884482906 45251356932381638)) (.seq (.w4 138700606628105746 292953901844333818 175293878284911686 272687600455193006) (.w4 95212966639932178 187256216987178570 12322534100893834 12737389269031002)))) (.seq (.seq (.seq (.w4 352150856599026 280285642500145154 175716120935732058 38495957341244734) (.w4 121105989725000554 174593176018419926 94505371732843807 28641146347263998)) (.seq (.w4 172619745711954782 172760530597909238 135149301155827002 12318586832226962) (.w4 200762029297964290 168119109760914038 11195659045248286 174449436394458482))) (.seq (.seq (.w4 119280383811588962 126735489225786618 272684233233073222 112804465489183366) (.w4 116322907988757714 109847540307795874 215262113854327742 227221050873151626)) (.seq (.w4 272684160215089506 138700434923525018 284963471684603770 86908751363249329) (.seq (.w4 63124888954931362 194859679074293434 34978757096970238 166288865153712966) (.w4 219347727415317122 6826075325273470 170790210055766046 172479029851656958)))))) (.seq (.seq (.seq (.seq (.w4 176138286254723886 139119700994493754 171772005190409446 174593176018419926) (.w4 284924001009963919 176132969036978490 121813624292966614 139404122364384134)) (.seq (.w4 139263513679430918 75654343777257194 174867504084225502 44832524599497590) (.w4 44552234897186590 292948726421983662 11161450963473170 109848973858545186))) (.seq (.seq (.w4 35540461497289986 264234640863205034 110692802772539506 270711795168118534) (.w4 4859594634628866 227221050912476562 172901224988875102 176701304826568478)) (.seq (.w4 7533091429748030 164492267676178834 288020182658779669 28640996076359542) (.seq (.w4 166283269014226778 136030962512761474 53556522230554210 174311932914630942) (.w4 171773972266683710 174593176018419926 31320788213538742 77341835203138))))) (.seq (.seq (.seq (.w4 262264539575553818 75650267773082002 38495514977832826 119421086938766918) (.w4 174871691711419270 44832524387683646 292949361988013566 280287424844079126)) (.seq (.w4 75368851817992978 89692969316061030 171492544511936722 87752217604756238) (.w4 4863129311578246 262687477884327594 26673651916808114 227649443875327322))) (.seq (.seq (.w4 176701313418990330 175716120903880002 164038096338490218 44832893865761170) (.w4 272687703563772038 159245849026696034 4859353081159606 31322180741434418)) (.seq (.w4 129273024547589682 123505089594984170 75368766983183482 119278738786551910) (.seq (.w4 230325453353846022 175858636540678718 53974327876588394 353619723616618) (.w4 70577054352506 125927635875988594 0 0))))))))
def a16 : List (Nat × Nat) := [(1131,1080977173756665950),(2044,61661157314019749267750928),(527,8301760000130344517648),(929,510092957342890693004619907088),(316,72543150140740465674911835),(912,5940567744893627367440),(273,277689355198565814620952602999209375055901),(1827,150419485630798955421041870276576122036948923136065565),(895,280426070462079324923151475802632362377232),(79,931842602544097387921695253138982585726690434779233501189),(1251,7633728173296497853770972365782837713317788926745309987586053),(990,72543150140740465674911773),(1863,61661157314019749267734544),(1866,8965456469798394736873512691515420),(894,759800521878285529202911020713735153863474250051211245474954042541271821138225225246598940734622181819633508827235883355740995551258)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63265050867994105 105766144570362822 123080154260510694 175715034193266042) (.w4 272686500926788470 223140522590930310 159245836265394742 174312199203397766)) (.seq (.w4 243127809075945398 203861818938691058 259453337272915186 175716103706840570) (.w4 40462042980877574 71570332298451142 215261224756251562 44832893945187730))) (.seq (.seq (.w4 289009674618081710 171071693729242694 195555605630717435 207239621842898602) (.w4 123500597250037722 140253847231730526 164034879338648454 174593175956953490)) (.seq (.w4 44832524374711906 171778658231062958 134336275613125775 132090845189048474) (.w4 214842100425758378 176841977889626438 140253847231730590 164034879338648454)))) (.seq (.seq (.seq (.w4 174593175956953490 31319311960972210 285631592414387142 133037508728004382) (.w4 139828336222870894 113087968762331782 4858293185087442 31319844279226250)) (.seq (.w4 121811940611003138 164318046601809214 164036687518834246 174871678827041666) (.w4 82124604634498450 116321559269410710 62982433466943238 172899734824094654))) (.seq (.seq (.w4 126876226714803810 171778924485347414 128854110824764158 249501099266344186) (.w4 57634808357396481 125893615608729374 163474944334564778 38076648273678882)) (.seq (.w4 27937497446811402 49189270501392746 492592045556810 50174149439330278) (.seq (.w4 249604964519972242 139408486040539702 44547261249422598 174311700988236542) (.w4 292950324288361314 174871691711418258 131063146727805358 75367182149682426)))))) (.seq (.seq (.seq (.seq (.w4 273671087829978623 73115051756691414 171492793620170758 131102212540011270) (.w4 72270635221557207 27236773591064570 273664048280181718 7960024183800094)) (.seq (.w4 62848039659045678 74381770620997150 286195143743572046 171493845840364794) (.w4 175855209124795142 2608851341218678 289008257123421782 211324367752335790))) (.seq (.seq (.w4 138986986549616198 90819599410988274 92121476040689418 1618500445577211) (.w4 89861962315793422 170928297474726914 136448695234663178 215117274623936903)) (.seq (.w4 178385842510824466 62984065561592558 275217598139140230 65238395104725210) (.w4 85781434111953866 170931759161216754 129126725183935230 92116386402865006)))) (.seq (.seq (.seq (.w4 59321952112709414 26247822931984674 25227477294711622 15411513048499766) (.w4 135604609451629646 110130436972415450 9222413725404226 22172234184593314)) (.seq (.w4 110698824366228366 176701304929847042 136448398729089770 170508533167489826) (.w4 211324367481934578 171212474063855174 171774345938147738 54114742322044854))) (.seq (.seq (.w4 51023247291777322 116886364736659042 230606867975047270 286197316910649218) (.w4 230320745956966474 44547656541474282 289009760505634374 140253847231730450)) (.seq (.w4 174871691711419270 133314946541490606 119838484852050566 273664731181949114) (.seq (.w4 136448196917403490 7533022623635290 139686258713501414 43706019081290818) (.w4 125331782268683474 170508674919765878 280287029717963522 171778924415619930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175855209124798598 121676275467621238 170542287245873786 133037560216490961) (.w4 170684837295759354 121108498012772313 272961258531261878 261283422899083106)) (.seq (.w4 171778658198031682 112100555636410898 172902573695764230 4296604848329470) (.w4 120966665236185362 136727395764209766 174447263038901974 140253847231730450))) (.seq (.seq (.w4 121672895343693190 36241550417268026 44826120549630246 242984607386895622) (.w4 17248693903887694 175293908315209774 40462042936578658 170930999079540934)) (.seq (.w4 90710639304972690 215261224756251562 44548506980650386 285631936223973806) (.w4 125576171281650482 105063681362432754 17663080981012066 7536024780999622)))) (.seq (.seq (.seq (.w4 43706405609868690 170930694214324834 174593175964947198 175293908421648406) (.w4 40462042936577410 166849371402868934 45248470615655666 267999902558785966)) (.seq (.w4 75652080203273102 17666366701241570 280280076048866246 292948726451347478) (.w4 174871691711942546 40462042984811906 223140518295831790 44548506903188206))) (.seq (.seq (.w4 17706455959146926 278875303987978169 130256507665981142 133036087194881686) (.w4 74944720573240646 94648385682181919 130256700969651654 90708633506616750)) (.seq (.w4 106054049098565954 215261658509673086 61857856360748038 165438251375332786) (.seq (.w4 287739180222323638 172901225136462790 289009756210667078 140253847231730450) (.w4 174871691711942022 40462042984809846 353705631745030 166427283540870266)))))) (.seq (.seq (.seq (.seq (.w4 174308239125058182 257163970404360118 124908508920219470 170504006203409618) (.w4 119421001146245046 44548506878812294 73961476963406254 127828636772273794)) (.seq (.w4 284364048806644378 171492548787504974 293234907547407110 64671025651845726) (.w4 73961559601514586 124912842574205698 124483174070913079 6411267541899454))) (.seq (.seq (.w4 273667832145445042 73825761471565242 123927276384357954 207239621843421238) (.w4 71567248559251406 122237077887846150 36240042844291222 1338507280719918)) (.seq (.w4 492591946727430 40463258447578230 171353112764815558 174311933009400626) (.seq (.w4 119421005334647646 121672895343693190 46092891243876986 43281826556347682) (.w4 129092873324400094 130784136913030654 44547695159346466 292949941925907946))))) (.seq (.seq (.seq (.w4 133033523104391190 75367216509814890 274652964696002447 127865993452391990) (.w4 123219624691437118 124490020179578467 107597763495533774 82123092632865790)) (.seq (.w4 22172723667207942 207243560392658266 208791092802952646 165581415351911294) (.w4 121250360824894046 45254737049093342 44404088583947514 70435366438554))) (.seq (.seq (.w4 40322512332455946 170507292018672766 44547128218686086 140249767065228138) (.w4 170930921775243398 280287029719798526 289013149136393050 137715255402861331)) (.seq (.w4 92117936905064286 172622224163280306 272684160215094006 82124535799422902) (.seq (.w4 124766341164501314 82164328803799826 170930694214457745 192217552882176814) (.w4 56791109270835037 177123538869095850 56827839904284938 0))))))))
def a17 : List (Nat × Nat) := [(2046,631425892194598450203372920979),(65,212351484399127272555952254985320834211852),(1268,1188499516070031429786794532960),(887,61661157314008751064449040),(890,48664688100212684141854736),(1220,131955221405843),(583,745941322301420479186531988718497735122973),(1365,3164419886998511279326778179706909),(403,1286159987529165546648740456187106526082651578671917448397927565475507800947923262327851468803538514701524035947628535828)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 235107225050351181 7676058021467022 170790209925743406 174311700988236542) (.w4 121249553267101526 128567559094868946 138557433986616710 171778658231059718)) (.seq (.w4 215370717528919442 35966247391660854 176139995566899202 32018455276359498) (.w4 174311700903694014 137997323005399902 137860017302474202 174871691711942158))) (.seq (.seq (.w4 285628113578165506 235808691998760734 98486273806111534 7529981762805945) (.w4 164319300509666055 17240417759960611 273664731201078094 168118104709860078)) (.seq (.w4 7534805137296786 45248479296035218 170933326914720646 174593175966256982) (.w4 280283950186962870 2468838688787690 135852795226948430 116885754888133158)))) (.seq (.seq (.seq (.w4 138421571274607414 138140538765907874 137713266624237410 280282631693344354) (.w4 194852115878681715 197390793646871162 174444806179854010 194430474404298782)) (.seq (.w4 280284036220524946 216102441477506015 11615930332938426 34839222313097094) (.w4 45252439166750222 128569023734022358 72002985590814 353619715889466))) (.seq (.seq (.w4 174452670372452794 27979897351770970 272682364978404278 271416453342240790) (.w4 128569062216369410 138139061291912718 280287424858100498 132794390997015067)) (.seq (.w4 264521750916039470 212870538681192998 273670739898341254 194429903187020490) (.seq (.w4 70379588224498 174310313768583962 175714617663361886 45251330943554410) (.w4 174593176018419926 115722253685952070 59852150716304482 50033970269193238)))))) (.seq (.seq (.seq (.seq (.w4 138417220348477706 194817697099222598 207241666247852790 1201596720419846) (.w4 1233091598811334 273668192975920145 1201429101091850 171071650692927166)) (.seq (.w4 124767994803458830 230325453238766966 36104296264179270 132788378151714851) (.w4 252561774589710102 171493790011036366 280283984586806014 35818045322465999))) (.seq (.seq (.w4 169379193055150830 53691388373172870 27655129096324466 264234636534809170) (.w4 121249153869093726 138561393946332686 166423907643622662 168119109760914046)) (.seq (.w4 7530832292680538 128569023773481362 116148688103870290 273667578946587814) (.seq (.w4 166282216545390358 166567896323132214 27941522026599042 181908454409835434) (.w4 100142056785647550 7536630428797658 45110593665964434 172618246925780230))))) (.seq (.seq (.seq (.w4 272684155920126710 138142561619481434 250591917848203090 128567559064064762) (.w4 183987365831709458 63405247221275182 111537730244775086 28640987392450146)) (.seq (.w4 124769055658544494 171778658093309974 116323061473185198 135884701548218118) (.w4 121105577274054830 177264272060911458 264239713339477227 11892702165795870))) (.seq (.seq (.w4 100982714970868970 7529556687785278 285632060778027410 122236472355262022) (.w4 172056847450837758 172901246713139018 87049518912144415 121111083599993638)) (.seq (.w4 12180121500713098 215253035195654 30048980872665914 195415134434166506) (.seq (.w4 172618259803472950 137998383859045110 3310971230293466 174593176018419926) (.w4 137716883072950198 235637225093144350 119838046677567166 83389468191694434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135886097389782790 31737259284175022 137997323001990514 7529556827901402) (.w4 285632060778027410 172619741569947058 171778658093306650 256782523824444210)) (.seq (.w4 12596385312604162 90537226887175750 176276442297601190 135887325773498590) (.w4 132789516111780394 172619763128932102 171778658124894966 174593176018419806))) (.seq (.seq (.w4 113929759804858294 79873904171748054 135886097469869162 121105564389808682) (.w4 171634579152900874 224659408943652638 251291009671431914 171492316864650894)) (.seq (.w4 79771525081404174 26251761627238113 201192045835911926 113788692560806702) (.w4 97603374551599822 172619810229785490 138001824130863862 172055279889748754)))) (.seq (.seq (.seq (.w4 131803228637792975 120683197300674274 28646218774286174 273666015462367006) (.w4 273947443337139799 91552366921058722 26392370148740770 171351575031513822)) (.seq (.w4 273666015610475278 100982714970835499 91557542306189150 268743643713179414) (.w4 273671238120314290 228629147378455218 72174815348054 261420269031194630))) (.seq (.seq (.w4 172618732253551418 174449393343075062 289008239954693974 280282936574676342) (.w4 174593176018424594 50173856498687926 245238778091346874 172760483408445534)) (.seq (.w4 138142561619484230 280283950186958674 116327666884451131 91552817923034262) (.seq (.w4 138135371728490334 121254166049656658 195419412342968162 172619741569944978) (.w4 280283722562212634 89974062085378834 134055341814521526 255790533286629118)))))) (.seq (.seq (.seq (.seq (.w4 116885887949019634 285632052093981450 121249553267101526 138559920768097234) (.w4 171778658091602446 219902662743202291 40045946502973994 235953209127672546)) (.seq (.w4 266493566122919658 138142561619219246 121254166049656658 128567559094868946) (.w4 164315220433637902 177264108852154134 100982714970839539 280282910713122654))) (.seq (.seq (.w4 91835301239296786 276627339549278954 171492196635184362 138559757528666894) (.w4 90042050443939606 200903110457367653 138422520539454178 3592858342984190)) (.seq (.w4 249745384221121010 122236472448979886 172760487647974186 138142561619219250) (.seq (.w4 121254166049656658 137716883082251846 126601653848445502 135887261478227790) (.w4 278843771457183518 132789511875927734 12737058621953586 48206156835913738))))) (.seq (.seq (.seq (.w4 233136788396248926 272683030711964670 138142561619350362 245240100847423046) (.w4 171774311576051234 249779073957436370 242006355470262093 31315734010724570)) (.seq (.w4 272686367821994938 138142561619350362 250586798259375954 171774028108206842) (.w4 211852589653892894 57356666315021898 10063827836540310 188240593300822418))) (.seq (.seq (.w4 28640313135012162 138139172890156614 52006266747162182 54643081184478102) (.w4 174311185685742302 273421502974202718 174304193248429585 240280217838490462)) (.seq (.w4 62981956703032770 278873757769337362 22589043461131966 134058597347036506) (.seq (.w4 120964779654454882 123081837855579738 61433011087410862 71595002103322) (.w4 13159335266025494 5981974888806 0 0))))))))
def a18 : List (Nat × Nat) := [(705,187853813288702189048268340670232141086731),(1381,85737497828600935475463735696894812164),(822,10344660323756022420843278380785790),(1928,4868288383326301915671472422256671),(805,23386869886712896256201379372182295027973636988957),(826,5192923326017551473422332764610591),(263,1551065097232161078894298802911699467724478503617625841668),(1824,390668584386117852620650740707089438736413),(1857,3189353691285156880380952897170436420951842820),(1674,347127895277771135904612156078073445588996),(650,334871914574540396998076100603507414237209),(1562,347127895845871763352741854709589840732189),(1742,39881059124823485635576333461532966943),(407,18270510124871898449232340836951734048017262829593),(1942,4170674934658793650813270493960290731743772697),(1429,113038954972511163300388889),(1392,19619024447374415613310636788809001905732930544976848383483328023943438174006444383679846748296290329)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 272684104380257729 121249561890984794 61862842816728498 171778658091601746) (.w4 72110597772739 35260554104738482 121250670084035326 61433754105873926)) (.seq (.w4 61857890719433622 81844766019847687 90426604433377030 273666470701763066) (.w4 54254978239237822 60309769919860574 170926923045865170 171634587741131530))) (.seq (.seq (.w4 138139168595058246 52006266755288538 137994995000614838 48665228867473174) (.w4 272684104444219209 171774315881766838 275219353673375518 81840771560704742)) (.seq (.w4 172760483438074754 262167108097607466 48625878116795409 120262754460304110) (.w4 32302953961033178 280283950195738334 248052819185535483 262126069831763710)))) (.seq (.seq (.seq (.w4 171071633409645442 138142561617908526 124765752829742870 107180417358959378) (.w4 164599155430366818 3589482656111474 247772005488201406 52006717712566778)) (.seq (.w4 135886256280117174 32305234479488798 207383716815537670 203163543318238066) (.w4 266526946500739918 135885126731893241 195985085310240262 138138056066270942))) (.seq (.seq (.w4 272687600585610002 230317000818329095 244249913197533718 57356507297288030) (.w4 123357995563943646 126597294481021754 137854678459156362 174311700986403794)) (.seq (.w4 138142561619481438 280283950183419730 264342497233281046 3315223250142038) (.seq (.w4 289292717236754834 212581591089442 47078130816843778 172756596499619622) (.w4 119421086938895194 62143858225251438 137997322913255262 272687600585610002)))))) (.seq (.seq (.seq (.seq (.w4 51870215021305015 8515917489439906 261709565341276430 174308651436672166) (.w4 44826107777977666 75650624149200394 272687600453095254 258609058375601974)) (.seq (.w4 171778658234207706 107038722079365391 252697053076461434 171492776437554146) (.w4 280282910844982014 251147003792497635 273668274614243006 168117469176726986))) (.seq (.seq (.w4 184163900811316622 288161435597472974 225672564759659834 39904406109624722) (.w4 138424203995186426 121953244986543958 137009918717397094 124771675549141082)) (.seq (.w4 36984017333985302 50032179303356761 285635054304697614 280283950195740502) (.w4 213576321009816126 268885957536584370 70379517838674 184163797502330178)))) (.seq (.seq (.seq (.w4 162908657299035750 39904401595109902 121952678210766074 75650624149200394) (.w4 272687600453095254 75087313430712118 289008240067022406 235349393564835614)) (.seq (.w4 289291046282400850 40041093234497734 174449436387382062 186125438035100922) (.w4 121957917836907402 174584955368182334 202311666584294571 71805456293886))) (.seq (.seq (.w4 162908657333507242 280278809123033614 62136969093124962 168364404965187666) (.w4 47928100585407938 47358166979380306 201752809790440762 272683846674879050)) (.seq (.w4 291117390928221022 285630454334820182 257660399075134990 171491436396092965) (.seq (.w4 31320388902425358 138560109834997526 291539289871943114 137720598260293218) (.w4 288161134898906926 230323786673620282 235388777222970522 75085745825189390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 289008240067022406 138142166377766410 137996751682604894 43285494566425362) (.w4 225672564769097010 126600554348353938 128565991342542646 138417216277519542)) (.seq (.w4 124767999100001862 39902799649120278 44833443628519250 292354841028266086) (.w4 50174497564856930 285635054229324982 280283950195740502 207241507311355063))) (.seq (.seq (.w4 38743550329292274 222266661064481126 11894982906020742 494773802043150) (.w4 38781529642440574 216248315602997906 228768789510165558 141375770039359078)) (.seq (.w4 122232091514052702 172901225136329514 39902718096118622 126597006706281902) (.w4 272683099450837078 62840583611552538 289008239896235830 75655116668866386)))) (.seq (.seq (.seq (.w4 290733708838636866 168397900383328773 174449436403506486 137997323094787182) (.w4 42440674499302162 119418067680429306 111542901514474123 184436841540947314)) (.seq (.w4 48206152437399914 201752328641515354 162627139372651518 174311700987056906) (.w4 44828530154607454 280282936572846006 111542901514474083 171492325409492758))) (.seq (.seq (.w4 292425869986697998 119839906293942541 211601663454545910 273664134265768934) (.w4 217611209080886 70753146570226 119280237853088514 8516535859348590)) (.seq (.w4 3066368532617618 70441872546400233 31318238035909626 171634600626425202) (.seq (.w4 44088778928496414 3033842692718594 138561110559885834 290698378340009414) (.w4 119138044173816670 138142101955610710 42436555459075654 124766079214618362)))))) (.seq (.seq (.seq (.seq (.w4 285628100692746262 171778658076264550 94509451022933174 4862532317550766) (.w4 174311052495753890 493781722533390 63545641263374118 63405225817999354)) (.seq (.w4 135884860423735286 181200952924118490 272687140800241734 42436555459071830) (.w4 137995403120019194 119418067680429306 119139517469891766 289012985881233198))) (.seq (.seq (.w4 224024165026960118 223987408566425773 63545963223520146 70441301274593034) (.w4 78574405749310 101410231783720250 171493854428204874 39902722387546922)) (.seq (.w4 64672511829935354 75228368735116810 138136153634835930 285635286204485458) (.seq (.w4 90428063860629062 251958049379386262 171492316894273206 252034210828718862) (.w4 222297055536286129 12041406822815614 251994619699200810 101404119987719486))))) (.seq (.seq (.seq (.w4 138278810813138734 162623535893386854 258607426335868014 270569043489128802) (.w4 124766079214618362 174307590613966870 47926253827200434 138138872242445894)) (.seq (.w4 172056847450837758 3311645424029514 280287424858366022 12001091195048722) (.w4 135886166036250762 223142506953640594 119280340709737586 75087313402400066))) (.seq (.seq (.w4 138136153424207370 3592858508660562 164315220374784522 174593725562818482) (.w4 64671171686899638 138563949557386714 216492661774294814 180609588545258206)) (.seq (.w4 71711713938180422 51305272066903442 251994619717688930 122379451785742994) (.seq (.w4 70577098134582 172618757971839926 272684160215094006 123219315463492446) (.w4 3592858418613554 162909799735693898 62840506325337338 116780794414434406))))))))
def a19 : List (Nat × Nat) := [(1392,3200483641291991241873803068177044678855860249),(345,5976926418509053822994999993103750188329328669),(1862,189337174060367067710366427209035644446774012192178220),(1760,2821370975244357063705199824016449135171813420),(1893,1753354499765056470259327338686711961140667343677151223833),(385,189339001126972787950781618126099671236611230486732825),(537,8855364985424374923295),(1784,190834482621619770369174292683279756854979810405482554),(1308,33617214028451688297195527710130652262833726799877),(1322,46953416388785883171490813948901159716385517199375),(1888,5172598813153494766719214227185804),(1837,9298239990320686325791),(301,4868288380605333152641936632578062),(1293,85740073823380872204302707975650934789),(1625,85407077187842775443309655860665663502),(2077,42540427824838780075036226864338690079),(21,3840251170278990682866883113921325078292333309670416237564510219502236826959614164996),(2065,72543149960601980352323598),(642,5131994383793242105056329124536351),(1790,5192923318461765294519225678979198),(1910,693266069073667672007833190408),(829,57224201790719350864629682844562182165378154154086914884631951989039777832965)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 90429086935747829 141375821555501890 285632060794798174 124765757034532662) (.w4 171777996809248542 22591062095727863 5984008315144594 13020410264880910)) (.seq (.w4 273664065599379326 50315522727288278 167273181493136786 46658598612308622) (.w4 47082245645468978 70577083581670 90427399058561286 137715852321295170))) (.seq (.seq (.w4 162908657299035750 175992330251735566 126595288730509382 75226478951206710) (.w4 171071629199478074 272684160215618310 124767999099999070 121952678050734102)) (.seq (.w4 280283950195737710 123224387761669370 87894651430608054 255796425984773978) (.w4 121957587120751930 87929428842974582 175996376149729325 132791736581165950)))) (.seq (.seq (.seq (.w4 263820773747268586 262413179773190366 70748886074534 268741929914141122) (.w4 176280230574887706 97885588402150282 62981956703161114 76352013784647438)) (.seq (.w4 76211684330506354 121247263991733770 171071629199479546 172901276676723462) (.w4 124767999099739718 121952678050734102 75647768066589806 75228111219400630))) (.seq (.seq (.w4 118998788673048318 10211716522084463 47217665714100994 272687140931836102) (.w4 39902722339574626 229895067374784338 128572412411053170 171774320118532186)) (.seq (.w4 265363898553704222 97889612732110450 105908011655302214 63122685584280266) (.seq (.w4 86908046987954614 88034651275594134 62559697045884770 171071629199478198) (.w4 172760530598433542 135041341794620210 16363369217466142 290130506196127050)))))) (.seq (.seq (.seq (.seq (.w4 209066357384090986 33289572261240226 232292256283559074 3315648390037850) (.w4 53973138421127570 211615207588898 47217442488385758 181208078501353670)) (.seq (.w4 38915137487444358 172755647075386298 119283841259082586 128565063596838210) (.w4 137010580128335962 138136153476499566 285635286204485458 265363898341760582))) (.seq (.seq (.w4 99997359264437298 63122685584280514 284222009956698542 172760487649676338) (.w4 54644017511732018 169102055877317550 52011347546282330 171071629199478626)) (.seq (.w4 174449436387382066 285630943869734742 171778658093306650 60449613926270647) (.w4 351850220160534 40322516736475150 138278291253694282 46655780952807814)))) (.seq (.seq (.seq (.w4 48907911482119674 270568300252038458 118995863666887062 119419974542237254) (.w4 44829101293768074 128571587881011302 171778658090813530 62982145669630063)) (.seq (.w4 222298885174921674 122232091514050530 171071629199479554 138001824129553158) (.w4 171778658082950910 261421471739447755 182891057157709870 492583406994578))) (.seq (.seq (.w4 172059604901102706 137712936092372350 174309205494793518 44826107777977666) (.w4 270569769200848454 126595675153172218 75655219822528622 280283950195740502)) (.seq (.w4 12140557466017718 241716874835460190 10210273495554246 211486341923954) (.seq (.w4 174304816038608898 5173470755230562 3592952831741629 222998917529665754) (.w4 262969223205290134 63825754705825138 62847545630065970 75931738361106230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174590173875736318 119283841212682070 137994325069204802 128572412319171834) (.w4 75971612927133786 134054426983472745 120260868874378850 182889158572055654)) (.seq (.w4 190911826858413898 35959684596569162 137008913655595010 289008239944075362) (.w4 44826107777977666 75930170747460790 137997322913259018 272687600585610002))) (.seq (.seq (.w4 12033332517968643 119278721525023454 60310241259651210 132788674498204358) (.w4 135886359571665974 7670423060021350 172619762896666958 172901242316460790)) (.seq (.w4 4859083495641950 493906334911874 78690495306918 137011533415908466) (.w4 40321301184976178 138135148588243334 128566012791034714 197951497417984090)))) (.seq (.seq (.seq (.w4 285628100692739182 119423182790921610 135854371619020574 33003931138334386) (.w4 190914584214182738 137712862864147462 43424531115482418 46801255862961342)) (.seq (.w4 121952678068294490 75647768066589806 75228111219400630 243267066018075410) (.w4 230317000636531923 229901497124192478 211486374428962 43418951868153858))) (.seq (.seq (.w4 272687140989632650 137997323005399898 75647768049290558 171772400317439926) (.w4 230289140316839710 7819179099750494 12456635777618786 211417661505538)) (.seq (.w4 3314358657058110 7108568367832334 47358166979380338 44826107826996538) (.seq (.w4 196680985744409923 26112703414212818 6550901058896598 3593120399168022) (.w4 174452438475407454 6579625869251426 135885449026280493 6544652023172466)))))) (.seq (.seq (.seq (.seq (.w4 25123314583148326 15974093632504002 351845868568594 40041041688068110) (.w4 171634600504657018 119279237054010202 123501069750437114 280282571387244386)) (.seq (.w4 81422111038932099 77057045552237130 137719983995816630 122094781415229182) (.w4 94088149947719354 41732717647302058 230318053091116110 48063623983996418))) (.seq (.seq (.w4 492892612658346 12174177154301958 174590178077643518 123217039039335742) (.w4 67769329167175094 262546023059888518 258607044023354498 126595687914997058)) (.seq (.w4 243266666452682850 138001429100695002 138137489366517862 280283950137282118) (.w4 123083375561312135 41875486645751574 10064205738742450 266353945284771854)))) (.seq (.seq (.seq (.w4 3593120371380810 7812998793986142 47359404143746342 138558361653674122) (.w4 62841197721095990 128566012974009782 75647768178919514 172760504828497218)) (.seq (.w4 174590178079088198 124767994771087286 119459763217961746 121108364936289325) (.w4 12034328841228054 248196644664708534 168400631995760862 47922573140499750))) (.seq (.seq (.w4 774436327851174 171488936661155842 174311700988105486 39902718062170974) (.w4 44833443628519250 141375834475662650 248234461885431902 137997323114188637)) (.seq (.w4 60279723452732178 138559826234246058 91417234509733622 96478204813318318) (.seq (.w4 62981956685859342 83108031719737090 135884899181070654 177121829470539454) (.w4 213013937898099630 134056578808613306 30507938 0))))))))
def a20 : List (Nat × Nat) := [(613,594273485657820525772086714422),(625,2854842514802781998722460641072058033754800182),(429,216403034403530668554281162477924227677531924114299551205586206774),(36,3936293882681080191746665699070621773021290520),(308,7159930777962638158363151565037590),(848,1080977171072311327),(1763,387961779308397663463445114123423274156047),(2070,41875550155605454185829839677602127901),(591,285869448806375939651362812293128946880715597271121951),(232,468782018394710836777469481951822423280623165824291492546356014031719115568611359)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 28925249706591137 7678063654145390 12738604835866942 40327253976224686) (.w4 270292520609713554 172618229660457870 172901233726526198 124767999099739718)) (.seq (.w4 44828534432014358 132791191230549306 137716883106496614 174584955368182334) (.w4 248230987355332534 257940267499723937 120260869082390113 172901242316460810))) (.seq (.seq (.w4 229894710888661815 11335468980175154 121954353216951950 162908610011923706) (.w4 83816889390699078 28929420117352034 172901242316460810 141372724998770066)) (.seq (.w4 272680101474271326 55385781914666234 35538051929147946 352120803105950) (.w4 46662502573736278 47084938588527890 70675867829394 272683112113838342)))) (.seq (.seq (.seq (.w4 121952673773327194 164597863529907310 141375821555503690 137009862779404382) (.w4 78564864532254 138421000165327702 257905594451034434 122236472448979886)) (.seq (.w4 248194741923814646 164316040747356954 3307440629681854 172901225136329514) (.w4 124767999100001862 171774315790278678 248234461764591390 268598821523627277))) (.seq (.seq (.w4 272680213254446574 42433570491015190 280283950195738362 43461416207588238) (.w4 12463254218408281 267367411487280446 83811598910430757 171634600566785834)) (.seq (.w4 273664928952655399 138421197583883814 35967248106325202 42436555524867570) (.seq (.w4 494056715390742 32303482224843942 260858517475885390 262968368513617842) (.w4 71805454320830 248195880145198510 62843504223653182 44833211577470774)))))) (.seq (.seq (.seq (.seq (.w4 285635286204485458 42721852873572610 174307560537261362 44826107777977662) (.w4 248198719005066554 280283950195871570 12139934695759798 46796518409182514)) (.seq (.w4 276584695922494782 121108755743968354 171634600477922826 198553965253692734) (.w4 94091457126795957 41732717713627102 270293375135586230 39343144068907230))) (.seq (.seq (.w4 211121302340778 138562115348922734 123499042317340510 174308651513086274) (.w4 119424578701038434 47076996986766446 138000681756196866 285635286204485462)) (.seq (.w4 85463186662825542 254531287595682982 255372263831964226 7816512128228670) (.w4 262547217078227562 12596011687680390 61717608578094602 171210923476322022)))) (.seq (.seq (.seq (.w4 124769111496266510 39902799649120278 41166022545048826 248198719005066554) (.w4 280283950195871570 43421215525904310 213012323097739586 126594373733256958)) (.seq (.w4 53130981221408822 169240852154225718 38781173288604386 260860664894002610) (.w4 121105809218146226 12174151372964054 42719078558276774 42433780944019546))) (.seq (.seq (.w4 121245692147867146 22871278574175442 248198719005065770 171353112764420906) (.w4 174449436387382066 289008239954826082 39902799649115454 44833443628519250)) (.seq (.w4 117031658188152758 180356772974235490 38778360077554742 135886359544661442) (.seq (.w4 174444350899159354 291401172496356194 53974027267149174 61011125224013838) (.w4 270574631071318026 47078118044799834 272683099442577410 137994325069202682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169843680969954066 197950848719064921 214276947249794914 11900497644028046) (.w4 5281364675728946 10064167084164398 492583394149886 174311254394345670)) (.seq (.w4 39902799648985954 138142102126529850 280282910939090770 42436053124846354) (.w4 16366775232562426 5700046789741898 168960498242492214 10211531905761546))) (.seq (.seq (.w4 39337775324790854 211593726853774 499609928007682 162763057798120766) (.w4 178807342048943910 174590895183561918 39902799648989206 138142102126529850)) (.seq (.w4 272687437275795282 121254062895989942 41729483519596027 164880833313052598) (.w4 41869714422569362 37226266163610554 47217442375663622 280563878860358970)))) (.seq (.seq (.seq (.w4 7812234137375774 39902718096118574 137997323094793102 42440674499302162) (.w4 197950977752106234 60450339775747579 223002259041357658 61009862314364670)) (.seq (.w4 214802056545582 49189399343988746 71599289729362 261708169425518606) (.w4 121254239132261542 121952673807274842 138142102126527598 42436555618586450))) (.seq (.seq (.w4 171778658231059706 273664954678681691 132790048911465002 31315068294205206) (.w4 119283841212678482 171778658093305146 226517170214306703 32018115764225010)) (.seq (.w4 46654638491635550 41167152010691890 71594966713342 174590173865515206) (.seq (.w4 270575395575106954 42440674366787414 291401151056381178 38739251181461278) (.w4 494163939755102 42719456531776058 119283914238526610 138142101932543370)))))) (.seq (.seq (.seq (.seq (.w4 272687437275795282 291440870689670326 775359753032733 47746450288483634) (.w4 270291876166829078 116040594293228734 79452228571171094 29770125832948046)) (.seq (.w4 124767999191358626 164315220404014386 224126289765834526 174449436387381090) (.w4 83498432619024214 253966310417828898 84093189946018418 138419011562049334))) (.seq (.seq (.w4 10346067439719986 42720637424041994 172057543326765994 164741190970051986) (.w4 132790787544650302 3589156003057586 291400596903493726 170790210148566162)) (.seq (.w4 174311700988236542 289008239954826082 171774315790273858 119143000570666782) (.seq (.w4 253688098683591566 172760534829698286 214979479228031067 215824067362884474) (.w4 172619745956929518 285628100675441454 63409786983879598 62139825374175322))))) (.seq (.seq (.seq (.w4 173040382031236534 61717617126740734 289008239904494386 280282919333596982) (.w4 92682221591958290 90567518193129438 116182333601679102 63404689013284342)) (.seq (.w4 170930960434798682 172901242316460810 123500867732180286 124766349727829854) (.w4 61717617126744086 280282919333596982 109291551594353426 195419382128904926))) (.seq (.seq (.w4 170790209984207734 121952673805701886 138417237627964854 137994990804600550) (.w4 268992074257866526 168397900272829954 269059920784986970 253822918653451957)) (.seq (.w4 280282936614785802 193304093669231207 39343144068913078 47076696297768054) (.seq (.w4 70753155744030 3589800423391570 137716883183570622 93664945298543958) (.w4 62137484579639134 248233319376553722 0 0))))))))
def a21 : List (Nat × Nat) := [(205,42374274394698771378572605540610351153),(1929,631425892157641905063966433425),(292,5821368503356051419776115768819741),(303,2596388618048149606709343794995205),(1377,4259788093037822419292733803693436445246603323),(2070,6155354165979842172802443677983962979273695358),(1757,594280135229547334940425461791),(1911,282282369070310643714123603973),(665,633901772273164710452883775614),(1763,6626370793828783443953135549664400386110369946270395232189377816528396294)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 174311700938169229 137997323005399902 44828530286990098 122094909234061238) (.w4 38777230391843702 138139168686675894 280283950195737710 48344527959426298)) (.seq (.w4 32588277082920887 37932955929482010 138142166355084330 93664945557406970) (.w4 62843469759188830 280282477021955802 118996180328354578 12174155672131778))) (.seq (.seq (.w4 213569153616642414 174303480267605042 285628100675310434 62139825296445206) (.w4 137994990734085942 37828442264112566 273671616161717393 222578848317115158)) (.seq (.w4 62981617327735710 71707925841643274 172059334137813878 37792330071084874) (.w4 137012169101479702 123499063792568026 171071650672743170 174590178170704690)))) (.seq (.seq (.seq (.w4 124767994771087286 248194484278468630 202699086641435410 61009716234754410) (.w4 272683112264304330 217476471379136342 102816477158643698 62982983228656882)) (.seq (.w4 92537091240822542 172901276677643322 215828400061647474 171071633411475690) (.w4 253685905000406067 103234373053521778 254250023041435638 172620493194859438))) (.seq (.seq (.w4 172901276676199158 64392651631299902 280283950183419462 11860284913819670) (.w4 48202853902516586 174449436290257918 222119206364450110 494761166441858)) (.seq (.w4 168395383421994754 171212435360387986 174449328920007434 39902722497646042) (.seq (.w4 62847545856429638 280283950195740502 222262658372673462 121104761260280242) (.w4 70720950834628602 12745304826778258 48204065083293710 171493854545515518)))))) (.seq (.seq (.seq (.seq (.w4 138139168595058246 280282631554010430 63685823551214154 207243796483739150) (.w4 171354491336463474 46658186143925478 70722767653242810 71805454323074)) (.seq (.w4 195419498040334694 170790162805361366 270573097890681642 39902799791853398) (.w4 137713597462679378 285628100622746806 171773912257334854 119420992556310302))) (.seq (.seq (.w4 121104761408099443 492974209827162 37652382739792990 71848427064464498) (.w4 47078118044796890 180075199259148290 171212181934380466 171071629199479562)) (.seq (.w4 121952678050730802 137997323094787182 137713597463469638 285628100622746806) (.w4 171773912257334854 136978257295384350 213995046951256150 116604146775170090)))) (.seq (.seq (.seq (.w4 63404177740466910 138417508150216682 171210867623135194 172760479059743498) (.w4 270571543063498046 248194484295501606 175433018273107418 39904401609006390)) (.seq (.w4 52147291785727842 272684379313610846 62840583611945826 280282919541081338) (.w4 222300241393455890 63404177772972466 170790209963362298 120965663356198686))) (.seq (.seq (.w4 42581734015962974 59180485480874126 70375198235626 175434809049154878) (.w4 270571465753952498 248194484295501606 168679031876292058 230325796766555446)) (.seq (.w4 39903293621605218 280284203630268242 44826807783595590 76917058706579382) (.seq (.w4 212725394526247514 237920304174793562 89583592713559478 31737293728716786) (.w4 42579298805288138 52006730456698226 227788772469968574 263110368963923290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174591883290281410 216246911269540702 96900310047720678 112381506631436826) (.w4 176275896805035250 71707685290973118 170928727117861622 102816477081441074)) (.seq (.w4 121669716970637054 261701361788060978 39907399576523454 137713597462679378) (.w4 285628100622746806 171773912257334854 119420992556310302 172618169613487498))) (.seq (.seq (.w4 126601649452649883 30188339449499362 252702327261961826 206395673637096070) (.w4 99860817982062926 71285477088365250 120262342135449594 46803360396941314)) (.seq (.w4 44122639315830390 261708431260450826 168679031852046666 52151269006053054) (.w4 230325796766549446 137716883013178366 171493845958198454 174449436294451966)))) (.seq (.seq (.seq (.w4 119283841212683106 44826107777977666 62847545856429638 280283950195740502) (.w4 182713740517646262 137016296600576170 120262750120642898 285635054155928590)) (.seq (.w4 289008239954693974 83532941607505598 82794324076201738 182750070441052498) (.w4 22448499397562134 137994325084282438 274763660001218238 134060663217521446))) (.seq (.seq (.w4 131802601502739982 124772135068962614 46627680276123326 47640909171463246) (.w4 118993561437406718 182754030312031246 80013409176849738 67626422668694302)) (.seq (.w4 137016842193537358 137994325069206262 124765748498203898 68470744519089950) (.seq (.w4 23152245680867654 216248255451700550 212534355755798 30752487721737418) (.w4 92534900944864962 225397927392644434 138560204188358646 121248217490856774)))))) (.seq (.seq (.seq (.seq (.w4 174311700986532602 39902799666549598 164738244755263046 134020145620519238) (.w4 28363858918839830 35262546998919810 78720341576014 138560204286657322)) (.seq (.w4 86204617250770278 94087192175906558 119420996741698558 62847545667028078) (.w4 118861130543730518 3592858418615166 128565660711850510 268747053846043534))) (.seq (.seq (.w4 97607411901600682 172619741569946186 141375821555503898 285632060563587166) (.w4 82266338470993694 87329799869368218 136977733107123982 42578602847570262)) (.seq (.w4 63404787718884722 118861628747614198 97607411739856574 172619741569946186) (.w4 141375821555503898 285632060563587166 97641909073813278 242707384442097461)))) (.seq (.seq (.seq (.w4 41875083151219082 492583356932142 269591221005780286 138419011435176018) (.w4 97610091962898602 164316045042321190 175575387582959538 128565613567476918)) (.seq (.w4 172760500533271438 138139172890025542 121952678208802266 280283950195737710) (.w4 137684023498179834 138142561710841982 292707344994340690 19919382034059953))) (.seq (.seq (.w4 226096047599486302 71646740683002 230324293482774766 172764108146807954) (.w4 174590178079088198 44826107777978198 222157838481170358 138416872540803842)) (.seq (.w4 135886256382221382 273672977680763426 119424578701040214 13444353603473206) (.seq (.w4 62140843377499022 273672977728606046 124767994802149974 13866823864885270) (.w4 171777678725025350 103235175251156766 177967585703172042 153588882))))))))
def a22 : List (Nat × Nat) := [(434,23203568767255238517554698284025984824784057753614),(1806,1563329552479878084822508846410682157447992211411865591953),(1804,11155904707769280974398234968613009),(733,2843671722769361198023996931110022490337042460),(61,155186373493634205484605979334342233669637),(302,15237938456371242623030),(1763,8855364977724437561375),(1316,10668856970988749253121363440582661),(1685,15201198093906802909215),(1171,161931448918357439185242124922128852681091960147234396816787051800974298826768270606490057060468391086333880609005596)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 493717278364237 174307066584571946 44826107777979230 248190983896498558) (.w4 62985302499335050 63268834785429482 170790158577895410 270569374108553982)) (.seq (.w4 171774315881760486 29105797482618654 22307345068790873 134056677586568026) (.w4 237922876797815262 217090017555324686 135884830549806414 171492389862703930))) (.seq (.seq (.w4 126597582028213570 80291160288592262 90989743373485834 248052015866252410) (.w4 62985302672345878 240311226442909674 170932918841575174 13444353749881590)) (.seq (.w4 280283950183422862 69138179250790422 117594596271261546 238909465121197182) (.w4 171210820417161826 171071629198430970 126598643007820550 64391105592889142)))) (.seq (.seq (.seq (.w4 50320327651855170 43144696802119602 33144346606772274 120123498815094886) (.w4 171496375663527366 124769111496397582 39902799649120278 13866823766443258)) (.seq (.w4 83535273526234694 71848427067869418 71426201726945210 71707685290972050) (.w4 172899051954836266 240312965842405118 170932918841575174 138418981416407798))) (.seq (.seq (.w4 137997323094786874 272687600585610002 289990911378103343 3589800445280878) (.w4 174590178040415690 240312965817762926 170932918841575174 138142102054703862)) (.seq (.w4 135890366772219730 32621155194969134 118854396176565961 103238444686839650) (.seq (.w4 135888631369767986 124772105178127406 137994325069209622 13866823766181114) (.w4 248052273582906254 63268834938391318 62985302565521394 171074970651920362)))))) (.seq (.seq (.seq (.seq (.w4 97888302762628018 170792181353350922 80329583099187986 69316651198652069) (.w4 89023666391159782 62559697045884770 101404192965725622 171353116927397726)) (.seq (.w4 13725768548945746 111115204154429238 69596880631696626 253685849029805826) (.w4 121951209119484778 64391105442943790 170927863657339566 248190971003736830))) (.seq (.seq (.w4 176986211583200730 63405225818002346 171775316701415414 89020680352666410) (.w4 137011713805978278 53556937643106078 224835591832797186 63685300600114850)) (.seq (.w4 69317441523092750 89024246102690470 174311700986794754 126597582119703390) (.w4 280282889296480606 254245874133404131 236374296311695654 186831500530094878)))) (.seq (.seq (.seq (.w4 89022098766632990 84374948268285450 64392806375169634 176280230598873882) (.w4 99855371943221934 97885880320855334 63264011487873174 63404177740465922)) (.seq (.w4 71848663272851442 137011868587460598 13722328181444110 121950251324873614) (.w4 172619763044651778 171634596331328246 138142561710838578 280283950183419730))) (.seq (.seq (.w4 44863718804103190 67205747820402873 121389169733344286 118433669597829806) (.w4 63544902344181658 71848667567949578 170786902938552310 289008239986807550)) (.seq (.w4 121250588354088258 170934233076669394 99714475704357859 137684873748745018) (.seq (.w4 137997323096753022 99860816823557918 71291094905588503 31460079452102310) (.w4 285632009143783262 119424578701037398 44829097120832466 273667682057786130))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64389503371615115 240315173580507922 63263590613060518 71566947770107650) (.w4 70582038762424302 170930904529571066 171071629199479562 119283841212683054)) (.seq (.w4 171771472613150018 71954226097233694 31458133831912138 273666230226721674) (.w4 289008240092189666 137857586315201858 119142837480129786 36382292170281955))) (.seq (.seq (.w4 29344219474368182 212586735782402650 121250567005735918 26533227791453590) (.w4 217477884423376546 217375632976185638 212728310935002126 103797176981329006)) (.seq (.w4 254808841397801898 67489963054798782 116604056446502774 109708486467980410) (.w4 77338237093612546 63123273999517538 71426210282276606 276058771761727466)))) (.seq (.seq (.seq (.w4 99719298755532666 171212405294828346 171353112764420906 285632009145357070) (.w4 119283841212682070 250586798259375426 138278218158114042 103834547540008734)) (.seq (.w4 70159791968033865 103800587164125182 172619763044914146 119421022511502070) (.w4 280283950108970830 198657485814467898 91975971003630954 138422889870722466))) (.seq (.seq (.w4 121670648977623950 124767999099870790 44829097195020310 137712845836848494) (.w4 68758979958738770 172479059960990410 171777438253255678 68790668125475578)) (.seq (.w4 116889431237136225 273671616007701930 108016123308482570 97181166511654910) (.seq (.w4 240314275893806186 170790210024839254 174593175964553982 119419970213584822) (.w4 44829097120832466 68789083384517394 55522058029434429 31315751277102070)))))) (.seq (.seq (.seq (.seq (.w4 26530504885999310 92960244505051778 248053420481908386 118433798411982606) (.w4 138417409360989186 113225244323809026 276058771761727470 101122928574793510)) (.seq (.w4 137998572790941602 119419399123439066 44832537343364942 280282927975961338) (.w4 36804568137437970 54396128075252754 251150139055342458 138278282510010642))) (.seq (.seq (.w4 250268933082783518 230317421532217902 199640274147804162 90426651706196982) (.w4 120966364724796298 124772500225728070 22592101468020758 170927047788004082)) (.seq (.w4 280282927993521514 114919908512994066 275499987965386106 171214724662103470) (.w4 171773912186819342 108159120154763038 172901225076167482 217371565642124719)))) (.seq (.seq (.seq (.w4 212731295937268950 123219332686093326 68898141047949586 236794846559669630) (.w4 173184005721099162 104921848478635790 112382442927885078 108160249564170634)) (.seq (.w4 66500823423585034 63123273999518666 71426210282276606 276058771761727466) (.w4 99719298755532666 171212405294828346 171634587741131514 138142561617908526))) (.seq (.seq (.w4 119419399123439066 280283950108970830 248020105440595258 70863479372843838) (.w4 289008239985890050 280280076135107906 219201603855387962 63264797563753258)) (.seq (.w4 170790158516951726 60729069178688254 58758444877285006 54395995054997742) (.seq (.w4 92959917944672022 101264847203009954 250587309360745858 171771472613151482) (.w4 272683898277273374 58796777550844770 544435413197 0))))))))
def a23 : List (Nat × Nat) := [(318,1080977170132377631),(1961,71334925315422185684361361),(709,10912535600775605696381498032013391),(1762,1218209169838814903611105107999),(763,911613942272944292084021814598218077414204942612089724473950773202370859951710216),(875,1019085286556884785389657253664025737355898527824286026360762676990210784514695199),(1272,41210936157730528588712752422407110687),(503,72543150154273807431524383),(417,669715579423203054402850998533024616390687),(126,2312474502815775350954628951154722)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92260370743103253 273671616007701930 3309493547114506 63268529796746238) (.w4 164316023476259530 179092656761805486 171071629199478618 285632060778025766)) (.seq (.w4 119421001005600598 170934233076669394 57496913115712826 135885758048305394) (.w4 91980755678466738 78720345376082 31737392431833258 88457533793960578))) (.seq (.seq (.w4 69180251624246630 120970900022429642 164034552794516170 137718321833251390) (.w4 171353104176190210 174311700988105510 138142561619481438 119424578701037394)) (.seq (.w4 119139500363943286 44829097079540518 233945901432771346 104926066170727270) (.w4 71426197396982634 101122928574793706 124769055592878650 137856014234886166)))) (.seq (.seq (.seq (.w4 280282571493672186 102675137217532690 104254337674840978 17099611295914953) (.w4 135886135997045138 92256269065983530 81143513831770634 285632060778024302)) (.seq (.w4 250586798290964306 120265400298439930 123221612144201110 121248990767025626) (.w4 85077901371579346 171771472613149542 54401341135757086 212731957159990854))) (.seq (.seq (.w4 215401197805178718 121390290787961166 280282927910423958 119418892297210111) (.w4 280283950108970830 104465535084862346 80997703851644290 26532197042424066)) (.seq (.w4 118573367665954466 102811782620585418 108160249564170634 68470817528941322) (.seq (.w4 63404177740465922 71707942964234222 222437565490077350 172619780159507218) (.w4 285632009145357054 289008239954693974 170933326908034366 138278218040676174)))))) (.seq (.seq (.seq (.seq (.w4 126598381021760858 295449626852007710 92260370853070274 288590571667522986) (.w4 71990521684231814 39761306194221458 240311424035787318 120266637116250198)) (.seq (.w4 126598380983751650 172479012671263530 138142561619484230 250586742456389458) (.w4 119139500391597306 203155520197661243 248050508547557950 13585383390649954))) (.seq (.seq (.w4 39759708640842298 285635286173028170 63264797469117806 170790158516951726) (.w4 280708725654655742 138416120838030754 91974798475857686 70865017011898962)) (.seq (.w4 138142561619218250 13584867900591954 280280076240097850 95210209126879994) (.w4 6793490693295870 11751775710283454 95209879392027358 118575042757073402)))) (.seq (.seq (.seq (.w4 118860035295614590 102811808390389194 63122853090891590 71285717606926078) (.w4 99719298755528694 118993960969374522 172479004033225274 119283841212683054)) (.seq (.w4 137857586315201858 164214018125923578 230318430852422289 137716646908986222) (.w4 138142561619484230 171774028002692946 170934233076669394 230317000818328431))) (.seq (.seq (.w4 244249913197534746 57356507297288030 245238838046426006 119001829277633298) (.w4 174590178079088198 124767994771087286 128564101615394838 44832537390420538)) (.seq (.w4 132752387323272990 120260860487731410 280282854936350546 187218856269386514) (.seq (.w4 174305065153659610 53378441005831006 232996725324845766 226239736725572154) (.w4 48630735780120242 71595008526034 13159335266025494 52003487835423078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174449436387381090 99716215037562710 162490250137767758 494228375012702) (.w4 13308409292724534 250588340177145414 57355743003608314 30055577933611223)) (.seq (.w4 227115506233188126 132788631367915997 138423607030907934 76302496373046) (.w4 7533220409311586 285632056483058186 128564101615521622 121391300177629754))) (.seq (.seq (.w4 124765151502469906 171778658091606038 205832307103535627 40182019864597170) (.w4 174449436387377442 250583504019726262 137855412941427450 280283950183417082)) (.seq (.w4 164773441904517142 11892689310259393 5281295960707930 279860516769071462) (.w4 222296939503490122 63264037274978046 13301661968571390 171072380711407118)))) (.seq (.seq (.seq (.w4 172901255202804470 219908203341613702 289008239919041914 121250356417204046) (.w4 137998323611933650 273634740631314206 241581776694089294 272685594802720130)) (.seq (.w4 170933326925337438 44829097054506362 212208160804314 75378943267402) (.w4 44402993274750066 494056568061962 171774320255894654 285632052087430942))) (.seq (.seq (.w4 40465758269637759 164733236573700318 164174203631505238 57355742784330706) (.w4 141376049321545494 48387228420870666 60166352184088769 61009862349101638)) (.seq (.w4 351850191061354 43981695656596846 121387834018568390 164601312463096594) (.seq (.w4 138418401477592062 203998991527909910 137994694485155398 13305020707835826) (.w4 138557043133713990 138139061291910494 44829097227653982 60278001170846482)))))) (.seq (.seq (.seq (.seq (.w4 36811350850864850 234961475190980982 48347555693790102 174593175955247026) (.w4 119279232725229494 171775114736763258 170934233076669394 69315147962814987)) (.seq (.w4 64536679012698010 22592050070359714 266775715495091386 70680162803170) (.w4 11892689292296198 162481664411108142 174593175963505410 119279232725229494))) (.seq (.seq (.w4 128564101599923522 126598587246776890 137855412941424222 280283950183417082) (.w4 241583961640640534 44268917356171946 12602935137734494 137856585517047366)) (.seq (.w4 12634894250217030 223144418280807765 280287029596199266 264482152441254746) (.seq (.w4 195700565101838338 255796408800189890 5278757522446530 12596381054861318) (.w4 28647464291081402 272682570925015930 138139172890153818 128564101599923518))))) (.seq (.seq (.seq (.w4 192567756858400542 78720519703954 192886927585641086 164597580234824234) (.w4 13303908322582086 45251331014594118 174867705931042582 164172030516990850)) (.seq (.w4 137994475438676946 171778658231066646 168396135033901699 174311701045517762) (.w4 175292246284505950 120827280586116962 162486792735753474 170933326949713502))) (.seq (.seq (.w4 285635552460997882 235496156892307230 100982714923945118 138423671461055254) (.w4 171067334099146858 250587313793078066 137855412941427450 280283950183417082)) (.seq (.w4 166427166500036630 36100804477000198 135888755930890246 45248479172300138) (.seq (.w4 285631691320529770 13303903993667606 250588340177145414 57355743003608314) (.w4 22455163990412666 271552986183959890 9404702 0))))))))
def a24 : List (Nat × Nat) := [(740,5352829504921902439681423374264732362856341600),(676,124830999642539540306092086),(1166,8855364983225351929887),(219,72543150154256214573957151),(407,8855364977726517927961),(654,344405636626508430628075965684017816543276),(872,62148710765066319269651782313324322873),(1613,390668584386117852619654603010261047812100),(1170,10506919596654750982299733333352453),(86,10547085750504937430194992397352974),(287,347127895845824720723853669301959809818629),(285,86070677146960301687638220099924787229),(1154,72543150158754865123418126),(71,151400732628842428194509282667771023219945161949126555373983506466)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 235952680626753373 137997323096757038 40434045128875806 53698552508648850) (.w4 124767999090819078 170927047788011542 175997574428036678 132791148173266866)) (.seq (.w4 280287424847085670 275779129759339282 203162370565016934 53735089724919158) (.w4 32303400532381537 174311202661008250 13303337057849174 170933326949715526))) (.seq (.seq (.w4 44829097054504542 132789447632293338 164597734900170854 174589812847611826) (.w4 83817172671897526 273668137157331154 29766878711713558 57354218057171758)) (.seq (.w4 99717469042839230 250591917848207286 128565063688065786 162525168265663034) (.w4 214421915308723901 111538129592058486 165441141874035962 114068909208309122)))) (.seq (.seq (.seq (.w4 175712130963148566 63265729574802294 164036622968755542 240316569282351678) (.w4 128564101638328138 171071629198430778 174593175964947214 250587309360750518)) (.seq (.w4 171771472613151482 121668732435930910 121809672961333874 138137480522957678) (.w4 61858354655857986 250588108154408794 105064746309715194 170790158580778758))) (.seq (.seq (.w4 164318046403760894 137720349154418246 294746819878526750 135883601948639470) (.w4 120966686703033954 101262785651482634 3308475808943686 164313983544264702)) (.seq (.w4 170790210024839254 285632060778025766 138416013563071810 250587309384992490) (.seq (.w4 280283950226408698 12457121004162891 4856231485702326 121812159583289730) (.w4 118860035308981630 268319202070041998 66501600819221906 63404160560727962)))))) (.seq (.seq (.seq (.seq (.w4 64389589274789870 170788865778983030 123500790422639406 62702770925277026) (.w4 100987967726488338 164172180818431818 137857586315202386 119318759340573946)) (.seq (.w4 164734456375090437 36099167910822242 116323217093493758 265367060599475350) (.w4 97886314120811322 63404177740467138 105204487426213634 245238138099141542))) (.seq (.seq (.w4 100982787990684026 137716883066260242 62280567121317726 123499033728320134) (.w4 250587305050051130 170790158468187386 138142561617908478 280283950183419730)) (.seq (.w4 231306375444144150 132794171953716962 216813606461574514 73679122632476682) (.w4 97181157798382834 104780986432423694 104923008155061178 123359533241011098)))) (.seq (.seq (.seq (.w4 171071629198430970 272684160216666886 137997323108815714 130536307633232802) (.w4 171773912119053634 186516122324639518 230317146831519814 175154029850723838)) (.seq (.w4 294211721554493454 203155661838681098 174449436387382010 61855713233539938) (.w4 176239429280006782 63545963223521454 72693152629458698 31878022636177222))) (.seq (.seq (.w4 170790210056293746 74946434370179846 171773912137404030 218882952917622558) (.w4 227503990446427562 171071650672740026 138560273050178318 80469113625714462)) (.seq (.w4 25829351610715661 71466141160522 132789537578092782 68189544545191946) (.seq (.w4 173043526062769922 172760496238564090 99716154901071954 61862842816728438) (.w4 31881252441496482 171773912086286178 173074591601336094 120964745351335701))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121007609200710410 77311815126805 22169845973320702 132791113971862918) (.w4 73260466401773578 62981956690184958 195419382120909530 172619763044651830)) (.seq (.w4 172901233726526198 130536307679895110 121254166049656130 29774330408666566) (.w4 248898012824273802 138138056149241226 90995503118881554 53978640179303223))) (.seq (.seq (.w4 36380642887796050 275216304288269310 22169176105354030 62982102857223870) (.w4 171071633447521046 124769107292918578 121248990619443222 29774330408666566)) (.seq (.w4 121389805527434122 280283950195871570 25970285589536694 134055337616412414) (.w4 35255614886317846 22168042167014770 35293647055297442 168117155647920529)))) (.seq (.seq (.seq (.w4 35255838289362946 68193916744041078 173045140970473218 172760483278687410) (.w4 174590178079088198 119419742720822746 273667316782138822 123360636968436558)) (.seq (.w4 137996811855272866 285635286204485462 215404277392640999 98026673651780386) (.w4 29774330450872078 285632004850258682 289008239954693974 31880762933448058))) (.seq (.seq (.w4 171778658079936354 69315156610419687 171353117012722418 141342197463059982) (.w4 70375446877862 35678050695842558 184022617609410538 181909128826261338)) (.seq (.w4 98730386864016306 172619745770801890 174449436387382062 74946417087157090) (.seq (.w4 124766826522545790 285628319720480790 138557030224430814 14007243423550898) (.w4 280282429880601574 192744041621852946 270995993350180630 190491920928282378)))))) (.seq (.seq (.seq (.seq (.w4 138139168686672638 119419742720822746 138557945189959110 219659819880274) (.w4 35958430448026626 190524485110531582 227508482897549625 230322712952638010)) (.seq (.w4 35958430448031398 138139172890025542 52011321778834194 121956629367168950) (.w4 123360636968439634 109144475737595678 245906908441020174 68048501971290902))) (.seq (.seq (.w4 131802627347908498 170926364675874402 285632009145357054 121956629438074710) (.w4 280283950183418642 194151584146890774 248896367820347370 194191103103536522)) (.seq (.w4 171634596252290813 109430601090047774 25407336578354442 268746332335178466) (.seq (.w4 62983000396863422 245939849787544974 106330563410463774 9785118855071502) (.w4 61855099042070926 172619745820479330 285632009143784182 74947963275251542))))) (.seq (.seq (.seq (.w4 124766826522545790 248897948539884306 141339388406996766 273668098667649458) (.w4 63686112405817682 25685354099445410 79308239875277534 280282923732639302)) (.seq (.w4 100423972929375590 259558178591806210 78891713865517190 86765634439807822) (.w4 171633389411045218 25826134444018526 100420061453287822 63545112832576434))) (.seq (.seq (.w4 268743635100959430 171071629199480242 138142561617908518 248897952725929810) (.w4 119419742521462154 138424139629005586 120690949852040626 216389783312567091)) (.seq (.w4 29765981189506046 138557644305931038 202592041950186334 100560133126557198) (.seq (.w4 99855170049345462 172479012671392562 174449436387382066 74946417087160246) (.w4 172512019447090814 0 0 0))))))))
def a25 : List (Nat × Nat) := [(381,1961749954657428930182161456567456128779942110261747646488),(848,131955220963359),(226,8855450578556306841663),(571,50792913534530667545228000823517544878323779887166),(703,53340141426121734413542987838043586594),(1530,8275718342668052465511746555551768),(1219,132386453946707251414851638),(876,626470203729605035200215146525),(177,50789925204723566243993966226972949729688792014877),(713,123319621092651965143523475),(1225,6874948252374096362780720434900154952964911047930020947622302983104438301)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 121254166094089689 123360632701780822 280286303869275986 24950984479542666) (.seq (.w4 99861346348113366 63544898088930014 70019020081923850 26676327555598274) (.w4 172619745866223450 285632009143784182 248899498882436950 119419742521462154))) (.seq (.w4 123360632912940506 53942907229377298 274092381081765378 132789842614093258) (.seq (.w4 64534742183774970 62280038804426106 279895401816857506 36106194532375449) (.w4 98869174529756462 273671603122800038 174590178170707730 99716215069282134)))) (.seq (.seq (.w4 137997331490737526 279895401816857506 118713559855077977 89583433773024678) (.seq (.w4 277050097643621722 65519904509860646 121527785615855294 116607277814192166) (.w4 68049773300746674 73537259722573582 102388732607137830 171492325410017122))) (.seq (.w4 130536307632706310 289008239919041858 248898459500742378 177264271913459486) (.seq (.w4 171775316639815090 85500380125664042 172758267210435694 172899348274680570) (.w4 493230988168614 135885066550449894 94929027201703534 179653613769919794))))) (.seq (.seq (.seq (.w4 171353125585623738 130538236122439238 248898459429834102 78714788091600670) (.seq (.w4 64530081975699706 65521652516066362 132789490333713026 71466363585526) (.w4 52009973156354846 105208619216211222 83672051116083226 68470727321257738))) (.seq (.w4 177267407189903246 98308161521130030 174311700988105466 121390299482887006) (.seq (.w4 99716154901071954 62280038980718042 280286303837818718 176985592961371530) (.w4 171775316639815090 195454463481025322 132786505512066657 71466363585526)))) (.seq (.seq (.w4 52009973156354846 272686230359051542 74946928222081882 138417220433415806) (.seq (.w4 121957587319066450 118152323440510866 72412562476535071 73116730938426250) (.w4 74951429344924426 171773912137404030 138524479881682718 121105581607291742))) (.seq (.seq (.w4 130536307679236874 280283950183419202 216392238903959574 274087347469877886) (.w4 121815750087345150 240735702486943174 63263577700632586 181906251069589246)) (.seq (.w4 118151047860262322 171071685032480166 174311700988236590 74946928325628766) (.w4 124766826522545790 138417220433420310 280286303869275986 89165613902302602)))))) (.seq (.seq (.seq (.seq (.w4 132786509666520738 62280038966821878 205092427102359054 280287029748767006) (.seq (.w4 47922336865653594 266209982396143271 224696228621393666 212328195360402) (.w4 272679981086212098 30052777538166558 104786328272471786 138558284321720062))) (.seq (.w4 138277303200581642 248898459489734054 119419742521462154 138424139629005586) (.seq (.w4 209597057521881874 73396569480824586 22168364431511230 14004451923919486) (.w4 172474889458093366 123360632671766250 137997323108815606 119419742521462138)))) (.seq (.seq (.w4 289009674461448978 121957587319065974 212586576846556595 209636943631817802) (.seq (.w4 212726713157884710 31599141792845502 115200216279485794 217515202224265390) (.w4 116606388748096562 89441223004064178 109567551394482102 63545331861621530))) (.seq (.seq (.w4 102388449129989898 72974627606172798 31879251002198046 170790210056031602) (.w4 172901276676461310 74947963275255734 124766826522545790 121956629422481430)) (.seq (.w4 123359490311394082 69142564561687314 68329994128132030 246366911281040254) (.w4 132789490333847054 255798749567844750 171071629197906690 121249153776423686))))) (.seq (.seq (.seq (.w4 280286303767298902 110833006774816138 135040684737890238 131801467470024538) (.seq (.w4 248899481635069598 280282691711602058 171602599850216806 97885588381046718) (.w4 70018835398723754 25688811523737538 171071629161464562 120686118114892706))) (.seq (.w4 268746332198571683 105907947230140350 63122698469312254 69596820508182454) (.seq (.w4 171071629199479546 172763073219466034 121389805527434238 100983372261298006) (.w4 124766826526216994 280282919386287742 131770725413098258 119001962457401106)))) (.seq (.seq (.w4 130536307679236866 280283950183419202 73363099925815318 95070262953314058) (.seq (.w4 273668098610104134 35399599363392118 120686259600818910 35963700585370394) (.w4 172337278619420394 99716210728962870 171492351381932114 137997323108815622))) (.seq (.seq (.w4 119419742720822746 121424972748886802 47223455512729797 27656138590591206) (.w4 268605560327307270 174311933009396542 43561888498389854 196407959153185631)) (.seq (.w4 70375223919934 280287029808930134 39902713801151322 176239850199647974) (.w4 63404787658331150 93944839787841574 137013376023725894 8967091586470)))))))
def a26 : List (Nat × Nat) := [(839,740496306132461182280965711934352683139128),(514,15274985080650961412159),(1449,5977299375626260149800078051314470315006345276),(936,4564052252570522626423208235130937),(857,1010231615908018877219925549113),(862,8855450578560199319581),(1239,92155637866359616539695153663274105363839205487543073986895388688),(309,167630128722451333998359018340835920955225241913892880),(2087,374844462288011277223642826106690122976540489760219220800432580774500061766264861832331395102)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 39 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x28045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc46308c5f18ba311c61a8c0d17862e4c5538a7011c621c44378860109020a04138826104a1fb03e207be0efc1d8039206d60ca219342fa05ee0b3414f829e053a0a7014741fb83b806d00ad415902ac04ca04f800b0014 else 0x28845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a021403) else (if page < 3 then 0x29045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a221443 else 0x29845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a421483)) else (if page < 6 then (if page < 5 then 0x2a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c3 else 0x2a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a821503) else (if page < 7 then 0x2b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa21543 else (if page < 8 then 0x2b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac21583 else 0x2c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c3)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b021603 else 0x2d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b221643) else (if page < 12 then 0x2d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b421683 else (if page < 13 then 0x2e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c3 else 0x2e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b821703))) else (if page < 16 then (if page < 15 then 0x2f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba21743 else 0x2f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc21783) else (if page < 17 then 0x30046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c3 else (if page < 18 then 0x30846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c021803 else 0x31046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c221843))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x31846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c421883 else 0x32066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6618cb31946324c6418c7318c6314c6218c3) else (if page < 22 then 0x32866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c829904 else (if page < 23 then 0x33066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca29944 else 0x3388670cce119c1338066fccdf19bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc29984))) else (if page < 26 then (if page < 25 then 0x3408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c5 else 0x3488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a05) else (if page < 27 then 0x35086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a45 else (if page < 28 then 0x35886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a85 else 0x36086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac5)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b05 else 0x370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46) else (if page < 32 then 0x378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86 else (if page < 33 then 0x380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6 else 0x388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06))) else (if page < 36 then (if page < 35 then 0x390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46 else 0x398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86) else (if page < 37 then 0x3a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6 else (if page < 38 then 0x3a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e859d0a3a127420e839d06 else 0x3b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d49)))))) else (if page < 58 then (if page < 48 then (if page < 43 then (if page < 41 then (if page < 40 then 0x3b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d89 else 0x3c147824f041e073c0c7814f021e033c047804f001dff3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc9) else (if page < 42 then 0x3c947924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b else 0x3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cee79d8f3a9e743ce679c8f389e703cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b)) else (if page < 45 then (if page < 44 then 0x3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e else 0x3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf) else (if page < 46 then 0x3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f else (if page < 47 then 0x3f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d48fa81f4f else 0x3fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f92)))) else (if page < 53 then (if page < 50 then (if page < 49 then 0x40228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd2 else 0x40a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500ba016402a8051009a012) else (if page < 51 then 0x4130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b5036206b40d481a5034206740ca8191031a06240c2818102fa05e40ba817102da05a40b2816102aa053 else (if page < 52 then 0x41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b105520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d2099 else 0x4236846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db))) else (if page < 55 then (if page < 54 then 0x42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c else 0x4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d) else (if page < 56 then 0x43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d else (if page < 57 then 0x443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f021df else 0x44c0897d12f225d44b8896d12d225944b0895d12b225544a8894d1292251449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a22444468889110a220))))) else (if page < 68 then (if page < 63 then (if page < 60 then (if page < 59 then 0x45428a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d1312261 else 0x45c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a2) else (if page < 61 then 0x46448c85190231f463c8c7518e231a46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e2 else (if page < 62 then 0x46c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a0a340467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca91942327464c8c951922323 else 0x47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba39547288e4d1c8a38f471c8e351c6238b47148e251c42386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28d9d1b32365))) else (if page < 65 then (if page < 64 then 0x47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347628ec11d7a3ae475a8eb11d5a3aa else 0x485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb) else (if page < 66 then 0x48d691a9234a46848ce9199232a46448c69189230a45f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b else (if page < 67 then 0x495892ad25524a94950929d25324a54948928d25124a14940927d24f249d4938926d24d24994930925d24b24954928924d24924914920923d247248d4918922d24524894910921d243248549089209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c else 0x49e293c1277a4ee49da93b1275a4e849ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad)))) else (if page < 73 then (if page < 70 then (if page < 69 then 0x4a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca5184a2e945928aa5144a269445288250f4a1c9435286250b4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f2 else 0x4ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa534) else (if page < 71 then 0x4b7096dd2db25b54b6896cd2d925b14b6096bd2d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258e4b1a96292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa574 else (if page < 72 then 0x4bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b9 else 0x4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987530e261a4c32986130b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f9))) else (if page < 75 then (if page < 74 then 0x4d0499fd33ea67c4cf699e933ca6784cee99d933aa6744ce699c5338266f4cdc99b5336266b4cd499a533426674ccc999533226634cc49985330265f4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264e4c9a9931325a6494c90991d32326454c88990d32126414c8098fd31f263d else 0x4daa9b4d36926d14d9e9b2d363a6c64d8a9b0d36126c14d809afd35ea6bc4d749ae535b26b54d649ac535826af4d5a9ab1355a6aa4d529a9d35326a54d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a153422683) else (if page < 76 then 0x5b26b449426ab0b5a5ea04566827c359eea2ed7312ddd5192a1a57a7adb65c68b6c168a2d605150af656adaa6e5e4cb3d5640a90b52deb485778ad0c52c8b7fd6afa90a5c449dc56d928ce5e1cb9bd65aaf1e5b02b4a16972ce959feb1d966c275e526cbd016f72f3658eea66969dae1b4e6a9c0d37f26d7 else (if page < 77 then 0x5828aa6d54b2ae559cca4fd5422a065800b4dd4fe2978551aa2e942d27935b14aa954f0aa215404bb99630a86b4ef4b925477a9d65d68bd4d64f286c50c2a0294d72eb35c76a6fd7ad2d965894ba756692ed3538eb97553baa7353fcb249600aab75568b0c53bf2f3b5d089e314272acd55bca53179cabc7 else 0x17b22872)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10045 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10045)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 2, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4930) : wantedMask i=outRhs i := by
  by_cases he0_39 : i<2496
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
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
            · by_cases he22_23 : i<1472
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_26 : i<1664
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
      · by_cases he29_34 : i<2176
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
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
      · by_cases he39_43 : i<2752
        · by_cases he39_41 : i<2624
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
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
            · by_cases he46_47 : i<3008
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
      · by_cases he48_53 : i<3392
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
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
        · by_cases he53_55 : i<3520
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
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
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
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
        · by_cases he63_65 : i<4160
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
        · by_cases he73_75 : i<4800
          · by_cases he73_74 : i<4736
            · have h := outPg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · have h := outPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
          · by_cases he75_76 : i<4864
            · have h := outPg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · by_cases he76_77 : i<4928
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1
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
