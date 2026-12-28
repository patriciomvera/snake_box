import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 38).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3600d703580d503500d303480d1033c0ce03300c503100bf02c80b102c00af02b80ab029c0a402840a00268095024c09202440900228089022008401dc06c018c0620184060017c05e017005a012c04701180440108041010003f00f803d00ec02e00b002b006c01a00640180058014 else 0x650193064818e063418b061417505bc16e05b416c05ac164058815f0578150053c14d052c1450510142050414004fc13d04ec13a04e413704d413404c412f04b812d04b01270494124048c122043410b04281090420103040410003f80fd03f00fb03d40f103a00e403740db03680d9) else (if page < 3 then 0x94c24e093424108f823c08e823808d022f08702190860211082c208080c20108001ff07f81fd07e81f907e01f707d81f407cc1f107bc1ee07b41ec07ac1e507901e207681d807481d1073c1cc07281c807181bf06f81bd06dc1b506c41af06b01a506901a3066819906601970658195 else (if page < 4 then 0xc983250c903140c4c3060c143040c0c3020c043000bf82fd0bf02fb0be82f30bbc2ec0b5c2d20b442d00b342cc0b2c2ca0b242c80b1c2c60b142c40ac82b10ac02ae0ab42aa0a942a40a8c2a10a8029f0a7829d0a602950a2027809c026f09a8264098c262097825c096c25a0964258 else 0xf7c3de0f703d70f483cf0f383cd0f303cb0f283c90f203c60f083c00ef03b70ed83b40ec03af0eb83ad0eb03ab0e7839c0e6c39a0e643980e5038b0e283890e203870e183780ddc3750dcc3700db836a0d9c3660d943620d843600d7c35e0d443500d3834d0cf83310cc03290ca0327))) else (if page < 7 then (if page < 6 then 0x12ac49e127449a12604961250493123848b122448811f047b11e847911e0474117c45b1168451114044e113444c112c44a1124444110843c10ec43a10e043710d443410cc43010bc42e10b442c10ac41e106c418103440c102c40a10244080fec3f90fe03f70fd83f50fd03f10fc03ec else 0x150053f14f853d14f053b14e853914e053714a85291488521148051d147051b1464518145c5161454513144850f143850d143050b1428509141850514104fd13d04f313c04ef13a84e813684d713544d1132c4ca13084c113004bf12f84bd12f04b812d84b512c84b112bc4ae12b44ac) else (if page < 8 then 0x18a06271894622187c619185c614183460118005ff17f85fc17e45f217c05ed17a85e817905de17745d517445c817105c317085c016ec5b616d45b316c45b016bc5ad16b05aa16a45a8168059e167059a165c595164057f15f857c15e057315b056a159c565157855d153854d1530546 else (if page < 9 then 0x1b7c6d91b606d71b586cc1b206c61afc6bd1ae86b81adc6b51ad06b31ac86b11abc6ac1aa86a81a546891a0c68119f067419c867019b8668199c6651990663198465f197865d196c65a1964658195865519506531948651194064c192c64a1924648190864018f063018b862c18a8629 else 0x1ee07b51ed07af1eb079f1e7879c1e647931e4478d1e2c7861e147821df87761dd07611d8075f1d647551d0c73f1ce07311ca87291c987251c907221c8071f1c7471c1c687191c607171c4c7121c4070f1c2c70a1c247051c087011bfc6fd1bf06f21bc06ef1bb86ed1bb06e81b946e2)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x22ac8a922a08992254894224c890223c88e223488b22288892204872218485f21588532120847211884520d082b209c821201c804200c8011ff47fc1fec7fa1fe47f81fdc7f51fd07f31fc87f11fb47ec1fac7e31f707da1f607d71f587d21f447d01f347cc1f287c51f047bd1ef07bb else 0x2658994264c98225f497c25ec97a25dc96f25b896c2598963257495c256c95a253493d24e092f24b892d24b092b24a891d246c91a2464918245c9162454914244c90c241c90524048fa23d88f523c08ed23b08eb23a88e823948e4238c8e123808da23608d5234c8d223348cc232c8b6) else (if page < 13 then 0x2944a4e2928a492914a432908a412900a3f28f4a3c28e4a3828dca3628cca3228c4a3028bca2e28b0a2b28a0a272888a212848a10283ca0e2834a0c2828a0627e89f927e09f327c89ed27a89e0277c9dd27709d927609d727589d527509d026949a0267c99e267499c266c99a2660997 else (if page < 14 then 0x2c84b202c7cb1d2c70b1b2c68b132c38b032bf4af62bc4acc2b0cabb2a3ca8e2a34a8c2a2ca8a2a1ca862a14a842a0ca812a00a7f29f8a7d29f0a7b29e4a7829dca7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a58 else 0x3bf0efb3be4ef83bd0ef33bc4eec3b9ceda3b54e9c3a68e983a50e903a38e6a3900e0f3734dcc372cdc83714dbb36d8db136acda63684d653590d633580d5f3574d573548d4d351cd4234f4d38344ccfd33e4cf833d8cf533d0cf133c0cee33a4ce43378cd93350ccf32acca32ca4b22))) else (if page < 17 then (if page < 16 then 0x40ed03840dd0364065018405d014404cff63fd4ff43fc4ff03fbcfee3fa4fd03f2cfca3f20fbe3eacfaa3e9cfa63e90fa33e88f9f3e78f9c3e58f733dc0f6f3db8f6b3da8f693da0f613d6cf563d48f513cf0f383cdcf353cd0f333cc0f2f3cb8f2d3ca0f233c78f1a3c64f143c04f00 else 0x43f90fd43dd0f543d10f343c10ee43a50e8439d0e643910e243450cf43350c843150c343050bd42f10bb42e90b842d50b342c50af42b90ad42ad0aa42a50a842990a542850a041a906041610574159055414d051413d04e413504c412904941210474115044410d04240fd03e40f503c) else (if page < 18 then 0x4659193463518b4625188460117f45f917d45f117b45e517545c116e45b116b4589161458115f457915c4561154454d151454114f453914d45251474515143450513f44dd13544cd13244c512f44b512b44a51264491123448511b4465117445910f443910c442d10a442110644050ff else (if page < 19 then 0x488d222488521d48652134849211483d20e4835208480d20248051ff47f91fc47e91f647c91f047b91ed47b11eb47a11e347851df47751db47551d347451cf47391c9471d1c5470d1c246ed1b946dd1b646d51b346bd1ac46ad1aa46a51a8469d1a646951a3468119e467119b4665197 else 0x4bb12ea4ba52e74b952e34b752d94b612d74b592d44b4d2cb4b212c64b152c44b0d2bf4ae52b64ad52b44acd2b24ac12a74a952a44a8d2a24a8529c4a652974a592934a352894a1d28349e527849d927349a92684999260497d2584955253493d24c4919243490924048e923948dd224))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x4dd13734dc93714dbd36a4d993654d913634d8935c4d653584d5d3564d553544d4d34e4d2d3484d1d3464d153444d0933f4ced33a4ce53384cdd3354cc132e4cb132b4ca53274c953224c8131f4c7931d4c613164c513124c2d30a4c253084c1d3054bfd2fc4bed2fa4be12f64bd12ef else 0x511d446511543e50f543650d143250c142e50b542b50a94255091423507d41e506d41950614165055414504d4125045410503d40e503540c5011403500940150013ff4ff93fd4ff13fa4fdd3f64fd53f44fc93f14fc13ef4fb93ed4fb13eb4fa93e94e5d3934e3538a4e2137f4df537b) else (if page < 23 then 0x53514d253454d0533d4ce53354cc52fd4be52f54bc52e94b952e14b752d94b552d14b152c14af52b54ac52ad4a9529d4a652954a4528d4a1527d49e527149b525d48f523948c522947b51e947951e147751c547051bd46e51b546951a1467518d462518145c516544e513144a5125448 else (if page < 24 then 0x58bd6245885617583560557dd5f557d15f057bd5c957115c156e55b5564958b561157155a9566558d55f5575557553954d550153b54d553454cd53154b552c54ad5225485520547d517545950f540950153e14f153c14ef53b54ec53ad4ea53a54e8539d4e6536d4da53654d8535d4d6 else 0x5fdd7f45fad7ea5fa17e75f757db5f517cc5ee57aa5e1d7775dad7655d5d7565d517505d3d74d5d217435c957215c697115c257035c016fb5bcd6f05bbd6ee5b996e25b256c45b056bd5ae56b75ad56a25a8169f5a516895a0d6825a0167d59f167a59b966a599d65b596164b58e1637))) else (if page < 27 then (if page < 26 then 0x64c192d647d91b646990e642590864058fc63e98f563b18e963918da635d8d663498cf630d8bc62e18b262b5896624d88f6235887620d88261ed87961d587261b986d616d8596149851613d84a612583960cd83060bd82d60a9829609d825608d821605d8166045810601d804600d7f9 else 0x6a31a8069e5a7869cda6e69a9a656945a4a691da4568fda3e68a9a24687da1a6849a0067e99f967dd9ef67ad9e767999e567599cc67259c666e19b066bd9a8668199c666d9946631986660d97d65f197665d597365b196a659d9596561956654d951653994c651194364f993664c9931) else (if page < 28 then 0x7071c0c6ff5bfb6fd9be66f85bdf6f65bcd6f31bc86f1dbc06eddbb56e8db9a6e39b8d6de5b776dd9b746d9db506d31b496cf5b366cc1b246c79b126c29b056bf1afb6be9af96bddaf66bd5af26bc5af06bbdaee6badad76b1dac46b0dac26ac9aac6aadaaa6a9daa36a79a9c6a65a93 else (if page < 29 then 0x77b9ded7791de17769dd97761dd67751dd37745dcf76f1dbb76d5db276b9dac76a1da6768dda27685d987629d88760dd7975d9d6a7599d587559d4a751dd46750dd317499d177439d0473a9ce67391ccf7339ccc72fdcb37299ca471e5c7871cdc6a71a5c587151c507139c3770c5c27 else 0x7c4df127c41f0c7c19f057c11f037c01eff7bf1efb7be9ef97be1ef47bc1eef7bb9ee87b9dee47b8dee17b79ed87b49ed07b21ec67af9ebc7aedeb57ad1ead7a89e9e7a2de7979e1e7779d5e6a7979e597955e52791de3e78f1e3078b1e2b788de1e7869e187855e127811dfb77d5df2)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x8122047811a045810a03f80ea03780da03480c602e80b202a809e0258092020807201b806a01980620168051ffe7fe5fef7fb1fe47f41fcb7f25fc17f01fbf7eedfb67ed1fb27eadfa67e91f9f7e4df917e41f8e7e19f7c7dc5f697d95f527d2df427d01f397cd5f247c85f1a7c5df14 else 0x868a199864618f862e17a85e617885c616b85aa161857e15e8572156852a1478516144850614084e213784da1268492123848211f847a11c846e1178452112842e10183f60fa83b20eb839a0d683460c582c60b082be0a8827e094822e088821607f81ee0778196057815604d812e049) else (if page < 33 then 0x8ad62b38ac62b08aae2aa8a562948a3e27c89ee27389b2260897e25e897625c896e25a8962257895a254892a249891223f88fa23b88e622f88a22278886215885220e882a1f187be1e787821d9873a1cd87321ca87261c787161c287061c086fa1bc86e61b686c61b086b21a986a21a5 else (if page < 34 then 0x8fde3f68fba3e48f863d08f323c78f0a3ba8ed63b48ebe38e8e0a3778dd635f8d7a35c8d5a3558d4a3518d4234f8d3a34a8d223458d123408cba32c8ca63278c8a3218c6e31a8c663158c523128c2e30a8c263088bfe2fe8bf22f78bce2f28bbe2eb8b9e2e58b662d88b262c38afa2b8 else 0x96ae5aa969e5a5969259b966a59995da5639586560957e55c954654f9522547951a5459512516944e50994225079416504940e50293fe4fd93d64e5938e4e0932a4c8930a4be9286496920e471918645e9152452914644f912e449911e4469116441910243d90ee413904640e9036409))) else (if page < 38 then (if page < 36 then 0x9a2267f99fa67699ce67199c266e99b266a998265f997a658994a650991263b98e663798da63298c262f989a623988261f987261b9856610983e60b9826605981260297fe5fc97ee5f997da5f297c65f097be5ee97b65e3977e5dc976a5d8975a5d5974a5ce97265c797125c396da5ac else (if page < 37 then 0x9ebe7ae9eb67ac9eae7aa9ea67a79e9a7a59e927a39e8a7a19e8279c9e5a78e9e367869e167849e0e7829dee77a9de67749dca7669d867609d7e75e9d6e7599cee7329c9e7269c1a6f79bd26f09bbe6e99b8e6e19b7e6d69b3a6c89b0a6bd9ad26b19a9a6a59a866a09a7e69b9a62690 else 0xa5f6979a5de973a5be935a4ce918a41a8e8a3328b1a2be8a8a272891a24288fa1a6868a196862a16e856a156854a14e852a146850a13e849a122844a10e83fa0ee838a0ce825a07e809a0127fd9fd27ef9faa7ce9f367c49f0e7c29f067c09ef67bb9eea7b79eda7b49ece7b29ec67b0)) else (if page < 39 then 0xaa12a82aa06a80a9fea7ea9f6a7ca9eea7aa9e6a78a9dea76a9d6a74a9cea72a9c6a6ea9b6a6ca9aaa69a9a2a50a936a4ba91ea46a902a3fa8faa3da8f2a3ba8dea30a8baa2da8aaa28a88ea22a882a1ea86aa19a856a14a84aa0ba82aa09a7de9e8a7929d4a7269c6a67299ba64a980 else (if page < 40 then 0xab46aceab36accab2eacaab26ac8ab1eac6ab16ac4ab0eac1ab02abfaafaabdaaf2abaaae6ab8aadeab6aad6ab4aaceab2aac6ab0aab2aabaaaaaa9aaa2aa7aa96aa3aa86aa0aa7aa9daa72a9baa6aa99aa62a97aa5aa95aa52a93aa4aa91aa42a8faa3aa8daa32a8baa26a87aa1aa85 else 0xacfaad9ab4ead2))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2564 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 4, refAt (2560+i.val)<11071 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2564) : refAt i<11071 := by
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
      · by_cases he35_38 : i<2432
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6017, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2564) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6017, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 192886923470252045 95638736225110922 95914481714924590 104927741168649958) (.w4 319976495982118654 314339089412983550 223431253359270586 338830006677343602)) (.seq (.w4 357272909918047598 357976782027948134 360821935736036966 356710041543315537) (.w4 305903210997417490 26529830466297150 12182208736988462 22315312494870866))) (.seq (.seq (.w4 351863048700270 283798573388989750 193871811134030354 40744952481385846) (.w4 43980750999716818 359101234248613890 203020018259272066 62420248098575718)) (.seq (.w4 62701572869790642 147711340863227634 202595310514939434 351917781472448610) (.w4 335307175638673322 193029821471598578 301857738633713294 20486639929066041)))) (.seq (.seq (.seq (.w4 211108412195262 121817094602171802 2604590620944354 360087865607129978) (.w4 126182099969183826 72693414733616778 249459103023041418 319968563176606366)) (.seq (.w4 314339089412983550 223431253359270586 338830006677343602 357272909918047598) (.w4 359805621850417074 203160455243573182 301822554261628918 360510072946141074))) (.seq (.seq (.w4 232570909388220423 108304187003046870 108722881921748178 104927741168649958) (.w4 99018587724646142 240741066699507446 62420321044601678 223431253521275826)) (.seq (.w4 147573596811892350 359236139253960050 359947102538770438 273815708179703098) (.seq (.w4 353754588534740334 281264481666312206 245939239808870298 360218655860007414) (.w4 359241237457600518 119415838355293566 351919976074258438 335317977703720774)))))) (.seq (.seq (.seq (.seq (.w4 193029821471598578 360791527523030670 296474416907395458 357972001606143418) (.w4 281264481769859058 2604590620942838 20477783624191790 194015583807308754)) (.seq (.w4 138841172277404338 64249448952306902 62419294728951430 147567764221402034) (.w4 359940470831523754 125619119842855034 357130587394221894 223431253557716974))) (.seq (.seq (.w4 335317406329015666 193029821471598578 193735487815653006 31043579086444202) (.w4 301822549961150254 335318076490196902 343762218415761394 338831685933668558)) (.seq (.w4 351920289597562470 286054960456837035 9367794151921034 46522413852198114) (.w4 192746185981887590 343755823100269930 147569439258777806 273804893229622686)))) (.seq (.seq (.seq (.w4 138811293422785902 31603969566514398 317437869868387526 62420570296484878) (.w4 203159072121756594 357265883203571810 125614129082469674 343752481526711366)) (.seq (.w4 338831685933668558 353568151768498 192886923545609522 351354913141073667) (.w4 193029821317191138 54959257475454606 296049967867561266 273805898318943882))) (.seq (.seq (.w4 193731382760379758 356850701541484291 138847546057494590 18789023905943502) (.w4 192183055778120198 240741161430097510 249459102995515674 61715276371004782)) (.seq (.w4 147569456463422182 38495536656225646 223431253257293854 197148377136172402) (.seq (.w4 40180593736359821 234967526042337334 100277790558198374 8374161998811086) (.w4 136702211003190562 351777589241784022 146300130586730226 284225871250132942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2040717241025706 47784142168850470 634755409321858 125612638799472386) (.w4 38216140291511690 203020018338038854 317443221312836966 112803315301423802)) (.seq (.w4 343758928195554486 120967567249447118 95914481714924190 147713586896111334) (.w4 3599708864980382 197144236778790502 357687838118448941 120965574378065982))) (.seq (.seq (.w4 314343363055134250 37088831770398822 293938905504612354 193029821172220006) (.w4 203019709023065742 296472166396826986 353005562168362 284220579688939534)) (.seq (.w4 203020018280507326 121111427310490982 123498260891375230 203160455243563110) (.w4 92257595437321650 1768231905857142 115054118909313038 55944867596935054)))) (.seq (.seq (.seq (.w4 343755007021230014 61715276470622414 147573596811895526 3597776256568758) (.w4 203160455243564046 192886923460808050 194294950190091698 145171146628342094)) (.seq (.w4 343755007015329654 351924429954947278 293085821690128298 36521488023625602) (.w4 121110808694824550 196580973302060390 305612609215726697 121105036119581366))) (.seq (.seq (.w4 273804893444703246 71766945240430 32582508008415370 142360206762250302) (.w4 333483408067732682 39759605383372686 38069497043025962 321661720866391090)) (.seq (.w4 147711340863234878 357272853868384354 36521488023625602 192746190267686502) (.seq (.w4 283379363241858698 202595310514939434 47751990967084446 142356543093544342) (.w4 48353568726918926 40043326573314098 43989512724353086 321661721014507706)))))) (.seq (.seq (.seq (.seq (.w4 147567764401491310 3597776256575402 203160455243564046 145176605680276838) (.w4 121111427310493558 311071032948495998 122656893798649030 42715286190366894)) (.seq (.w4 357965821052519778 9218591429824118 196545745799026006 293938905495572510) (.w4 192886609937766022 112802211685016502 95638878133225198 147713586895849182))) (.seq (.seq (.w4 223431253334364258 123507486354247026 193029821141559210 71676596262542) (.w4 115907321601302666 38216243325374518 223431253410911698 357272454512446834)) (.seq (.w4 203158101651658195 202595310514939434 256075280113837470 285771814550182818) (.w4 243266361436868018 214839398791974386 6826165524830226 283797160309629306)))) (.seq (.seq (.seq (.w4 289712094900986078 353885971425461666 202876600693624894 321661416068290186) (.w4 62420321038435342 61857044799101874 147567764401489626 3592575114612078)) (.seq (.w4 204286664312823398 197107308653254330 121111427310495658 130226564330628510) (.w4 142364634653206346 202595310514939434 123367311432951198 283798573345474118))) (.seq (.seq (.w4 192886923464349146 136729285409539711 58477390899517798 195556168146682222) (.w4 196828698512400258 192884419504442802 202595310514939434 147573596811895526)) (.seq (.w4 273804893449686454 204708911147062638 84520800114021842 136730092871421426) (.seq (.w4 263959690223228946 81985469036823426 95638736225110034 357271707056932574) (.w4 290697257193508138 147567764332942982 121111427310488942 263988736960701854))))))))
def a0 : List (Nat × Nat) := [(2538,138543767330881),(2082,2314910686910193695),(2496,88064153906227057440000328096301547531),(2013,33249039068084008024285215),(1396,72539681742989656309899295),(1400,1139547610022535245),(2142,636373724043401618812073156639),(1398,633897840201695067225526378527),(1875,14467256819690537041092394252140554334319117101847971794646420079259992068)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 333483407887899981 283798573345473694 9360157699282570 204708876777889382) (.w4 272933230853690834 256076324792239530 263957504010951918 100285637559133954)) (.seq (.w4 637293707723934 46796651815436298 202882124192219402 321661416068290186) (.w4 106330614902758074 95638878133225198 147713586895849182 223431253334364258))) (.seq (.seq (.w4 123507486354247026 193029821141559210 196827375577405070 80860324104216954) (.w4 237782856447625470 311106353557214946 72700728993581630 62419066907986262)) (.seq (.w4 62841210646240178 61715276371008566 147569456463422182 223431253334365550) (.w4 216851625505918322 130252620663037289 9226730192967698 328133798760350594)))) (.seq (.seq (.seq (.w4 196963663418298430 301536075558880678 240741066936886198 249459102993810446) (.w4 121110791543268906 338830006626225518 273804893227394986 301571251284415854)) (.seq (.w4 50740329257966081 354316172631941342 145181557807186318 196543650037834106) (.w4 114493067295007550 223431253454030574 147707685666100862 357272854071283810))) (.seq (.seq (.w4 193029821141552426 110692784627357326 355296237086247530 62419238686104250) (.w4 203159072121756594 79309249212518498 121111427310489446 355329763495060894)) (.seq (.w4 279858301743203961 32589569853161486 91419841446879466 117029107947346970) (.w4 223431253454030574 61715276394600062 147573596811895526 118582236828863850))))) (.seq (.seq (.seq (.seq (.w4 203023952649462906 119705881951798286 38351075278004218 203160455243566450) (.w4 293085821883059630 351920087599613326 59189509134133107 289717102704004486)) (.seq (.w4 123648683491525534 147711340750116490 147569439354070570 123507885710189982) (.w4 36521488023627690 121110808694824550 71676825638246 77760010579845258))) (.seq (.seq (.w4 254531571105467750 13307554615853862 134759995612276630 321662240652201786) (.w4 107314901181597978 223431253454030574 61857044675106430 338830011076380378)) (.seq (.w4 334472667790119010 202874204197299414 192748779976068426 193029821250994278) (.w4 78088979945102 294363196506185866 120406919245530510 351777485016246130)))) (.seq (.seq (.seq (.w4 355293092982760558 240741066936886198 202598433068224614 357265806029951074) (.w4 50042302608516386 273805898328385298 38357156961391982 353314004374994)) (.seq (.w4 284223122309580110 37510262276824286 18797321655616562 192746181624663818) (.w4 114491061616714678 223431253454030574 147707685666100862 273804893432516706))) (.seq (.seq (.w4 48168710175135086 123357626211172362 121950376079335310 290552551187219498) (.w4 321661411782754838 62420570075505470 202598433068227506 147567764221398386)) (.seq (.w4 193029821141558686 66927630447515278 37789160345766782 288583347301715334) (.seq (.w4 116745704519434310 103935749883369490 62559727074091910 37092684043854566) (.w4 118581180424847362 240739086719453150 223431253410910310 193025968741223794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116780442211263902 39900536090461529 43988615076187570 212259466186122) (.w4 247065625045442626 115054200361783126 107315236420916582 343758928195554486)) (.seq (.w4 147707685741992142 357265801734983778 334472667680935210 351924215063186802) (.w4 193029821172225674 294361105000765070 355297787310572942 117456049286448319))) (.seq (.seq (.w4 1768231837306482 43989138834784270 290552551187219498 136593457079976470) (.w4 62419294512554934 202598433068227506 61715276371004782 147573596811895526)) (.seq (.w4 203023952643958698 119705881951798286 192750729913638906 50035872965394534) (.w4 347874086807346790 295341607261904097 43989138834784270 290552551187219498)))) (.seq (.seq (.seq (.w4 137152532973421078 294363299864052926 48634927880408394 192746185981887886) (.w4 72693414587999158 223431253454030574 61857044675106430 338830011076380378)) (.seq (.w4 3599709055291490 121110606957577282 288060654256332390 20028891795102945) (.w4 142788801528012602 2604380167415058 76354573800247098 139263595287483874))) (.seq (.seq (.w4 72693414733615150 223431253454030574 61857044675106430 338830011076380378) (.w4 3599709055291490 203160455243572346 20030528211723554 120546007715618618)) (.seq (.w4 121811721632287818 24137984949945370 112802211640442954 95638878133225198) (.seq (.w4 147713586895849182 223431253334364258 351924429954944370 193029821141552566) (.w4 115058911867901582 251859473461389226 112241297515809942 129136659375655034)))))) (.seq (.seq (.seq (.seq (.w4 256081195289874186 103938077862339510 254109148113210318 319968563176606366) (.w4 314339089412983550 223431253359270586 334472667790250082 15702849365410850)) (.seq (.w4 34692420135616514 203022487797694474 357265883334907242 291546741903134066) (.w4 273804893432520698 196546085282846062 129270198626853367 319266452227431398))) (.seq (.seq (.w4 357406002128295710 119283351669509422 333481196133099266 321661411782757810) (.w4 103937201461068814 62701572869786354 43990672136537842 12878916851663114)) (.seq (.w4 322644336373072418 347976951379207950 20619461530812862 283798573345473498) (.w4 123507340316317322 291546741903140778 196548258350440442 62419238712058598)))) (.seq (.seq (.seq (.w4 203159072233298866 202595310514939434 120974211554938978 319265481486145475) (.w4 305899461544188578 114493389488983238 223431253454030574 62559727074086254)) (.seq (.w4 122797962000802534 38356847568560290 46513742063543970 46795225647874634) (.w4 334046315053129602 334325599740169654 338834293137547486 203160455243563110))) (.seq (.seq (.w4 333873843119134334 118721054479024814 120685259109240778 253123539081173506) (.w4 15702849543147366 122793851611841098 293940438535307266 334323245808944426)) (.seq (.w4 288028304647200862 196541073172800802 192746185903374438 36528725065405802) (.seq (.w4 102248003717111398 343758928195554486 120967567249447118 314339063642393246) (.w4 147573596863533158 196585989749806446 331791512915352297 328591281424368706))))))))
def a1 : List (Nat × Nat) := [(1540,42540427871872946371848947627245281326),(2091,615301641447810450967944547200353426448529),(1396,1080907346446131231),(2334,57676514625822643869210895673447016645367239333727663524643193251682058485771)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120970066920678521 202595310514939434 193029821172229534 328592849187182222) (.w4 94509568115543913 328561877973011054 202595310514939434 203160455243572638)) (.seq (.w4 23583649622234578 136730638290980618 223431253527694986 273815123917737330) (.w4 328592849048638830 40041226444415469 43139628626544678 74388797341770046))) (.seq (.seq (.w4 223431253454030574 147707685666100862 338831393900533390 120548197069194306) (.w4 2464205378224462 129134602096017430 74946322766045610 217942383919828270)) (.seq (.w4 24703507393748470 48634837709691234 136586902919127358 36528724891733806) (.w4 74383205074804326 95638877994814194 123507885655000798 122796703676306898)))) (.seq (.seq (.seq (.w4 62138528323541214 104926951021807330 247074253675759358 114500849857534466) (.w4 249459103027766078 202598433068229558 338831703138307438 269903014292557922)) (.seq (.w4 130252569106128597 118714358607978922 62419346178778566 223994452395891634) (.w4 314339072232589990 334607400939098214 196546102453280358 202595310514939434))) (.seq (.seq (.w4 14997859570656670 343761526795603442 338831685933668558 217973385055379046) (.w4 217936431012717781 208787811564199414 321661725315373570 107320690763834174)) (.seq (.w4 343758928195554486 120967567249447118 193025968741748838 328562569667749278) (.seq (.w4 130114601965100535 283801485601606730 331794884464157930 145171889639589242) (.w4 36527264669963910 61857044799097990 123507885890275034 62420321171875754)))))) (.seq (.seq (.seq (.seq (.w4 320676447043394482 147711340821813022 338831686028961322 2607339491364206) (.w4 332533700576616038 123500524108844145 125615894330382387 321659874324588238)) (.seq (.w4 223431253454030574 147707685666100862 338831393900533390 301952554192379607) (.w4 130256224151994782 277748811463986290 2613790430405926 254104977896838790))) (.seq (.seq (.w4 351915973033265822 106334987478175158 121959060493371118 199223507875996526) (.w4 240739709625508762 223431253410910310 147566948380513918 112072373149701486)) (.seq (.w4 8940208697970018 42573535037820698 273810974792951030 254109148113210502) (.w4 314339063642393246 193025968741748838 357265883351551342 121111427310489386)))) (.seq (.seq (.seq (.w4 331621923052004766 193029821250994846 73115325606499982 251857408593430550) (.w4 129133296631746314 136730638238687622 255092781650748650 208224835909526382)) (.seq (.w4 321663344635092470 112803663227460282 106329622826518318 95638878133225198) (.w4 147713586895849182 120969761926485646 202595310514939434 112072253110560158))) (.seq (.seq (.w4 111151200486755414 2322922604799125 273808475308752982 269900488861226350) (.w4 81250863165807673 94515877292738786 208229349931162406 206119837965686362)) (.seq (.w4 240734864894004614 249459103032871194 95638877958637286 147713586895849182) (.seq (.w4 120969761926485646 202595310514939434 357264929652286878 80996892209744135) (.w4 93808684090754850 225116658815016018 234404607102752602 81282035072964322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 317443221243497022 102248351600810682 249459103034443582 121110791543268906) (.w4 61715276371004782 314339098003180454 147573596863533158 81321205320455534)) (.seq (.w4 316731948853041045 110692454889458283 2325953779043678 251431111452599682) (.w4 234261271043973510 317441760964315774 70864093571652282 249459103034444010))) (.seq (.seq (.w4 120974361998595658 62841210646239750 338831703138312934 121111427170111586) (.w4 72165636201977470 359520762329236761 42573535025371002 202876832595387638)) (.seq (.w4 351922445811518830 331649061803075498 62841210646239750 338831703138312934) (.w4 121111427170111586 14992327516984958 40041226535510510 117588158274928654)))) (.seq (.seq (.seq (.w4 234265222440098898 84097996129510326 62420570116262746 202598433068227506) (.w4 203159072121752946 351924429946032226 210092205822519210 211460960634474061)) (.seq (.w4 202595310514939434 203160455243572638 91412388748430778 199223653672490834) (.w4 321665414688609802 114493389417554750 62701572804118254 61857044799096562))) (.seq (.seq (.w4 203159072301844186 343755007012048994 338831685933668558 331650371911624618) (.w4 124069762125957123 260719588077931046 299425064714577026 122801857616877790)) (.seq (.w4 273808715705030446 74381925216885434 104927410456562482 62138528187614974) (.seq (.w4 61857044799096546 203159072301844186 343755007012048994 338831685933668558) (.w4 81284375975896850 45957396757193938 337989885306535942 634755628467558)))))) (.seq (.seq (.seq (.seq (.w4 203020018161492330 193029821317844334 277781788347668110 119697987850145237) (.w4 215406506559703043 74944673443682138 296042593349471702 129270198472615042)) (.seq (.w4 331656367502986894 240741066940816998 62419526433703954 202598433068227506) (.w4 203159072121752946 357272454503534690 142218099091867911 22314376201571722))) (.seq (.seq (.w4 114491061616706614 223431253454030574 147707685666100862 3740446531457122) (.w4 23579729264582246 195704227708634526 18649295914074114 46803888828916862)) (.seq (.w4 50602611044582510 242427863510614686 192886609937766022 107320690763834294) (.seq (.w4 223431253454030574 147707685666100862 351919980317578894 328554147137127490) (.w4 283769446133736862 212684676473982 37515291677753346 36527264593680010))))) (.seq (.seq (.seq (.w4 38357165541891686 230886487622329475 269905397930986046 290841744296057829) (.w4 319130490566681222 240741290168489494 84092867897918478 249459102988569734)) (.seq (.w4 61715276371008566 147569456463422182 223431253334365550 357272454512446834) (.w4 122803342620985982 283798581935676494 192886923587552654 249459103034450750))) (.seq (.seq (.w4 121110791543268906 62559727074086254 338831703138312934 357272853935493218) (.w4 201331722633387087 198938566863689298 84520633796728690 273808372043291674)) (.seq (.w4 84093151334966198 249459102997088222 121110791543268906 62841210646236526) (.seq (.w4 338831703138312934 299457839602536546 253119162683303365 130119764701023318) (.w4 74381925216885434 61857044799097650 223986193289119450 210096788735072046))))))))
def a2 : List (Nat × Nat) := [(1548,1257824158270098301270646808733),(2356,4169401053258090815535),(2334,77077876446488870305505345),(789,153542988070080359041827004),(2362,129364397782687152273072273),(1545,4795201986595287231294782465103050529297186862),(666,39282428470491678391833453179491824628726462758958),(2145,8965456470705642571477734579871898),(1973,67704015299472491874361373),(512,35352892174912474094827086592200372005424232538158),(577,5172569098358986907855673782444062),(1742,631421963849645851433786515521),(2336,316946806270168541665312505870),(1917,25512777653273119035113035074569140613482766317227627877843078),(1811,23295180266649905313911782699158175085575272792078),(2127,42041379096919294271100081579831697423),(1492,37461208153861037165441119046665529807840323526124013605554031411594954810494757205666412827347787806)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249459103034447697 62138528424725870 203159072301844194 223431253401473122) (.w4 210096226064862578 349105754473568365 201049912440196182 234263921169733130)) (.seq (.w4 114493389269705534 61996760080910062 254103452987100070 314339063642393246) (.w4 193025968741748838 121111427310488942 94508868043085438 210096225951882030))) (.seq (.seq (.w4 24709129450626073 208224835848310090 119559380707252050 203157045012536122) (.w4 223431253334365550 357272454512446834 301919578617615826 93811695866546726)) (.seq (.w4 319694943888805494 240741290234550046 112803865101535250 249459102988568542) (.w4 254103444396903166 314339063642393246 193025968741748838 145180746172403054)))) (.seq (.seq (.seq (.w4 81279921850092870 121111427310491090 142328270469142142 260726357026867750) (.w4 112808443713359478 254109148113210162 314339063642393246 193025968741748838)) (.seq (.w4 145180746172403054 121111427310487814 201049560482518654 303363309023699263) (.w4 3025926880565078 332495707233134274 234404422495439422 94512707629291310))) (.seq (.seq (.w4 112803599030885990 62143213996543158 62841210646234850 61715276371008566) (.w4 147569456463422182 357272853868385646 38216226133058682 223431253297401886)) (.seq (.w4 245280598153694578 64248843196507929 234260416458725486 206119838077097526) (.seq (.w4 240741161430095390 114492397125175578 223431253454030574 62139292746061438) (.w4 61715276371003106 314339089412983550 147573596863533158 71462275174700398)))))) (.seq (.seq (.seq (.seq (.w4 299845052241224229 230883433856959514 111118382531548898 72692027365459950) (.w4 61857044799097990 328562569632745178 107319874869071522 120973687621486318)) (.seq (.w4 37084476495433830 245239310724956162 145176605670704190 121111427310487814) (.w4 193029821453768318 91412388776220302 267475941219962270 307585756102853818))) (.seq (.seq (.w4 138846725640094750 81280329819560762 240737360263980154 100841853077881870) (.w4 95638878133225198 147713586895849182 120969761926485646 202595310514939434)) (.seq (.w4 130227389108397470 38501777002405062 98589782681259506 99018587898447598) (.w4 240741066699507446 193025968741748838 196543925057817966 202595310514939434)))) (.seq (.seq (.seq (.w4 349525723893179806 138845072153323270 99018587766072246 123645230119978742) (.w4 350370321742760778 357265883329793222 61996759937914322 249459103034450662)) (.seq (.w4 317439604908297582 223431253401473122 81321424219737458 14288572372688569) (.w4 130255704421368670 2332912509984738 276341891646817350 94512372598118622))) (.seq (.seq (.w4 350369080507042054 103944322704150178 62420570133301314 61996759937915826) (.w4 62559727074091910 203159072233300710 202595310514939434 120974211554938978)) (.seq (.w4 115056622797655478 129102154921485434 82408214081643142 318703459329443874) (.seq (.w4 98171371103657158 74382934505496238 62701572869786354 328133180167620338) (.w4 234400844808395450 223985630479059878 351917837300471598 202881445357098634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 275220093757228098 314339072232589990 357272140898307514 120971484129070262) (.w4 317437908447858790 202595310514939434 246609822877164958 235389863884949330)) (.seq (.w4 81986559942790254 201331112566786954 66083776700713314 111963855515224366) (.w4 130817507680783222 51865555089951074 332355510793872006 130960246684459658))) (.seq (.seq (.w4 260018645284751694 122801857616880854 273805898328381062 114493118715463962) (.w4 104922196540458734 62138528187614974 61857044799096546 62701572869785306)) (.seq (.w4 123643881769731826 38354476896161166 317444308065527526 321665556530010810) (.w4 203159072121759274 223431103077617762 88983835928104306 246644567973889930)))) (.seq (.seq (.seq (.w4 235389863884818262 201327479021963618 49338512259451179 208505108118700718) (.w4 235246119946757018 102952623290781198 42300675594846610 30329197443620750)) (.seq (.w4 203020018267914310 103942991188923750 78604019930040046 61715276371003882) (.w4 62559727074091910 203159072233300710 120826825457209442 123357579035748114))) (.seq (.seq (.w4 131945404711374182 338829199242896938 296927098995807714 296888791920875853) (.w4 103942570320661110 319974292663504054 123639792691514110 357272128028740806)) (.seq (.w4 321665122669765438 147569456463416686 121111427310490990 234647454330328702) (.seq (.w4 112808911844347030 250697712555199438 283797160410416186 113372918395509738) (.w4 192886923470245298 80293303604675598 319125976667195118 240741066940815134)))))) (.seq (.seq (.seq (.seq (.w4 223431253410910310 193025968741223794 228033376290284958 8799552722897166) (.w4 199222975202397774 208230857452230154 99012265729264246 95638877959161590)) (.seq (.w4 115056665621759710 131521740632434406 357272128206738898 321665556530012990) (.w4 240739086719453150 223431253410910310 193025968741223794 128812862884226462))) (.seq (.seq (.w4 353330954368260114 131529029168339750 196547515375880158 328133103001472198) (.w4 314344527078827946 120974361998599290 193025968741748838 202595310514939294)) (.seq (.w4 101685719625402999 114499634153851510 223431253454030574 147707685666100862) (.w4 338831393900533390 129094020226688938 121111427310495402 124872213413172862)))) (.seq (.seq (.seq (.w4 310963279535744718 111678613915372150 324759663658607626 98589782502607590) (.w4 99018587723597534 240741066699507446 38354691644001642 107319874792138470)) (.seq (.w4 357265625541056490 114499973472914874 62419526664004414 202598433068227506) (.w4 83813677701467506 203160455126132126 287463774010117223 121111427310488942))) (.seq (.seq (.w4 273805898454865534 244286265980556654 135460551996155065 273804858984697626) (.w4 114497001587156754 83816714245842694 121818112614927338 103234008167943438)) (.seq (.w4 62559727074091910 115056622814962406 249459103024621482 203159072233294666) (.seq (.w4 202595310514939434 120974211554938978 196549929193375850 129135418157472543) (.w4 100285130681555742 244288245971619206 0 0))))))))
def a3 : List (Nat × Nat) := [(507,42374274404600175593046975623067197517),(2334,9408920464653044785217),(2489,9408920403080393629761),(595,9408920437715009904705),(793,77077876153739501363634241),(1735,268786869195035821066837117428358457345394363100572126633460952715691056144322633876490817611388806217739)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111677510177200925 317441760939022762 99018587772750730 240741066699507446) (.w4 115056622729762258 350367147971912826 62420351076211566 223431253521275826)) (.seq (.w4 203159072121755262 121110499414844830 332353328970894155 130966968307885506) (.w4 131097689857139926 350367147717233482 203020018453908678 202598433068229558))) (.seq (.seq (.w4 147713586951163246 273805898276742558 357272853944931694 331511188175033810) (.w4 223431253344456334 273815123917737330 328557664676549998 332353328970901223)) (.seq (.w4 321661725315376578 120970054054913578 121109112318529638 203160455243564046) (.w4 329081990920733342 284228018717393426 203020018184946990 38352080300479846)))) (.seq (.seq (.seq (.w4 273804897459053698 128253009678767470 214277148973926298 30754824169785158) (.w4 119282883578895378 85357327702501270 126171207713359978 194430268529377290)) (.seq (.w4 195422663508430238 328702967573976510 34552412796683502 195695484015805046) (.w4 147002864373140006 328839156771655050 50605248289907926 202873203302802638))) (.seq (.seq (.w4 273805898318943882 74382934496839962 61857044794771182 62701572869785306) (.w4 147711340863227634 121111427310491278 338831393900533374 196550805590445422)) (.seq (.w4 259002280850826362 112107114047277138 333481243405916834 124627261487778342) (.w4 3031708168814602 194148703112072462 296049967828503966 240737360390587834))))) (.seq (.seq (.seq (.seq (.w4 100840680362806406 62701572804118254 61857044799096562 147567764401489626) (.w4 135470735431503214 328555916482520278 273805898328385298 38357156961391982)) (.seq (.w4 223431253548016846 100602460124417394 48625947014274421 284228018575967794) (.w4 71517684827434 203020018241570238 273805898318943590 38361705331758446))) (.seq (.seq (.w4 350376094185751958 202595310514939434 209877849643754910 86737576509114198) (.w4 5563333487561158 315044743904566082 118016482208974594 67349079586185994)) (.seq (.w4 77900856315153290 254103427216508830 260295868113947294 321657447397657510) (.w4 240594819042583430 240741118366127650 62559727074084930 124627278699504358)))) (.seq (.seq (.seq (.w4 343758928195553246 120967567249447118 193025968741748838 165864169344312734) (.w4 162768010004337278 161219957759873710 159390426244125418 156997906120250986)) (.seq (.w4 155872040571441946 127020893980922690 174589744379138430 175431746769192706) (.w4 102532592672252954 178108692599086454 180074825550594050 224553983609610126))) (.seq (.seq (.w4 138137609411562022 280709040204878238 15974617654040862 211125560869330) (.w4 192741474482593854 67348143324337514 96763085751651462 152915969198723386)) (.seq (.w4 150809828903031014 148693711399620786 147991617389006966 135464774234607030) (.seq (.w4 203024566565151958 2466988448351246 198940443650757550 74387109431678474) (.w4 314339089412983550 240600900512712810 62419238717693542 223431253521275826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203159072121755262 338829199214579810 138136634611114047 290702333955739058) (.w4 296049967596380166 182612442554900542 198515821691606102 294637520495780630)) (.seq (.w4 70864768027399530 99016435945637954 147713586896635638 135470735431503970) (.w4 203024566565151958 2464076613747726 240600900512712810 203160455243566446))) (.seq (.seq (.w4 121111427310489046 165688829393446302 168115965845246586 170367692646584878) (.w4 201892834205176306 172056443724698050 173463749889823114 174589598258237790)) (.seq (.w4 175996930193297710 177967207786942722 179942484723044570 181626326653407430) (.w4 158686077398356134 148975770522948526 30756757068257078 183316705491882158)))) (.seq (.seq (.seq (.w4 201326993640460106 184725137034647594 186689736617823550 187536124350107058) (.w4 172200634386552454 147991617389006966 62983228042184986 96763085751650042)) (.seq (.w4 36531194608289518 61857044799102566 203159072301844186 161922249366376546) (.w4 135462622235925174 202595310514939434 126985341634946462 30751929414385822))) (.seq (.seq (.w4 316593182792426306 118855263561911642 111395725830987266 121815252021878134) (.w4 25972971022910490 1196777639445854 39620392553742338 284223573289272434)) (.seq (.w4 228496312720364518 184158725292885214 2473070215497834 72131766100236982) (.seq (.w4 100560588322570938 187960621735941258 188387253725105930 38361082501989782) (.w4 209212059802736262 273805898318815114 78604049859283474 77900843414521566)))))) (.seq (.seq (.seq (.seq (.w4 62841210646240486 62559727074091910 357272853979931366 321665556442060242) (.w4 343758928195554282 147707685741992142 338831393900533390 300519840206228850)) (.seq (.w4 54536208592339818 192741603089128346 54818851621770602 286334120386010011) (.w4 18650468397942814 192886609937763646 62420248003413006 62701572869790642))) (.seq (.seq (.w4 147711340863227634 202595310514939434 3733235281367138 51023539493871206) (.w4 274367752891697183 36527573907480650 147712350173462634 127826489361503598)) (.seq (.w4 30757680596190978 90707542699478922 75791241552922350 141514398632182078) (.w4 192180680608649166 286334120448951474 248614437496889218 146015850735019366)))) (.seq (.seq (.seq (.w4 284782309969696226 123507310074205830 136734241801840402 119700925703324298) (.w4 350370480671367910 203014817270926834 36521492224349546 51023539493871206)) (.seq (.w4 328561783497232234 202595310514939434 43848598992528798 54536346096574338) (.w4 47503358662220698 284786737945843170 254668460173501690 119697931799957294))) (.seq (.seq (.w4 192886609937766022 147567764332946150 123507885631540590 3730533757691818) (.w4 51023539493871206 328556131512421874 121111427310489450 73158426683709054)) (.seq (.w4 279302936640553425 147711340759556622 147569439354070570 351915204289176990) (.seq (.w4 193731382601393710 71418976478378 3735429741618690 342385015533280870) (.w4 238484018647475649 318322727675039350 0 0))))))))
def a4 : List (Nat × Nat) := [(2334,1148549851677040705),(2489,8855220868582468067393),(2355,8855220843843456442433),(1766,386139695272525109515144141986395823948852865674960925),(387,3529411641723159452656443867873309),(519,8855220825151624454193),(2432,314473342899462308911678611485),(2261,31855276541503689068374775058168407619188451791619952975947952181495435608366229634005466772337451019)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75791593804339549 204140893078230498 125610439900204406 32450752109938090) (.w4 350376094192308074 72699268773910150 319974292663503754 314339089412983550)) (.seq (.w4 343757515230747322 147569439258777806 351917781472449902 345415674496886698) (.w4 62419346200009414 202598433068227506 203159072121752946 70027240770310242))) (.seq (.seq (.w4 145181488985974363 196543924795148370 223431253527695422 331552678515510642) (.w4 73151167958689369 98168828709248197 294356290189338414 142356938298953518)) (.seq (.w4 273808758896265246 98589782493956378 61857044794771182 62701572869785306) (.w4 147711340863227634 120969761926485646 196543925051402154 223431253527695422)))) (.seq (.seq (.seq (.w4 331552678515510642 204984158286841465 285776470494877374 192886609937766022) (.w4 203160455243567206 28503444455925522 119699821592773578 77985996014546)) (.seq (.w4 125618471252072502 117586264053454530 351917776931195222 62420351297722474) (.w4 147567764221402034 145176734476209478 203160455243572474 318282174362232746))) (.seq (.seq (.w4 350376003998000334 223431253404749474 289894381962333554 84802855828262637) (.w4 74381749250624842 147707685785634542 197107308797956194 193029821448392734)) (.seq (.w4 142358828104881806 328556131492766550 343757313352476390 338831685933668558) (.seq (.w4 284219372803233155 38502434363875370 36527264660395654 118436796416073318) (.w4 125610521377416831 336292230604596862 145176717283108626 193029821446956282)))))) (.seq (.seq (.seq (.seq (.w4 343761342045296270 338831685933668558 75793048688238638 333059696634695330) (.w4 203160455243572430 223431253527695422 193770677415644530 119701406480800905)) (.seq (.w4 324621747880665430 71419044105714 204141065017435474 81989403294244610) (.w4 120971484129069398 314339098003180454 193025968741748838 142358827882456850))) (.seq (.seq (.w4 328556131492766550 343757313352476390 338831685933668558 125609271541931779) (.w4 204711518325899278 192889573536241326 203160455243564046 223431253527695422)) (.seq (.w4 331517494143421810 68471530502922287 251289914639719038 336724179972728486) (.w4 256081543251170846 75793792825498070 240741161240168250 74381925216880982)))) (.seq (.seq (.seq (.w4 62982708349701070 62559727074084602 107322151223501542 147707685785634542) (.w4 119562387042932366 343755634032709282 338831685933668558 136728890390646711)) (.seq (.w4 38502434152448682 142360288178021386 289852540231811986 146306736051135738) (.w4 84093151410331238 223431253454030574 104923489206081150 147713586896897790))) (.seq (.seq (.w4 193025968868103822 350376004044793770 291539191345620175 212447033385494126) (.w4 220050907988298074 197105272740843002 331792440816897490 126172693790926074)) (.seq (.w4 118440086183552010 36531194565039750 62419642404904550 202598433068227506) (.seq (.w4 62983228049788274 203159072301844218 351919980317582750 350369626141304746) (.w4 289887724883084354 337705536986752197 75227982246380754 355434758188370266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124204619603578322 202595310514939434 119562494612415902 351915625392318182) (.w4 193029821172225674 331508324388509326 48634842018916215 3025926889612170)) (.seq (.w4 121106144210134902 193029821275776414 331508324527314574 303369084755353646) (.w4 73123912121520174 132233562963650322 343761342030747090 338831685933668558))) (.seq (.seq (.w4 203160455243563094 228462916165632702 329540451924649590 287174847141052542) (.w4 2322922653814746 132226720869711958 273807779604924762 249459103019633546)) (.seq (.w4 62559727074091910 203159072233300710 202595310514939434 120974211554938978) (.w4 38360992361031594 251859473446446286 74951695690041374 321659564879578938)))) (.seq (.seq (.seq (.w4 74381981022755514 223431253454030574 95634814974629502 147713586895849182) (.w4 193025968868103822 136025069839616347 294356452576300698 62419294512547870)) (.seq (.w4 202598433068227506 61857044675104114 203159072301844186 331266753901438366) (.w4 130958812116360329 308999263959451434 50314620911167426 36527573907474778))) (.seq (.seq (.w4 84092867719274086 104921680969665182 351923682500478718 328558377634965418) (.w4 249459103027766198 120970054054913578 193025968741748838 350369625948104094)) (.seq (.w4 289852540510995522 283095453078430919 131382441925478606 132224405790598358) (.seq (.w4 273805898328381062 62983228015446298 196550642346690298 107322151324686442) (.w4 223431253454030574 203159072121755262 121114949043294306 331508324525870406)))))) (.seq (.seq (.seq (.seq (.w4 331755440781593958 277749880835081622 202875084679612522 84099005185201802) (.w4 321665556442064658 343758928195554282 147707685741992142 338831393900533390)) (.seq (.w4 38361658009259378 65417856188622030 238622501091740085 136594170007593850) (.w4 137149664112480022 62982708541726310 61996759937910522 61715276371008566))) (.seq (.seq (.w4 199223597880380854 119563151648171362 328554911513253994 262267752070064042) (.w4 62701572866119178 331229293242287858 232719176067909598 321657799587202874)) (.seq (.w4 84101341837599462 223431253454030574 147707685666100862 338831393900533390) (.w4 313606313443003750 262274434981500610 119706972918582590 65097743648627158)))) (.seq (.seq (.seq (.w4 240741066830321286 74382329093751822 328558377634965266 249459103027766198) (.w4 120970054054913578 193025968741748838 350369625948104094 289852540510995522)) (.seq (.w4 83219044796277958 84515282210850630 331796100015266142 132230388696950010) (.w4 203020018208808222 84093151365760014 62983228032355210 62701572869785338))) (.seq (.seq (.w4 351921436466808562 328558377634965418 249459103027766198 120970054054913578) (.w4 193025968741748838 350369625948104094 289852540510995522 31740316258247878)) (.seq (.w4 208223348722732718 65098761620625630 118432591758302494 321659212840510662) (.seq (.w4 74381925190146746 343758928195553514 120967567249447118 314339072232589990) (.w4 147573596863533158 350376004044789102 223990067189817391 331263790470731526))))))))
def a5 : List (Nat × Nat) := [(2489,1080959573382766657),(2454,258645839511058101014689749797595112521756),(519,42040628610621223992391581816049614876),(2261,628911926266678320680757846045),(2463,314465182650179910163474030606),(2355,1080925488522305601),(2525,4868134869994024796407542990471184),(2511,594267740787984849146426392593),(598,42208120786270913620489055671232479260),(2195,338265654680763389147434699179867146212086202035961886),(1863,628933993110854314855349346334),(2059,1080907346446131263),(2353,223810215637335966506198470393174943505517164256245608145468047390)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 314339072232596677 145743382392906951 121111427310493398 331517180737689214) (.w4 80579063690928174 34799804053391610 346152371726124494 66781864642151098)) (.seq (.w4 84513723161315570 331792780014981074 203020018194785110 112803152313648142) (.w4 331508324310918930 328555061959532590 80300845399870738 316036933059938646))) (.seq (.seq (.w4 319124164017064702 74381757678688566 62419238711927594 196550594869926834) (.w4 147711340863234998 121111427310491278 338831393900533374 204994293405814126)) (.seq (.w4 34551055538921442 321661725315367890 120970054054913578 121109112318529638) (.w4 203160455243564046 80574138438419915 24562877426634486 52151758788037962)))) (.seq (.seq (.seq (.w4 142782504957969186 351917532111507166 238769994788703558 2466499092352090) (.w4 80300845399875174 316036933059938646 319124164017064702 74381757678688566)) (.seq (.w4 62419238711927594 196550594869926834 147711340863234998 121111427310491278) (.w4 338831393900533374 14151012370320750 318279421320433746 121111427310486366))) (.seq (.seq (.w4 328562406446798462 273804859027170510 288548628048844142 58907540196623718) (.w4 141093680777467910 325036950994358234 197105165493019414 316739825836820290)) (.seq (.w4 273810979274558758 70863891854074806 249459103002593346 121110791543268906) (.seq (.w4 61996759912484206 338831703138312934 357272853935493218 331508324505556434) (.w4 68655402327023662 129691131279254093 36527573907476442 62419294512553574)))))) (.seq (.seq (.seq (.seq (.w4 202598433068227506 61857044675104114 203159072301844186 351919980317582750) (.w4 350376004044793770 48176836372792386 18789672363163658 43848624912139622)) (.seq (.w4 212903730681534 202874625181164774 321661416068290186 120970054054913578) (.w4 121109112318529638 203160455243564046 24142735183742299 74951695601050838))) (.seq (.seq (.w4 68618955218816642 273805898328381062 249459102995515674 121110791543268906) (.w4 61715276371004782 338831703138312934 357272853935493218 331508324525876346)) (.seq (.w4 346433235759112238 70517227458606 24708919204056706 48206440202698818) (.w4 99018587762925158 240741066699507446 289858884201686802 98596727424092902)))) (.seq (.seq (.seq (.w4 223431253454030574 147707685666100862 338831393900533390 129693317349941839) (.w4 24708919242854346 124906056368989998 68612521600683994 62420084806983270)) (.seq (.w4 62701572869790642 147711340863227634 121111427310491278 338831393900533374) (.w4 328562569667743086 131486093675004994 343753409227588954 338831685933668558))) (.seq (.seq (.w4 331517180605179666 328983908916895790 2322922622748006 147714334275469398) (.w4 351920289597562470 336126347171267650 328693741984351878 50314822645130370)) (.seq (.w4 202601954801033310 118713396740924755 128851250389657466 117451363237173522) (.seq (.w4 62419294512551274 61857044675107762 147567764401489626 91411419012992326) (.w4 124203412934166430 223431253343675526 331794627035073906 36527574046279062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 202879289429270118 350372160174752834 121105934006524179 77765903331986798) (.w4 123364338199267934 131385164967650086 27234501701994658 128853977419940306)) (.seq (.w4 244818876428127910 24562684100421498 240740370901837138 90707877555669274) (.w4 61857044623198174 328558377744664282 249459103027766198 119560999768624494))) (.seq (.seq (.w4 91411419012997166 124203412934166430 223431253343675526 331794627035073906) (.w4 36527574046279062 202879289429270118 350372160174752834 201049646271994131)) (.seq (.w4 212305046139116490 84519753141919598 130958653213838794 77901401781111066) (.w4 357271707057981182 321665556442060242 343758928195554282 147707685741992142)))) (.seq (.seq (.seq (.w4 119560192492769378 50323777536337638 273805898328385298 38357156961391982) (.w4 212414946957796486 119703360930123022 118440503032485998 218075158505793398)) (.seq (.w4 62983228015446298 219913228622431994 62420351297725562 202598433068227506) (.w4 338830006626225518 120409766884478322 203024566565151958 203160455243564046))) (.seq (.seq (.w4 331517193342752390 68620218104613478 358115015365273463 223990067371384494) (.w4 95914868282693382 196549495355410150 107322151324686442 147707685785634542)) (.seq (.w4 93664472956342370 355436325800576926 203024566565151958 203160455243564046) (.seq (.w4 331517193342752390 202595310514939434 276380134359115166 270853473303465769) (.w4 71766804211310 336155569198933334 320674020166280546 65099521725503346)))))) (.seq (.seq (.seq (.seq (.w4 93671645678865874 50323777778817298 240741290168620678 112803663414756366) (.w4 249459103031430094 121110791543268906 147569456463416686 357272854071285102)) (.seq (.w4 38361658009265274 289886135706395854 288445470585718813 334604905561399170) (.w4 202873169230103930 36527264593548938 351920289597562470 331508324525877162))) (.seq (.seq (.w4 343760160916178846 338831685933668558 353428189390640594 137155337571607174) (.w4 68618371181511746 219913017987638478 84100465623114874 343758928195554282)) (.seq (.w4 120967567249447118 193025968741748838 201331102972487070 349072396713269386) (.seq (.w4 210198609570367794 123499961692522762 105767866889211302 351037009179773286) (.w4 62420248027145306 62701572869790642 147711340863227634 121111427310491278))))) (.seq (.seq (.seq (.w4 338831393900533374 351110847329013102 145736197090250369 240739829913030618) (.w4 84661839244102790 84101552249834430 351077277590030618 104923489392858698)) (.seq (.w4 207383043554215678 95918781127665194 147713586896111334 193025968868103822) (.w4 106618531547811186 330947826966373499 129693381562664762 70869681574454522))) (.seq (.seq (.w4 118575085921044546 349106175417060678 82831968542854498 123507859921639198) (.w4 328558953164508294 62138528322229782 62559727074084578 270008266876980406)) (.seq (.w4 357268112210332006 314339098003180454 249459103004166486 203159072233300918) (.seq (.w4 202595310514939434 120974211554938978 130112776796021951 121111427310489546) (.w4 326342270 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2353,21595841651944773122661565375274827865086530078746730057220126),(572,153542914269576218663018637),(2526,314470019423459604647676854284),(552,585351805024528030210998790294890750394506),(1396,131946697564225),(1918,44032532067416588407802285690091820740441883820191),(588,27321061103632609751079796754825486633626991498314490416717981),(2494,68008534492958841432023105),(2480,5152301544642483460340200608735297),(2334,84747736965589582246557912886127485087),(2351,4665387540145542339001524559650881),(2489,42207532586484958804682854024155340865)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 289683629117744869 129699768340381710 38220392169022654 238771802738337510) (.w4 200768098269078650 317439291427067654 112809452809689786 62138528235719770)) (.seq (.w4 62559727074084578 196543130234985978 62841210646243242 62419577982362342) (.w4 120974361998597042 193025968741748838 202595310514939294 50742291222079226))) (.seq (.seq (.w4 285769082889118942 129693574927158882 202883782095471826 343757201740076682) (.w4 338831685933668558 350407361597742694 142782629685169793 92116369150650086)) (.seq (.w4 254667906354580834 119281101129713466 114915691965647594 349246956006876058) (.w4 351080318561621806 273808011342061050 112803663236111034 111255993244257298)))) (.seq (.seq (.seq (.w4 95638878133225198 104927741168387806 321665122504083198 203159072121759274) (.w4 223431103077617762 357265883212483954 351108497832218022 305340089253039581)) (.seq (.w4 14575996065615642 321663885605283062 74381925190146746 343758928195553514) (.w4 120967567249447118 193025968741748838 351073313387521438 124062082716051139))) (.seq (.seq (.w4 130678716079344254 240741290274524758 80293007062927702 223431253454030574) (.w4 147707685666100862 338831393900533390 35089512694353194 351923343346696214)) (.seq (.w4 280708365875583155 23855513236341510 215539478449160198 71277157614406) (.seq (.w4 257339264377357118 222436053584126926 118293391710159650 141662931429163518) (.w4 137154753550030426 268601179548228226 249608752666449482 65093689036838802)))))) (.seq (.seq (.seq (.seq (.w4 192886923470245138 112803663383961190 104923192834459714 62138528187614974) (.w4 61857044799096546 123500833553975002 119560115050850218 80301451123035534)) (.seq (.w4 343761131687970542 147707685741992142 193025968868103822 25167480036199794) (.w4 276200625978808737 114915043411960954 353325314148502950 238904886785806138))) (.seq (.seq (.w4 64671094545515210 62420570133302290 61996759937915826 260295893884537598) (.w4 314339098003180454 147707685873460150 338831393900533390 357268296908216526)) (.seq (.w4 38213954299565522 305305451680048870 200769713099178410 136026289435517442) (.w4 321666183435458426 249459103019633682 121110791543268906 62841210646236526)))) (.seq (.seq (.seq (.w4 338831703138312934 196550805442465890 122100485055515946 350401619331032771) (.w4 303219251522240845 74946322508874606 85226524339146030 2614335973172278)) (.seq (.w4 349109319309135674 314346867839934054 62419346054126266 202598433068227506) (.w4 203159072121752946 351924429946032226 119560115050850218 73117112329152250))) (.seq (.seq (.w4 305334338341765526 116188788996253498 62420248054665018 62701572869790642) (.w4 147711340863227634 121111427310491278 338831393900533374 118577332193922414)) (.seq (.w4 276164708462044922 114915043563611850 114499634400921946 223431253454030574) (.seq (.w4 95916289951340158 147713586896111334 193025968868103822 118577331975694250) (.w4 147704962856429251 335489187832077926 118712507434995313 142218850825740774))))))) (.seq (.seq (.seq (.seq (.seq (.w4 349110053788525886 202595310514939434 58766277726807454 296049980458861670) (.w4 192746181678793906 193029821140637034 55811142835869326 46522413852198110)) (.seq (.w4 214273167470953574 130115705696099962 118714358567996706 253118973713523786) (.w4 2613880721574234 192746185981890346 84097996088874346 343758928195553346))) (.seq (.seq (.w4 120967567249447118 193025968741748838 351073313460135326 55811142658664130) (.w4 46522413852198110 214273167470953574 192746185981894266 343755823100269930)) (.seq (.w4 147569439258777806 273804863164851614 245067882382693742 273952425486909598) (.w4 15974338458230082 6544531611387018 211125869674526 296051767419143538)))) (.seq (.seq (.seq (.w4 286049217991611722 305333762734362106 202876712339449514 351073283246331242) (.w4 116188789210687170 103940633404967258 99018587898447598 240741066699507446)) (.seq (.w4 338830006808809574 202595310514933102 203160455243563082 496303068190039) (.w4 284229143853864930 118290131871668934 36527264660395654 121248964797341286))) (.seq (.seq (.w4 249459103024620558 62559727074091910 203159072233300710 338831393900537386) (.w4 202595310514933102 249601524044568547 20336582211207218 49047571182322802)) (.seq (.w4 202882124192613794 62419346009822566 202598433068227506 147567764221398386) (.seq (.w4 273804863162623390 283772422552229230 288160009600697642 342767443731087678) (.w4 124905463747909602 192886923565672294 2613636102950186 121256000196910694)))))) (.seq (.seq (.seq (.seq (.w4 62420248097924110 357264684836133810 62701572869789138 147711340863227634) (.w4 193025968872691342 121111427103008158 63269293428545150 320680226509232198)) (.seq (.w4 122656382874887154 192746181766617882 112809452809692086 68054188507466842) (.w4 61715276347016970 62559727074091910 203159072233300710 202595310514939434))) (.seq (.seq (.w4 120974211554938978 20337583075008519 49047571182323250 42300418050557346) (.w4 93667363677209822 14285286828608962 192886923470242670 123648597643822094)) (.seq (.w4 335456159356232794 192186951099164354 116186409524988810 319972678030395738) (.w4 314339089412983550 343757515230747322 120974211554938978 288166190125750478)))) (.seq (.seq (.seq (.w4 69597379090225123 129550947748612022 4584733816193938 68046603541611474) (.w4 319968563176605634 314339089412983550 120968374652181178 203160455243563094)) (.seq (.w4 121111427310489098 283764038775547294 39619022723425458 14709144149885998) (.w4 354873556197516978 324755454762620898 192746185981891926 327436643773781354))) (.seq (.seq (.w4 196550805341146342 319974292663503754 314339089412983550 147573747135748794) (.w4 121111427103008158 193029821140637310 356463527610750606 75235017608596341)) (.seq (.w4 335458680609901346 349102958630338634 357264684836136026 249459103024616914) (.seq (.w4 62559727074091910 203159072233300710 338831393900537386 202595310514933102) (.w4 75234759684040595 249459103024614178 346462425458877318 0))))))))
def a7 : List (Nat × Nat) := [(2494,6457139635950354800705),(1580,2454411746288599513814190394892320),(2489,3579024177005775396881),(2480,6457076567413629755457),(2383,4685828821428348608557),(1950,25921832377516799369903298238021320729),(598,67706302974970154738884673),(2032,25922521979443323526697712444565045273),(2532,52896371105144466135588909),(2461,226681109826416798039000550066869900994433780869356457558788399121)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 240741066963879665 223431253410910310 193025968741223794 283209584191415710) (.w4 346294393590450490 61856524929140454 103944627506317018 99018587898447598)) (.seq (.w4 240741066699507446 147573747187388518 223424454604035438 200737411796241778) (.w4 83147042907298658 200769876263771313 234541788379913359 346287727811434066))) (.seq (.seq (.w4 5277799803854338 345162768300179470 119697979110268814 351636765855253726) (.w4 129135967805843070 3027030675367542 116188789210680786 273810665741945178)) (.seq (.w4 108722881692902326 63409851391740878 62983228010334366 61857044799096570) (.w4 62701572869785306 147711340863227634 121111427310491278 338831393900533374)))) (.seq (.seq (.seq (.w4 196550805377715566 284186745298298618 194147371830936682 191897345680934538) (.w4 289716780771906890 333336756245693790 203020018177482682 240741290159183206)) (.seq (.w4 121111427310489702 120974211512604286 203160455243564046 43418681356396306) (.w4 124484909384369031 202595310514939434 296016983393248670 117596357327127970))) (.seq (.seq (.w4 118718941526564294 124062232799545898 72698259499584990 249459102997088046) (.w4 121110791543268906 338830006626225518 2604968864720658 352909416120657794)) (.seq (.w4 118582048060410202 203160455243568594 203158097356691711 202595310514939434) (.seq (.w4 268216466687731102 309129899662189261 339389327232402714 326162752138579466) (.w4 120970062557548154 202595310514939434 351915204314080670 43418681352592838)))))) (.seq (.seq (.seq (.seq (.w4 273814947664963458 84242156600366446 196543521325131458 212902720411902) (.w4 202874638091880054 193029821172223342 83362135980971662 243972183667576118)) (.seq (.w4 6967345546593910 633333772650126 47078122226515978 339397114247054642) (.w4 94087316696532446 249605157718396262 85220408297064478 31747163658585914))) (.seq (.seq (.w4 38220998029149394 349103113072610702 203020018259273466 84100465695069546) (.w4 249459103002593346 121110791543268906 147569456463416686 357272854071285102)) (.seq (.w4 351108467834164690 280701854702306249 28219479420118442 241157369318412114) (.w4 138135981789094810 74381981170601562 223431253454030574 147707685666100862)))) (.seq (.seq (.seq (.w4 338831393900533390 118582237041593706 271522012011112186 137993221196546550) (.w4 222160973921455406 34692003506094546 211129897779834 47217438081220622)) (.seq (.w4 46796651588420910 202882124192220334 193029821317846666 122093389985945230) (.w4 317962612642481214 124627261518846586 333768104171998810 43418956166399346))) (.seq (.seq (.w4 70863543961724222 343758928195553346 120967567249447118 314339089412983550) (.w4 357266617778770022 193029821140641530 126981841230173838 133777762483111682)) (.seq (.w4 230602027650581786 313781460884455430 36527569469252302 77900083205441722) (.seq (.w4 62841210646240486 147707685852881638 2607288142073954 343755118537018766) (.w4 350376317507147982 273805331231741566 333449332852725102 281123143842071710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 299561030350605726 191761865463766914 240737360273548558 62420153534710798) (.w4 61857044799101874 147567764401489626 121111427310488942 2614546624616062)) (.seq (.w4 122095971113311846 53137054116125083 54817258418808166 20202617789416774) (.w4 23855006715683542 303084106122462454 204852187082858466 138134766107957658))) (.seq (.seq (.w4 202877339441374930 36531065706583690 343758928195554486 120967567249447118) (.w4 314339072232589990 351918593221267558 268181282097407914 273804863163410170)) (.seq (.w4 30224541897135470 333768202886915973 202874010738173646 118572448620940658) (.w4 193029821140634946 108263235305543310 124908027856881522 349634143938875354)))) (.seq (.seq (.seq (.w4 88596896018959554 16118726772066182 336011425742652262 201332336631155298) (.w4 91557014189187994 230609045638155838 351893114260770 46795891542396206)) (.seq (.w4 34411559338582714 122652727558734406 291959922016329602 349531634813575498) (.w4 192886923297751690 72692027503747902 62420570110757906 62138528210164658))) (.seq (.seq (.w4 61857044799096546 62983228179547866 343761131748394746 338830006626225518) (.w4 351920272350714062 351073283395364778 193029821140634946 350367143457920654)) (.seq (.w4 204708932547052862 222158000810853210 74451153262822 287178497880954678) (.seq (.w4 138143424965973578 349663786631897602 139263548199865538 122799714400543918) (.w4 38220920453530458 192886923470245262 114492955502912318 61715276514264814)))))) (.seq (.seq (.seq (.seq (.w4 260295876704144038 314339098003180454 147707685873460150 121111427305902178) (.w4 122945099180611198 2607288141288914 47258811680366182 138700301708368429)) (.seq (.w4 335452053485456854 62420248244463418 62701572869790642 147711340863227634) (.w4 121111427310491278 338831393900533374 119421757124054382 142225224551016251))) (.seq (.seq (.w4 103944322556176082 95920211201821878 99018587723859686 240741066699507446) (.w4 223431253410910310 193025968741223794 357265883136468382 327401284382561746)) (.seq (.w4 145735965154938086 64671094371586010 74381753379130250 99018587898447598) (.w4 240741066699507446 223431253410910310 193025968741223794 196550805375362462)))) (.seq (.seq (.seq (.w4 346429271468510506 116188789209245478 319974292663503754 314339089412983550) (.w4 343757515230747322 147569439258777806 357265806029952366 354915475166402002)) (.seq (.w4 775480022999597 22166848243302406 32448278512870958 3731100383511178) (.w4 350648373838289642 202591693988374330 338831389580791154 351920289597562470))) (.seq (.seq (.w4 85790302113081082 130116148377361434 81986985175355438 343758928195553298) (.w4 120967567249447118 314339063642393246 147573596863533158 353367362867107182)) (.seq (.w4 124908307189272017 2332998345989895 353325010316500742 62420248023998054) (.seq (.w4 61857044799101874 62701572869785306 147711340863227634 121111427310491278) (.w4 338831393900533374 353362647142698350 2322626254414997 15029617684578390))))))))
def a8 : List (Nat × Nat) := [(2461,5192923324202650156005849358245905),(590,656134857416280888249787288861887440216200),(1827,2954968715625667865394929398090991667486219362475653070982),(225,4685909887321958260795),(1905,136894499889217),(2494,788217351266476097),(1638,5530929215038739699709966455280108272760602640),(2484,84747493576674338426508299377818460294),(335,48059265797574053528444956),(2510,5152125733277151641737675378360348),(106,316941969423115381686428377094)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15034466636857769 126174961507574953 98312349125247402 104922806294748774) (.w4 357271707057981182 107320892776320422 343761131687970542 147707685741992142)) (.seq (.w4 193025968868103822 303396006719327602 135464017991115945 223431253333182854) (.w4 273815123917737330 329578011467126126 130650529287966473 284192702220540998))) (.seq (.seq (.w4 493803182563886 121110800194936778 273805898318943590 3738939945325934) (.w4 279435608174429082 38219486197393370 72693414808987450 223431253454030574)) (.seq (.w4 95634814974629502 147713586895849182 193025968868103822 196543654474884882) (.w4 124880120459365674 119699851761222058 92256651544566598 349668863387045658)))) (.seq (.seq (.seq (.w4 317443221462256834 114492397160958234 62138528361416430 61857044799096546) (.w4 203159072301844186 343755007012048994 338831685933668558 353367362867111850)) (.seq (.w4 199217370178724769 279859800612086458 105774747636665430 124482422296218174) (.w4 273805241125375430 254104853192841914 260295868113947294 314339098003180454))) (.seq (.seq (.w4 122937965239935926 357268112218859322 38213228450096014 343758928195554034) (.w4 147707690036959438 338831393900533390 107699821565381998 14992195700984766)) (.seq (.w4 106330181178297066 104927741343237870 321665122504083198 203159072121759274) (.seq (.w4 223431103077617762 114915911084739954 38213954305332690 128987924760265131) (.w4 279575727327484354 254667785961675446 62420394024176574 61715276355148722)))))) (.seq (.seq (.seq (.seq (.w4 62983228179548326 343761131748394746 147569456463416686 121111427305903470) (.w4 114922873152542334 232678190367446482 246934572751981714 208792596120802826)) (.seq (.w4 108723152394980354 249459103021729858 77900083205441722 260295876704144038) (.w4 314339098003180454 147707685873460150 338831393900533390 123503328750016718))) (.seq (.seq (.w4 196543409655975334 30054893950969770 28641313893843150 268604606962663846) (.w4 34417220292777554 133630273116111066 301249300416495618 135463773495952254)) (.seq (.w4 273810670027476562 61715276380965906 314339098003180454 353325139061188370) (.w4 249459103002600374 121110791543268906 338836217148804462 114918359207186534)))) (.seq (.seq (.seq (.w4 38213954305332690 129022533425237266 117453725579155873 206117162216001238) (.w4 72697048210546130 95634815094163182 62983227994605278 147567764401489658)) (.seq (.w4 37085378484185002 122091087762624022 135469025919567126 192886609784284922) (.w4 351920289597562470 338829199242896938 57351790515951230 123366787642491510))) (.seq (.seq (.w4 232994212916432290 343893369212568750 135463773177971582 112809452809689786) (.w4 249459103021730834 61715276371008566 62841210646240486 120974361998598886)) (.seq (.w4 193025968741748838 202595310514939294 351075662738696106 233029822272448314) (.seq (.w4 303085261536175665 122801990546031486 105771994343086774 81987942945987038) (.w4 62983228179549202 215402477874513658 80300553583529310 223431253454030574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147566948177745534 193025973163075322 357268112218855054 129022533425235006) (.w4 126875763028201229 34411714121630666 28509836144608458 133630359039320434)) (.seq (.w4 85924370667215322 14992478958848390 192886609862394942 95638877973192294) (.w4 147713586895849182 120969761926485646 202595310514939434 357272853868258718))) (.seq (.seq (.w4 353325139187537362 85787269942314302 103944627725864746 99018587898447598) (.w4 240741066699507446 223431253410910310 193025968741223794 122945098965525918)) (.seq (.w4 98280898152437202 105774227725684086 249459103019633682 61715276371008566) (.w4 62841210646240486 120974361998598886 193025968741748838 202595310514939294)))) (.seq (.seq (.seq (.w4 232891356892309418 129130814154411473 202595310514939434 338271213114336670) (.w4 31456003323143730 202880431826337898 192886609861351050 202595310514939434)) (.seq (.w4 273805898276873630 279831811532985710 344035605925406410 133633473078168906) (.w4 123641390481090514 254109148113210502 314339063642393246 193025968741748838))) (.seq (.seq (.w4 121111427310488942 357265883339363966 351073283395358118 125436223951939386) (.w4 120971269458306854 202595310514939434 119707732148463006 239891127059031142)) (.seq (.w4 62983228265532646 61857044799096570 357265883316553434 238771862973779366) (.seq (.w4 62420471556804178 47228209970748338 343757515230747322 147569439258777806) (.w4 352656653286315374 254639294230242393 327429935045609862 249459103024621350)))))) (.seq (.seq (.seq (.seq (.w4 62559727074091910 203159072233300710 202595310514939434 120974211554938978) (.w4 352654402590943146 303360624971947781 353325401181979710 223431253334361406)) (.seq (.w4 147713587027053938 193025968868103822 146966564577290154 349531630603937490) (.w4 114499634203263626 95916290070873838 147713586896111334 3735541695975522))) (.seq (.seq (.w4 223431253548666734 268185624383524210 353362848853204582 303328409268984901) (.w4 353325108915929514 147713586951029822 357268004875081358 47221406957376978)) (.seq (.w4 338829199242896938 125865282800653950 145455740033377370 103936076233385786) (.seq (.w4 99018587898447598 240741066699507446 223431253410910310 193025968741223794) (.w4 196550805375362462 330103619755941318 121111427310489454 273809291479029374))))) (.seq (.seq (.seq (.w4 351077848951756142 116181795719710014 224690628044070682 351641932698816266) (.w4 273805958576275862 98589060948108214 223431253454030574 62983717676193406)) (.seq (.w4 357266617755961082 147713900697949650 118440936773981550 349666100856063294) (.w4 317441761154376110 343758928195554486 120967567249447118 314339072232589990))) (.seq (.seq (.w4 147573596863533158 351075662956926318 284193432564729150 283797160353268850) (.w4 18376565459328362 202874015037850494 147709880461104778 273804897414218766)) (.seq (.w4 124456138330019182 342352455308483034 349666140304507802 253119918577618398) (.seq (.w4 351636418135007662 114499634330799738 223431253454030574 95916289951340158) (.w4 147713586896111334 3980676503182 0 0))))))))
def a9 : List (Nat × Nat) := [(2187,42205585329070365285384348802210054158),(2326,9736710446342903178159077075443857),(916,7849918987118382660665210379149457),(335,716115776629121052),(2098,2914932376555504394269),(926,344405801846895725109763323967990592151556)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 357268004875079289 130429908621792722 286332084376117121 236378891809921946) (.w4 51027787148231314 104923115566600238 123507885656049406 130403275452386726)) (.seq (.w4 240741238772667858 314339089412983550 62420351259315082 343761131782609842) (.w4 338829194928527566 71818408431714 36521492233789342 193025973102510150))) (.seq (.seq (.w4 203015268093597326 30752177694020970 54539889195162778 50877171251353814) (.w4 14576498516761438 351633781049590970 121111427310488942 351917777177482878)) (.seq (.w4 196543654474878390 306740970412383686 284782309869028306 2464020593710726) (.w4 203160455126130278 192886923325281638 68472398073472779 2044608445089886)))) (.seq (.seq (.seq (.w4 18647740942976126 333205257389933830 141653448152908190 32440964012904494) (.w4 71767083519334 203020018151399326 74380877319443814 268179035830036242)) (.seq (.w4 47217502615440682 196543882080362086 99016169897535402 103944228018128630) (.w4 120974361931351790 193025968741748838 202595310514939294 242430487861831435))) (.seq (.seq (.w4 47228141394142986 357268112233276506 62701572795999110 62420248211687154) (.w4 147707685873458098 338831393900533390 351673981746092238 208787519346516829)) (.seq (.w4 40469065467891234 121957196287380894 79446192096534 284783473810276766) (.seq (.w4 138138193607589994 192886609937766022 100841728373883918 61715276371008566) (.w4 62841210646240486 118579518327301046 47217502615447290 130403275312275046)))))) (.seq (.seq (.seq (.seq (.w4 62701572795999110 114915932467693298 357268112439322322 314339072232589990) (.w4 120971484129070262 147572944028504166 121111427310490990 138672342767179390)) (.seq (.w4 327436497944518858 273815497435188858 319974292663503754 314339089412983550) (.w4 343757515230747322 147569439258777806 357265806029952366 114922799276856786))) (.seq (.seq (.w4 244679521916489774 121111427310488942 122945099168421502 351176660180866514) (.w4 350827126078376290 122937423825144833 30328931216952955 136023957459108738)) (.seq (.w4 13310376508198354 121111427310485606 122944935959664254 273804859006981586) (.w4 130931828025922926 106612627045295850 108727056591692878 104927741343237870)))) (.seq (.seq (.seq (.w4 321665122504083198 203159072121759274 223431103077617762 196550805451378034) (.w4 14294172254840570 343755007060020874 338831685933668558 349947949180757754)) (.seq (.w4 343751751576653314 338831685933668558 257339363223830935 353884820480790490) (.w4 223431253401206886 273815123917737330 268186023816009070 262274022741157727))) (.seq (.seq (.w4 120544470162673326 336720731072173910 353181163065379174 112803599061951498) (.w4 62420471356263442 61715276371008434 260295876704144038 314339098003180454)) (.seq (.w4 147707685873460150 338831393900533390 351075847420582094 196550805370899750) (.seq (.w4 85790290373945143 62426892538678602 62841210646240178 61715276371008566) (.w4 147569456463422182 116182548403918190 351073665647454122 202595310514939434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120690901387027870 28507718828759054 333903773607726934 358813879511615618) (.w4 349944707656918926 13303942533025546 138978379602133230 47220973167644302)) (.seq (.w4 106330490411492158 249459103034444778 62138528186566366 62983228179547874) (.w4 99018587965687546 240741066699507446 121111427310489702 120974211512604286))) (.seq (.seq (.w4 122945099180608874 118441310496691666 203160455243563078 301707320235033919) (.w4 131101005829312153 634755628474750 333065425951596906 203015268027794494)) (.seq (.w4 317443221388203370 203159072233300710 202595310514939434 120974211554938978) (.w4 351075662956930834 114922894634812735 42583258685709150 314340871801611514)))) (.seq (.seq (.seq (.w4 122945098967879778 71500578362834 36521492233789342 193025973102510150) (.w4 192886923460810382 47226440659046042 202595310514939434 350229274085533086)) (.seq (.w4 119699851947609738 284789778890827518 108723736408821194 61715276514264814) (.w4 260295876704144038 314339098003180454 147566948385104822 202595310514939294))) (.seq (.seq (.w4 196543654474878390 147714068201676230 295343819278720614 116189505329792318) (.w4 321664087494168066 343758928195554282 147566948253636814 119562494612415902)) (.seq (.w4 333629015979140262 193029821182189470 334156430422120078 312376254957950634) (.seq (.w4 121110800124551318 119560110606849386 147712350173462634 300414968778921326) (.w4 47226118221923222 351220407432946011 95920211201821714 95638877958637286)))))) (.seq (.seq (.seq (.seq (.w4 104927741168387806 321665122504083198 338830006601328170 122940378796595406) (.w4 284790809882201414 47217541297406990 114918359207190118 119708136803739138)) (.seq (.w4 351777691414667610 342347447544909610 295346310439445770 343755006876254314) (.w4 314343362959841486 36525881816977510 357268314155064934 208790189716248018))) (.seq (.seq (.w4 130114426003852290 273815295838457326 249459103029070106 62841210646240486) (.w4 120974361998598886 193025968741748838 202595310514939294 119417200157986214)) (.seq (.w4 295378801940302782 279865006146132609 138699610204087990 81986933808107122) (.seq (.w4 249459103031430278 121110791543268906 61715276371004782 338831703138312934) (.w4 122937965091950690 357265341969139006 200735857104459218 98589928740431558))))) (.seq (.seq (.seq (.w4 104927741343237870 321665122504083198 203159072121759274 223431103077617762) (.w4 122945099041541490 38218875256149458 295383444581589194 122936779810874001)) (.seq (.w4 124203451492895079 38212811633403454 200771040247749418 81983231571466030) (.w4 62420084811435142 61857044799101874 62983228179547866 343761131748394746))) (.seq (.seq (.w4 147569456463416686 121111427305903470 351075662956926590 110694047489426750) (.w4 321659178536345378 120971484129070058 193025968741748838 223431253343676330)) (.seq (.w4 202602328598973810 47780379488723147 120971393922303006 46796892101576019) (.seq (.w4 47930149513012486 240878063391804806 238762474077496590 295341620174982830) (.w4 266637821174943154 275093074 0 0))))))))
def a10 : List (Nat × Nat) := [(2494,87416476639297),(2492,27120120336225680072911604684269420692358149445626409270780038),(926,1228113899558690568631796228269),(2143,3948040124373575917597),(335,43435877212189),(2477,9445741867168879452225),(340,318524568396264125147116910632951179722763),(2098,50244862607255825343575443052550620986424874799105039563851640389676421950430943994928010728330406211837590924378974585166235521386771742731)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 192886923466186953 112802211685016502 62420471351151634 61857044799101874) (.w4 147567764401489626 196550805377715566 2604809662172750 124207033438641766)) (.seq (.w4 244682764409186022 202595310514939434 236623916686976414 85222993875241190) (.w4 273808372043943566 62419526442754998 202598433068227506 203159072121752946))) (.seq (.seq (.w4 196550242801750114 83428518001321722 44975997771253089 18226967218554190) (.w4 321664779159012722 120970054054913578 121109112318529638 273804863087772686)) (.seq (.w4 278424307800413550 85226395512409194 50880637284322378 64671094474081698) (.w4 249459103029069790 62841210646240486 147707685852881638 357268004875081358)))) (.seq (.seq (.seq (.w4 351073596927970726 121111427310486846 108124022675285406 208787815854049138) (.w4 299842535680018291 36525885985334990 2607335337952574 121111427310489226)) (.seq (.w4 273810966527681950 113902480265778542 43427885479300530 62420570337121978) (.w4 202598433068227506 203159072121752946 351924429946032226 260016543863383802))) (.seq (.seq (.w4 84663784835319202 122661863265078926 199221699472852850 206116371935204898) (.w4 350369767844288074 273812250517897290 108722830272439102 95638736225111222)) (.seq (.w4 104927741168387806 321665122504083198 203159072121759274 223431103077617762) (.seq (.w4 351075662812876146 91554092672067254 123504466909662850 129699574997622987) (.w4 295341031924505270 774118464228642 299568997762793990 321665710869129046)))))) (.seq (.seq (.seq (.seq (.w4 36528725062525758 62420570101712914 202598433068227506 147567764221398386) (.w4 196550805590451614 350366087106987326 193029821140635038 90009291668690574)) (.seq (.w4 91558276976937462 335458478768590694 130122453196669854 64671442209939658) (.w4 357265883081279198 350376618086043046 260299982697469742 314339098003180454))) (.seq (.seq (.w4 102253570019632054 199365366283568878 240737794174817822 223431253410910310) (.w4 147566948380513918 137122512205583726 136031817263686334 14014192797688506)) (.seq (.w4 321659698212570326 147711340863234878 202595310514939434 351917781472448610) (.w4 273804893300008874 266180421191406958 296464513551106566 142218610110572474)))) (.seq (.seq (.seq (.w4 123366778999083046 198940576930794914 295343948134948306 36528725069338250) (.w4 62420153530911878 202598433068227506 61715276394597746 95914516075711398)) (.seq (.w4 147713586896111334 123507885734962590 3596990196295594 348824064853745254) (.w4 126144988325816038 124914500547584702 14014192787595962 349947594069574870))) (.seq (.seq (.w4 350366087107125450 317443221388207798 203159072233300710 202595310514939434) (.w4 120974211554938978 348718310026979090 501615685083705 13731300625417634)) (.seq (.w4 351915204356146246 193029821141559034 32586928528629994 350796747774797543) (.seq (.w4 62420351097179154 95914481714928562 104927741168649958 321665122504083198) (.w4 203159072121759274 223431103077617762 268291547940719986 493455351022558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 336723282195712958 206113751921264754 100284937394919758 32591420990885370) (.w4 321661416077861098 111256156483290126 61715276371008566 62559727074091910)) (.seq (.w4 123507885710058214 122091212359542698 351077183297618022 249459103023045306) (.w4 121110791543268906 147569456463416686 348687837216839022 119706735676855762))) (.seq (.seq (.w4 38502382830686010 350938404176858754 62420084811435142 61857044799101874) (.w4 62983228179547866 343761131748394746 147569456463416686 121111427305903470)) (.seq (.w4 196543654474880638 108132286328407358 108722937727749078 62841210646240486) (.w4 338831393900536550 106617960297368998 270296351638887566 4864958852697346)))) (.seq (.seq (.seq (.w4 344455005008626358 2322587607312194 98589928754709574 77618659943057134) (.w4 62841210646235322 61715276371008566 120968374652183270 202595310514939434)) (.seq (.w4 351075662956930462 193029821141558966 311065453797250702 13725691244252094) (.w4 254109148113210502 314339063642393246 193025968741748838 121111427310488942))) (.seq (.seq (.w4 196550805578258046 260540695475586366 349954448642214690 62420518514658626) (.w4 61857044799101874 203159072301844186 343755007012048994 338831685933668558)) (.seq (.w4 196543654474878390 13767799312418110 240594677006018261 351221352289732730) (.seq (.w4 103945344664151794 249459103026842642 62138528186566366 62983228179547874) (.w4 99018587965687546 240741066699507446 223431253410910310 193025968741223794)))))) (.seq (.seq (.seq (.seq (.w4 196543654254814622 350974752481281342 348262867296652149 102249227828405994) (.w4 61715276371008566 100282656784584118 62420248243677098 62701572869790642)) (.seq (.w4 147711340863227634 120969761926485646 47228141465964110 338829199242896938) (.w4 311072231111857790 350932859476183998 249459103032878774 61715276371008566))) (.seq (.seq (.w4 147569456463422182 223431253334365550 357272454512446834 348713753060906450) (.w4 354735129463036141 235667542093405202 91553487944092994 131068979147378330)) (.seq (.w4 51020077654285286 199220767698132714 200768317196146210 104921771184694198) (.w4 43421284049946366 2607575699622442 352903042579107466 244675630469677958)))) (.seq (.seq (.seq (.w4 47228068223585510 61857044895176146 72694355444565722 147711606916581658) (.w4 223431253334364258 202602328598973810 83428346187685478 41737699800327429)) (.seq (.w4 289718305294845346 38211342812122482 193029821140632786 42161053697283726) (.w4 192741212259688334 283798642109094887 251286800534537566 202875827696768334))) (.seq (.seq (.w4 343761131635283594 147707685741992142 36525074185004446 43423715122683494) (.w4 165019784049756663 162486560797168270 161079254631256782 159532104330449662)) (.seq (.w4 157420131470480142 155731324558316334 154183246544442194 152775914609120118) (.seq (.w4 314764819539235754 150664963950842838 149398399569040406 183174387474175046) (.w4 183878057607762094 214699043604596550 67769741422171278 199983130))))))))
def a11 : List (Nat × Nat) := [(2414,316949526353276185379837681678),(476,149916247450677025093509265),(2478,67706191934207295991676959),(2489,76771475374350380942221329),(2477,140742790586433),(1674,25512912524854615437962911773167062986119627004720286762516508),(592,1026864150917685278),(1785,1307301557301951552432097542170),(637,38387896215211061159501850),(1525,454233393655677135735883051583027754360603324131052386079954609202816913078832384323165471672455549546874199554537871846901153806)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118717571306690517 187391968010509078 304773810923963566 46239478598014130) (.w4 122795006932092018 278457962212032526 111537197673420106 188945822824730034)) (.seq (.w4 192889397377307914 147849256425692738 108721683429791326 172897922206075814) (.w4 36531194466080270 268179310707418898 43423044963602742 91552856693087066))) (.seq (.seq (.w4 130956312491527834 31747073370298922 116186263544991406 196541343774477258) (.w4 61715276371011498 62419577971739782 273815497503873970 184301623143895954)) (.seq (.w4 83393067355149962 314339072232589990 193025968741748838 202595310514939434) (.w4 163893775644599710 157560551002149382 159530824428753370 161078885262496174)))) (.seq (.seq (.seq (.w4 162486208608014710 165019427565670726 166426755206418714 168115553528385778) (.w4 168397011327329006 131242288502476982 155024527477379226 72270717058451443)) (.seq (.w4 201893147737130994 173464226630537998 175997578732704594 179656856512172970) (.w4 183034672200487950 187116162444891238 50743078123282754 108724964900801954))) (.seq (.seq (.w4 147849256403800210 104921930157987422 62701572630316798 96763085751650034) (.w4 181203267945440182 2606764052519770 352903042579107466 201333333027522578)) (.seq (.w4 203019451397116818 40049142069136910 46239044757819618 223989903919219922) (.w4 62138528206755382 189368048160802530 351923279048676626 111537880576492606))))) (.seq (.seq (.seq (.seq (.w4 132223838947445290 106187876045622466 249459103032872374 348680673123702118) (.w4 351073691417257898 61857044799102406 203159072301844186 343761002719285346)) (.seq (.w4 223429432335345054 158367065499962738 161078859492692406 162486182838210918) (.w4 162908352355832114 165859858166387286 151649726918496498 323067519617795842))) (.seq (.seq (.w4 170367894418952878 172056817415033598 174590165193397038 177827221917209462) (.w4 181767978968749014 184864298204992578 186415945338786978 191759511780001330)) (.seq (.w4 188664339136455950 118717863332746502 358251140183563030 301116530229584366) (.w4 5981551598306594 172200634471487110 62701572636877630 96763085751650034)))) (.seq (.seq (.seq (.w4 150809828796081078 148693711399620786 147991617389006966 155030527606466322) (.w4 246362298532168766 130956312466758330 72701682481699370 176279848370768154)) (.seq (.w4 203019451391743498 95915143268604126 112101126826952422 31740317356330082) (.w4 116186263544991406 106187876252585550 357265883206854326 254109148113210502))) (.seq (.seq (.w4 314339063642393246 193025968741748838 121111427310488942 283764167751439998) (.w4 120965011598941022 170367893345244522 201893031773672110 172056641293193854)) (.seq (.w4 173463964638188118 174589791531766282 175997114876891618 177826650687607222) (.seq (.w4 179656186498060666 181767192990650698 183033783142912286 184863327543038198) (.w4 23860676073558550 130821231529365698 63126521104634038 152072635098402986))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251291349162070218 126601628077462802 118292025840044006 72277374163822534) (.w4 6826990146494830 121810480162865322 284084811544464498 149261793859935810)) (.seq (.w4 201470226581885058 62701572636872814 96763085751650034 351921844229972918) (.w4 155030527606459830 246362298532168766 131521976839510714 235668920720494158))) (.seq (.seq (.w4 132223839153622474 106189980687469762 357268112155813558 112802980317563550) (.w4 249459103004166162 176282060350885230 203019451391743498 95915143268604126)) (.seq (.w4 147713586896111334 343757205992969870 338831685933668558 131097084527151427) (.w4 124203378353178998 244676158663108398 202595310514939434 203160455243572638)))) (.seq (.seq (.seq (.w4 348680634349332218 141624565864666578 306182173490879834 65515369095824230) (.w4 294354649543026362 85220464281978990 118291265681954986 1337016962066210)) (.seq (.w4 130679244160962522 2050243624371310 194147389084213134 312792815342130578) (.w4 354315275128218026 333619545451734158 321661411782755390 72693414587996858))) (.seq (.seq (.w4 249459103029070166 121110791543268906 61715276371004782 314339098003180454) (.w4 351918593221267558 47228141388893606 196550543376714982 273812250399287210)) (.seq (.w4 34103839037003118 54405319516422822 263391822344422914 47506326397853870) (.w4 76925122314626 296050371292635706 41167323860504422 50736072870134750))))) (.seq (.seq (.seq (.seq (.w4 289717515020862890 36527264660395654 249459102995515674 61715276371004782) (.w4 120827637163827942 3599519863482130 47221398220250726 203022874550931494)) (.seq (.w4 350369806254282382 333625683053973550 196550805587430630 202595310514939434) (.w4 218921060072793502 33992203094655362 139823628862822830 90285849786911030))) (.seq (.seq (.w4 1762068627787042 40041428197773234 55804211841402486 266207753100529074) (.w4 335448359825645694 236377161061961514 321661411782756726 90707366463210510)) (.seq (.w4 120971484129070098 314339098003180454 351917776999354470 273804893215853990) (.w4 296464960303207790 125468465342912138 194012544128198374 145741853387597754)))) (.seq (.seq (.seq (.w4 121111427310494986 114915705053189758 20488207513233078 204289408617219026) (.w4 312483102143620858 280420014851296586 194017547978480362 145744383100786350)) (.seq (.w4 244672233338114086 268185924950756546 202883992421731750 107315653032746598) (.w4 223431253454030574 104923489206081150 147713586896897790 193025968868103822))) (.seq (.seq (.w4 119700934281963435 22167307634934826 136585812178305030 116328882308982470) (.w4 98589928489162374 260301597600844750 314339098003180454 273804893254394806)) (.seq (.w4 122941014659108830 203160455126129702 121108300569713386 292704974345149822) (.seq (.w4 273673063439475869 192886609937766022 223431253521276518 203159072121755262) (.w4 121110499414844830 200772685227401423 292707723076764150 0))))))))
def a12 : List (Nat × Nat) := [(508,1302343752331181462106744922123),(2538,5302231105),(2099,4686035988111524487199),(2079,277761297365827040897222050006799427381133046270013932883122958002594631143104088881763992341732682620939)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 295482800054018173 242428881461904302 107315343596789350 104927741343237870) (.w4 321665122504083198 343755676984610158 265652349517240526 357268297031552422)) (.seq (.w4 296467292529037414 313458583667152522 293931397893128198 130396983202743338) (.w4 192886609937635902 249459103029068814 62841210646240486 147566948364526310))) (.seq (.seq (.w4 296467271129432166 116320545669715594 121111427310489566 202599352118486430) (.w4 203160455126132650 249178049100685547 121248346475142606 268603567562761918)) (.seq (.w4 112804006981342982 111256061980773394 62138528361416430 61857044799096546) (.w4 62983228179547866 343761131748394746 147569456463416686 121111427305903470)))) (.seq (.seq (.seq (.w4 122940379016535422 268495493315365234 142223699572366249 136589432654734554) (.w4 208794722156617962 273808333635786294 98589928533461654 104927741343237870)) (.seq (.w4 321665122504083198 123641635311521134 343755676878047602 265652349517240526) (.w4 147714896992082982 239297963187705198 136590072754807582 283798603726127638))) (.seq (.seq (.w4 496410216301918 329824538141595014 145600158240941986 202876862623850730) (.w4 321661416068290186 81987942859872954 111255147145398290 95634815094163182)) (.seq (.w4 147713586895849182 118577224624445070 121111427310489566 202602517509383582) (.seq (.w4 255128236657771439 120542588896087665 9218853098036586 349244417718685482) (.w4 267616017128558002 199220286572009974 320680106241627658 64671094283903806)))))) (.seq (.seq (.seq (.seq (.w4 111255993270732766 62983228179549366 3598622393566970 102249404037668454) (.w4 147570603314448110 145737197622070638 223431253354808238 253546692338453874)) (.seq (.w4 193025973180241534 48485522027157134 351359800499175442 2612386187255410) (.w4 192886609937766022 306318890767680526 198943089276553970 32865280982715830))) (.seq (.seq (.w4 247913425819468038 61857044799097990 207101341072951002 242428679850498650) (.w4 102249404037668546 62983228173261498 33148126239065850 108723204006023134)) (.seq (.w4 147714484718864110 223426653449164430 265645705202705822 211986403590875050) (.w4 18370410581657986 112803598966134762 61857044799097066 118579118825604826)))) (.seq (.seq (.seq (.w4 145741406799727450 357270221073875886 62420394054460222 207101341072956338) (.w4 223431253521275482 104923493500917374 147713586896897790 193025968868103822)) (.seq (.w4 130113300734974855 98314105896902530 203016440649682294 81980701690631526) (.w4 61715276371003410 198936191699189862 122802402859484190 237360094342619650))) (.seq (.seq (.w4 62841210646242230 62420084811440870 115620350069775282 253542946842284078) (.w4 145599131668648038 121111427310492550 202602517509383582 142218064773554315)) (.seq (.w4 283798603643162034 351351159050274146 136585811951813110 122801024310517898) (.seq (.w4 237360094342619650 145737197765597930 202880826980893614 321661416068290186) (.w4 98589928489165630 62841210646236342 314339072232589990 118579118822588518))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62420196712062334 203159072233298866 147569439354070570 121108300569711982) (.w4 321663030933494823 114493342172914494 223431253454030574 147707685666100862)) (.seq (.w4 338831393900533390 238763474951635887 85083321721752298 130679008121653814) (.w4 112804006981346230 111256229484497938 223431253454030574 61715276394597746))) (.seq (.seq (.w4 314339098003180454 147573596863533158 202602517509379438 91980445385067942) (.w4 277049775389221842 199360731812403946 72700600319547106 98589928521140014)) (.seq (.w4 61715276371004598 314339098003180454 357270221051206738 240739086719454042) (.w4 202598433068224614 38213919928422498 312933552980430146 3598991515394430)))) (.seq (.seq (.seq (.w4 193029821140632790 301709686717224590 301674356187795541 121111427310494398) (.w4 253547216324466302 203160455243563082 239049923526041983 126034331476106134)) (.seq (.w4 95353894057480150 249459102988568918 121110791543268906 62841210621070702) (.w4 338831703138312934 281090327135588450 118712301281021162 57642251635466606))) (.seq (.seq (.w4 123365073694038422 351358808604740926 492974200260166 122661493572698130) (.w4 42152305882891574 296049967835971850 192746185981895038 112802211685012842)) (.seq (.w4 254109148113210162 314339063642393246 343755006969712742 357270221256333518) (.seq (.w4 282813149044086398 43558362478480802 203160455243563082 251260808535284774) (.w4 503230589373874 312938646861848798 321661416077725114 100841852856900282)))))) (.seq (.seq (.seq (.seq (.w4 343758928195554394 61857817769351374 338830011076380378 202602517509378146) (.w4 203160455243563110 349001524173276222 281123148137044965 240737669511055346)) (.seq (.w4 100841853077881870 95638878133225198 147713586895849182 120969761926485646) (.w4 338829199242896938 38216411026627966 130225933017875670 42580441378654774))) (.seq (.seq (.w4 62420518615324046 61857044799101874 147567764401489626 121111427310488942) (.w4 273804893432518270 253539914753709422 9360265158498711 230459821434273806)) (.seq (.w4 36527260374996614 273804863288312894 106330817013161070 343761131687970542) (.w4 147707685741992142 193025968868103822 50318111551491442 118579118782219182)))) (.seq (.seq (.seq (.w4 62420196712062334 343755823100271538 338830006677346510 333762701257018734) (.w4 273804863092752486 121112346302551406 49338798878466430 253539914567847282)) (.seq (.w4 203160455243563082 120129137989164847 118015807948004890 127867032711145218) (.w4 13862662045238898 92544177981030782 13018692309818342 42160423371079874))) (.seq (.seq (.w4 496818327060746 51027469484892034 146301075465379882 146159397173791970) (.w4 202882295941238206 36527264660395658 69883775856085522 62982669648856798)) (.seq (.w4 62701572869785338 147711340863227634 147569439354070570 118582236826510750) (.seq (.w4 3598991731393598 193029821140632790 280845354068547214 188523653296595327) (.w4 232627130 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1907,628950013407430382500971143245),(1812,17636096263393040253086),(1801,52781860364319),(235,5192920852253904950892214060965965),(2479,633901773379640554162259337247),(1995,508950193769914399),(2143,869238163959554079),(1774,843557617215109541063893081)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 186834670348735701 183597686581957798 180501367345845326 176842072385983470) (.w4 173886490638095238 171493876024283966 168960541102773862 165441987925971614)) (.seq (.w4 161360476206338630 157841940209799630 201330687422959998 206115431317968438) (.w4 224551634252403954 19492741303178502 351356931527739766 123367341503614434))) (.seq (.seq (.w4 301108266518511634 42160423371086822 496801146667274 296049967730598210) (.w4 312938646595773658 114915691986358246 203020018263198666 172198203434934154)) (.seq (.w4 198656241285931838 95638877934914238 104927741168387806 321665122504083198) (.w4 154464128816714090 151367813875699982 149678908178899702 147849256403800210)))) (.seq (.seq (.seq (.w4 38218545430468190 265645628018201630 240739086719454042 333762645296484454) (.w4 280846023887880294 357271320585900782 273804863288319846 223431253410911598)) (.seq (.w4 280887182707592562 312940454843720001 357271320585899374 273804863288319846) (.w4 223431253410911598 280851998335503730 251288381040398607 123360735731588142))) (.seq (.seq (.w4 153619347365104714 122802664985927470 202873169184498958 3592299942978366) (.w4 265645628018204262 249459103023048618 343757515230747322 193025968741226702)) (.seq (.w4 43561948577998238 261991494582246438 192886923282941238 203160455243567206) (.seq (.w4 216106156695395607 251295459259782582 37092323263710322 202873371052015618) (.w4 112802211685012838 254109148113210162 314339063642393246 343755006969712742)))))) (.seq (.seq (.seq (.seq (.w4 265652349517240526 273804893305644970 253539914753709422 143492604781035783) (.w4 9367715915992862 262023900940540902 122795011342143349 356145755817316414)) (.seq (.w4 261982849641284918 279860260236496698 192886923470244378 249459103029068814) (.w4 104927741168387806 321665122504083198 147567764221404714 202595310514939294))) (.seq (.seq (.w4 203160455243563110 123506352530326742 50880581456273199 312656991315496354) (.w4 493743041619850 91839751809211670 202883824996519706 108720824478144138)) (.seq (.w4 61715276514264814 62841210646240486 120974361998598886 223431103035281510) (.w4 3599708916223346 43564452611038822 280880611499908134 312940454843720001)))) (.seq (.seq (.seq (.w4 273808475128274734 123504883604591982 277886181541445895 283806042572260658) (.w4 120970054035907262 273804893432517994 301678543862437230 261986599376692927)) (.seq (.w4 46935963104380486 203020018412225842 193029821172225386 56549023370909326) (.w4 283977433070506045 114950893511708653 129834553087299041 224556108520853278))) (.seq (.seq (.w4 115196453992599042 286474922197192974 261986457390875018 122663040024905286) (.w4 337841824986759182 348962109482280842 192746185981886726 72693414587995498)) (.seq (.w4 343758928195554438 120967567249447118 314339063642393246 357266617778770022) (.seq (.w4 203160455243563110 123506352530326742 130683208403550471 303081928749944634) (.w4 72693414849618014 61715276371004598 265645628018205414 249459103023048618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223431253359270586 120974211512604286 2462977194134898 356136229559537074) (.w4 36529115652358246 202879289429270118 130683208403551815 308434776445226810)) (.seq (.w4 41737339036443326 202883957879407730 72693414778180966 223431253454030574) (.w4 95634814974629502 147713586895849182 43558362305078686 2462977194138662))) (.seq (.seq (.w4 203160455243563270 259030575089361471 107707934766206594 98308685505169794) (.w4 91839782016978418 112803315343760058 62420153521474578 61857044799101874)) (.seq (.w4 62983228179547866 343761131748394746 147569456463416686 121111427305903470) (.w4 280883025323302270 210335631896549089 76212156928952978 137152623143094670)))) (.seq (.seq (.seq (.w4 95358219095313874 249459103029069842 121110791543268906 61715276371004782) (.w4 147573596811895526 301678543708825514 2328097869598134 193029821146792006)) (.seq (.w4 249143445667387022 136026916509780366 116323508124356398 86063776836951826) (.w4 123358167648374062 494138378889218 312938646824493478 192886919273581202))) (.seq (.seq (.w4 95352150213204666 343758928195553298 120967567249447118 314339063642393246) (.w4 357266617778770022 253539914600087654 2328097875239294 193029821146792006)) (.seq (.w4 123787697635432078 200765650138244806 143062274891520486 108721928181455546) (.seq (.w4 95638736225110770 104927741168387806 321665122504083198 265646512681454958) (.w4 117453171456671846 92253494600340882 273805064917945962 308430361300768110)))))) (.seq (.seq (.seq (.seq (.w4 121111427310494078 95254998207636894 260154791377052801 123787698532454670) (.w4 500576405757714 125048073843451786 2472318593863274 123497427533103170)) (.seq (.w4 81980701735196294 343758928195553298 120967567249447118 314339063642393246) (.w4 357266617778770022 203160455243563110 9262696357889238 123364575665920877))) (.seq (.seq (.w4 496341760281842 122936053983419526 117032909165761894 255090191703542762) (.w4 62420196626730282 298022525910588338 147567764332938422 273805949682257262)) (.seq (.w4 71612326417774 9229208395261950 202595310514939434 260055431532717470) (.w4 48916604503926061 122796712310017882 147567764332946358 273804893150973294)))) (.seq (.seq (.seq (.w4 356985018121655662 253539751364333546 343762218324529122 202601954734053582) (.w4 120552626107360559 64249281434036074 13440853313129954 267616111808417070)) (.seq (.w4 143489804463580462 143345287603225782 72693414849618870 61857044669074522) (.w4 273804893409707738 357270221051206738 240739086719454042 223431253410910310))) (.seq (.seq (.w4 338831393900533374 43559418842385774 260047975709875238 137152670520905217) (.w4 329819994295018799 261842112170099826 36527260374869898 203160455243563110)) (.seq (.w4 360217603627490526 136702279843775702 360221576554684094 13440853504101590) (.seq (.w4 240742368055861510 249459102995515674 121110791543268906 61715276371004782) (.w4 147573596811895526 203160455243563110 301678543713797182 257924318))))))))
def a14 : List (Nat × Nat) := [(2143,43435877048351),(2499,526799644421432628462512964490022546260012),(2479,4686031484511896985612),(2017,636377653606114031176258224192),(816,77682819048218691323363392),(1091,338265654680763389147434714030611009501796246388703248),(1995,344397826458556892295325316689013260910608),(65,139093523144735),(1847,105558418497567),(2379,5040551046740483496739006046206788301679198224),(2559,563012081130512415),(1967,9482202983363791921183)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126003687987289789 13440853313789130 147149498854704711 338413940436438898) (.w4 297458227384751502 123787071484266054 72693414587999038 61857044669074450)) (.seq (.w4 62841210646234842 255095053506257638 102256688312028458 147711340802803438) (.w4 202598433068226190 120974211554938978 301678543713799538 33116945799643398))) (.seq (.seq (.w4 194158014836968866 255095053506254226 102256688312028458 147711340802803438) (.w4 202598433068226190 120974211554938978 9226042911427954 45499323644845278)) (.seq (.w4 194297197544801410 240735655119226438 249459102995515674 61715276371004782) (.w4 265646512681460454 193029821141559210 301678543713797182 276911009412612358)))) (.seq (.seq (.seq (.w4 121111427310491278 297278690370197118 303085038097206538 138982017370236306) (.w4 136875662148442954 317443221269188690 80294055045301262 62983228043758682)) (.seq (.w4 273804893409707770 357270221051206738 240739086719454042 120969761926484070) (.w4 260012791337780438 343757515351073890 338831685933668558 253539880240359330))) (.seq (.seq (.w4 284195167584987134 493794844673574 303079334407372806 334892354816254646) (.w4 60596566162866570 194298996898605054 301671087852166846 255094435063203030)) (.seq (.w4 192746181608407142 36528725065409462 102248003717111398 249459103034444890) (.seq (.w4 120967567268849194 314339063642393246 147573596863533158 202602517509379438) (.w4 15270088367578151 48906279665738062 120967567343034326 357268314155064934)))))) (.seq (.seq (.seq (.seq (.w4 286791439736577062 139263732691311157 95351140909262214 147707685785634542) (.w4 334748301534367842 132229070274895462 202595310514939434 299252292187792798)) (.seq (.w4 2326526046053774 202877077653234618 81980701735196006 120971484129069074) (.w4 61857044620183270 62559727074084570 334748619463926502 132229070274895462))) (.seq (.seq (.w4 202595310514939434 352979975873950 192886923545609522 146299232733659399) (.w4 2471077470997918 46795225650233606 267616519834247042 240741161310164618)) (.seq (.w4 114493342049960974 104927741343237870 321665122504083198 147567764221404714) (.w4 202595310514939294 273814999290020926 301709738209908078 242282199935159925)))) (.seq (.seq (.seq (.w4 129127781623601818 283798573615874058 192886923470250206 62419985959951034) (.w4 202598433068227506 147567764221398386 193029821449971102 129098774489011854)) (.seq (.w4 337985053501627878 239607066472678822 93246795971366322 101974096693632470) (.w4 321664736092428594 72698259569845054 62420570136709462 121111427310492594))) (.seq (.seq (.w4 338830006626225518 38216411026627966 193029821449964982 138811555340949134) (.w4 136730445052189362 216105413518494726 15136673818938642 15552766191796226)) (.seq (.w4 501615937266134 289709668162018914 202882295774121402 36527264660395658) (.seq (.w4 98589928564132502 104927741343237870 321665122504083198 118722287122455590) (.w4 45669545019116962 38221131110359318 147711340825485574 121111427310491278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 338831393900533374 107990045316287854 338266896628025746 131804431276513446) (.w4 122655351877996150 2329218838240530 192746181512072466 72699268628421306)) (.seq (.w4 65233988477716270 62420084779453458 62559727074089906 62841210646240486) (.w4 120974361998598886 193025968741748838 265645705298126238 38217965660743594))) (.seq (.seq (.w4 122797081434459574 353404955853858 192886923545609522 198517543877772719) (.w4 319692779053582870 125612110457671630 94930964429082414 114492856693760830)) (.seq (.w4 223431253454030574 77620416465147518 62701572629268190 203159072301844210) (.w4 357268004875085214 317583803001314342 132227227794606614 119981077625114174)))) (.seq (.seq (.seq (.w4 56928642832076054 119278786174846510 290842890949561758 2471077471004066) (.w4 37225415757466918 46796651545034770 203020018423635842 90706425968661862)) (.seq (.w4 69883775856084958 62982669648856798 62701572869785338 334751853729482482) (.w4 7538206737239342 357270221218317586 240739829967684670 223431253410910310))) (.seq (.seq (.w4 193025968741223794 301672101334951326 321805241591571335 226949419970793090) (.w4 72693414778183270 343758928195554138 62139292746062030 61715276371003106)) (.seq (.w4 314339089412983550 147573596863533158 202602517509379438 294075325284850726) (.seq (.w4 259311620582876762 136730445052186474 337983721926102230 50737357099828646) (.w4 249459102995515674 121110791543268906 61715276371004782 147573596811895526)))))) (.seq (.seq (.seq (.seq (.w4 273814999210597414 86660403576640878 86633688773895253 118712301475537278) (.w4 273813878465561874 61857474148244154 61996759937910490 260295893884537598)) (.seq (.w4 314339098003180454 147707685873460150 338831393900533390 357270221053565134) (.w4 286789111864301182 126175193732288373 343758928195553346 120967567249447118))) (.seq (.seq (.w4 253548925543321702 193029821141680214 358396296148522638 84094671658487282) (.w4 343758928195553346 120967567249447118 314339072232589990 253543088860893286)) (.seq (.w4 273804897414745358 278706349712807278 211467282850057430 352340066688240942) (.w4 45811321856530666 296322783879954446 283806381639271734 192886923470250206)))) (.seq (.seq (.seq (.w4 114491061545280318 223431253454030574 95916289951340158 147713586896111334) (.w4 38217965609493918 191754941740295466 193029821405271358 52285116445988494)) (.seq (.w4 48914903679704038 286758484595122586 273805898251966086 42433519011960174) (.w4 344883629935337431 238347472868811786 93247092438403606 147004483565717890))) (.seq (.seq (.w4 60870782937534518 240741161245804218 98589928543947034 249459103034444890) (.w4 260295876704144038 314339098003180454 147707685873460150 121111427305902178)) (.seq (.w4 253544768210279806 273814999290020926 131485857332270446 229582205895510618) (.seq (.w4 360362314048800850 237924263991125338 233841708694966066 123358103123207470) (.w4 337991933849698314 237953400937972846 0 0))))))))
def a15 : List (Nat × Nat) := [(401,41292194174897708498286991303292011974840253947935),(1801,5302231071),(612,10060711537437983560676697678815344),(2037,58335393725892013368926285),(432,7121024245529804660813),(972,77076400567361829983436830),(1690,87164155750682568755425427082526392765566684692515471051853685084581423066308782718612153628813284244874156284433718207079104523)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303087426311888781 204849661371548874 42434210579549578 321661411782763818) (.w4 81987942859875134 114493221758896146 223431253454030574 95634814974629502)) (.seq (.w4 62138528186566366 203159072301844194 357268004875085214 139085681549843494) (.w4 130543849796993130 81987943067355238 249459102997088274 61715276371004782))) (.seq (.seq (.w4 147569456463422182 60872994576078190 338829199242896938 249571503484378150) (.w4 75090586355566906 139122990934989010 2322892574630222 134624158725111894)) (.seq (.w4 313353592141581642 36531194421249422 63404508483100262 104921680969664698) (.w4 123639049662301950 146163619163606462 114498453067074774 95916290070873838)))) (.seq (.seq (.seq (.w4 147713586896111334 193031152715503246 121111427310487234 286437909320377758) (.w4 130538373689183550 231021027693890974 249601781850898498 46098375872291778)) (.seq (.w4 139119018055238690 299138847945983282 146157816815492994 115197162657484598) (.w4 203020018407509438 317443221312836966 84093151365760014 62420570110756670))) (.seq (.seq (.w4 202598433068227506 62138528241749362 203159072301844194 253544475957208478) (.w4 251712954721208002 328276571882986166 241157279335654254 301111479148151214)) (.seq (.w4 122795002678683018 9508922584145626 251294179354809674 493051546895754) (.seq (.w4 46796647520469002 296049967597159598 192886609937766022 36528725062525878) (.w4 62419346054127206 121111427310492594 147569456463416686 357270221256332654)))))) (.seq (.seq (.seq (.seq (.w4 60870130033432190 130537398562095543 236516682964436127 18789723928208414) (.w4 119697248923616590 355722675751814258 50041740169643210 192746181612471654)) (.seq (.w4 95350763128955830 65233988428957714 249459103031429186 121110791543268906) (.w4 62559727074086254 147573596811895526 60870130033436586 2322261009305010))) (.seq (.seq (.w4 240350645703876198 136062118033166285 215402116879949013 85645966701955054) (.w4 80294179590710198 61857044799097834 240172039601850074 249459103016618550)) (.seq (.w4 121110791543268906 147569456463416686 357264405870613870 320255256779594411) (.w4 136733760882153890 325321922111543978 95356995201861718 65233988428957714)))) (.seq (.seq (.seq (.w4 249459103031429186 121110791543268906 62559727074086254 147573596811895526) (.w4 273804854571899942 107706693588555118 130256061002090882 240316590849986134)) (.seq (.w4 62983228179549202 60878780154185466 98307070613848502 62420084745768210) (.w4 121111427310492594 193025968741748838 357270221053437342 234262008841082494))) (.seq (.seq (.w4 73260698323851526 221319473747004810 1760380504440870 40039817585040774) (.w4 48633476024705350 346992020786976214 240309701915649266 117727001353194218)) (.seq (.w4 317439291417630342 74383080713028622 249459103034444530 120967567268849194) (.seq (.w4 314339072232589990 147573596863533158 202602517509379438 15412612583857190) (.w4 146128032074370482 90854799951070566 321659711007034878 62420471346043578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 202598433068227506 203159072121752946 60879304027213922 240311196364374454) (.w4 125611011045231127 500249021615918 337991933849965898 36525069941546418)) (.seq (.w4 38216428053536358 241160014188741818 91835010120877938 122654205116357238) (.w4 42580995409782654 112804006981340454 100840680398063582 62138528361416430))) (.seq (.seq (.w4 61857044799096546 62983228179547866 343761131748394746 147569456463416686) (.w4 121111427305903470 253544768210279806 115200967990378934 286789751863446602)) (.seq (.w4 129128954196597077 121811686187044306 228208640095882174 62420518590683766) (.w4 61857044799101874 203159072301844186 343755007012048994 338831685933668558)))) (.seq (.seq (.seq (.w4 142468797295824314 336434424111628822 492591991693442 321661415926072430) (.w4 120970054054913578 121109112318529638 203160455243564046 50033661057116074)) (.seq (.w4 356142053325579611 273805898251961382 337816026102568302 41736334187107658) (.w4 43137326855290894 238340420754284430 115197012515823574 202873559986932246))) (.seq (.seq (.w4 343755823100269926 147569439258777806 273805898251969950 123357574816273774) (.w4 85647271082559242 201333436230998894 91837582922815058 130959748448459266)) (.seq (.w4 63402708926012498 81986933804180406 80293857505512086 62420570141428530) (.seq (.w4 62841210646240178 61715276371008566 147569456463422182 223431253334365550) (.w4 357270221256330610 63439280685651582 264694833770208609 128845894532795849)))))) (.seq (.seq (.seq (.seq (.w4 48626329336748034 51729103779340598 301252620356486174 131101001351767138) (.w4 93100694051297258 192886609807739470 81987942859875254 62419526469486610)) (.seq (.w4 202598433068227506 61857044675104114 203159072301844186 253544475957208478) (.w4 47747128937743422 48346168628153778 40047080374734478 332212368388334282))) (.seq (.seq (.w4 131802163287630146 317443221312706182 249459103034442766 61996759937912174) (.w4 2608146945352422 132085648557412006 121111427310487234 17951767337575838)) (.seq (.w4 63408438469140070 339814430396154367 299845151025334838 283803070215554470) (.w4 131097084534661098 203020018164637378 36531065706583398 62983228043758610)))) (.seq (.seq (.seq (.w4 2604809910945530 265649794153907978 249459103023048618 147569456463420090) (.w4 132085648364868974 121111427310487234 17985396978951582 136871221175589881)) (.seq (.w4 132089917556982270 114493067295007550 223431253454030574 203159072121752946) (.w4 265652349584216162 60876701285951402 43136313145328127 71565027898367886))) (.seq (.seq (.w4 192746185981887674 203160455243564046 269029464170398782 62419294660404154) (.w4 202598433068227506 61996759961242994 314339089412983550 147573596863533158)) (.seq (.w4 251991741239891310 121111427310489010 126003692482532990 128145136249669758) (.seq (.w4 40472058907787350 302378739585590662 42580548484145434 115622295698870330) (.w4 277050252125473994 317439596292939230 62420570110755854 250583986))))))))
def a16 : List (Nat × Nat) := [(432,869263454069448781),(295,631425287510125017379509846044),(966,495234353247934509948810510380),(2527,36876222476904602836508701),(1880,84415146441236155563049000910437327018),(450,9408708725651570008108),(127,9408708759187882631245),(1790,4501442446584862580765),(1911,3788299258956199720910514161532198071691781474967908971289315099161773772960659183339866528202756)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121111427310493149 61996759937912174 147573596811895526 253544768210279806) (.w4 63402318017659966 93244786000469606 75656228200481278 23011320357522942)) (.seq (.w4 49337631553037694 123782136546922554 343758928195553346 120967567249447118) (.w4 60879303984877670 193029821197254730 115229366286096014 191756303254100965))) (.seq (.seq (.w4 202883459707246270 202598433068229558 147573596811890030 273805339827572082) (.w4 52320658281403758 130258625084722261 317437152391013366 249459103034444934)) (.seq (.w4 254103444396903166 314339063642393246 193025968741748838 121111427310488942) (.w4 40153824585782910 42152357643354130 49055469379585358 36527260374860294)))) (.seq (.seq (.seq (.w4 240738691559923302 123364098932935770 93242080098590450 61996759937909246) (.w4 119423573858132710 249459103026841354 202598433068229558 338831703138307438)) (.seq (.w4 18264385113231458 496925577518053 299561060415505786 203020018423635842) (.w4 223431253401341294 36531718550654322 203160455243563082 129270189918945551))) (.seq (.seq (.w4 121958789957359134 49047571120196766 106330615107223822 62559727074085866) (.w4 61715276371008566 273804863163403706 111262800916847170 278734360461254110)) (.seq (.w4 249459103034445002 95913146009324910 147713586896111334 343761002744059534) (.seq (.w4 338831685933668558 320642998671316334 320255445676267938 240733765282503022) (.w4 74381736200964758 223431253454030574 147707685666100862 338831393900533390)))))) (.seq (.seq (.seq (.seq (.w4 44833661651487322 3738693916632506 38217218268535478 236517705042431298) (.w4 269023104462428858 115202140516457466 120971484129070262 62138528145803866)) (.seq (.w4 203159072301844194 223431253517340770 193031805601779058 339847784934481006) (.w4 85082952303973961 3739865539513302 339814623670378370 251998287811123566))) (.seq (.seq (.w4 115202140516457026 17946875431688774 202875024458186826 321661416068290186) (.w4 273805898363511614 111255434924984662 343758928195554486 120967567249447118)) (.seq (.w4 95914516075711398 147713586896111334 193025968868103822 17982764189648651) (.w4 202877442724008021 202595310514939434 203160455243572638 46935967674598602)))) (.seq (.seq (.seq (.w4 93279656849252226 299567906552090197 279857043288559006 352979826576618) (.w4 296049967596242226 273805898318943882 95638877994814598 265651602137614046)) (.seq (.w4 238763006603765674 249459103031436214 203159072233293578 202595310514939434) (.w4 120974211554938978 135467239340804699 202598433068229558 147573596811890030))) (.seq (.seq (.w4 193029821172223346 299845433628268174 43144250013328610 121111427310488942) (.w4 193029821453768318 71538039395915406 129130633667224946 40039830504283570)) (.seq (.w4 234683505147060110 279865843676550882 192746185981889770 108723152425780238) (.seq (.w4 61715276371004146 38221131110359782 238764424168539842 249459103031436214) (.w4 203159072233293578 202595310514939434 120974211554938978 43426664730298970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147145289653093746 120966716875804470 202595310514939434 203160455243572638) (.w4 289675781955978946 43427687791132686 264661199938588530 192886919186942554)) (.seq (.w4 81987942859875254 249459103002594438 121110791543268906 61715276371004782) (.w4 338831703138312934 60870129977069666 259312805003757322 108160056296803050))) (.seq (.seq (.w4 284226764714610078 289717368991974514 192746181538416042 72693414587995498) (.w4 249459103019633682 260295868113947294 314339098003180454 147707685873460150)) (.seq (.w4 121111427305902178 38216411026627966 3732157043508930 130575404786720358) (.w4 122937745967352833 130538265030789506 260297302655176790 314339098003180454)))) (.seq (.seq (.seq (.w4 62420351259313858 343761131514698674 147707685741992142 193025968868103822) (.w4 51027524091612530 137012190491508842 202595310514939434 203160455243572638)) (.seq (.w4 500248886478034 202882240164730178 223431253521274218 338830010896291454) (.w4 273805898252095586 129241135624689006 131101104608713722 206120327519871106))) (.seq (.seq (.w4 90995327049469362 43424440879221994 102249227774139066 62138996372343826) (.w4 61715276371003106 314339089412983550 60876701429996926 249459103027765026)) (.seq (.w4 223431253521270538 203159072121755262 121110499414844830 130642420176984042) (.seq (.w4 123366181976220262 116322311082678634 93243076551446190 95356995102903934) (.w4 62419346041800722 202598433068227506 61715276394597746 314339089412983550)))))) (.seq (.seq (.seq (.seq (.w4 147573596863533158 63404096313562478 236370598206674923 210481106679961458) (.w4 84100465577103022 249459103019633682 120967567268849194 314339098003180454)) (.seq (.w4 147573596863533158 202602517509379438 63404096113024038 215401322346909094) (.w4 92959419903547231 343758928195553346 120967567249447118 193025968741748838))) (.seq (.seq (.w4 123363367534699934 50739796643351094 2605471322154390 122655029768556198) (.w4 349247290852051690 268466760055461678 98589928710147306 61715276514264814)) (.seq (.w4 62841210646240486 120974361998598886 193025968741748838 265645705298126238) (.seq (.w4 38217965660743594 85079563423778498 116361141661800426 253964979002221837) (.w4 502753972135730 98305227960164394 132089359174405630 85082234874825962))))) (.seq (.seq (.seq (.w4 321661416077727722 81987942859872954 108721683376441686 62420471356263154) (.w4 121111427310492594 62841210646236526 338831703138312934 357270221120540770)) (.seq (.w4 60870130033432190 48635652472407818 50313744430997926 223431253357825534) (.w4 273815123917737330 269976261748004206 333340913862904158 333758968781276518))) (.seq (.seq (.w4 202881930936657786 273805898438874474 249459103006132506 121110791543268906) (.w4 62841210646236526 338831703138312934 43418681421008994 60871731890558954)) (.seq (.w4 296611865359722363 194148870617501138 249459103006137018 121110791543268906) (.seq (.w4 147569456463416686 249569175738979694 338547681223968854 60171699674490238) (.w4 210511686655479282 0 0 0))))))))
def a17 : List (Nat × Nat) := [(371,316949526353321231271850516525),(1662,5531240945090195495582400291099018290196201634),(450,1148524014361763917),(127,5665037220095302318070969764463603529828278364),(608,149916136770213682347516077),(537,7121231429807582601293),(644,1085473619578576973),(1530,623994320662242854856899027021),(2526,32071175213695054422372816808289878028),(1495,3454536008564366339324898254144375415449101988559293011155366847005927080708451476987303648346116)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74388118650693497 321658297947331622 249459103027758858 120970054054913578) (.w4 193025968741748838 75649236929684894 123359828607206610 321800242357935098)) (.seq (.w4 74713426364954 42152297363350786 283806287223390222 50737400272724190) (.w4 203020018343941826 72699268628419946 61996759942499462 254103444396903166))) (.seq (.seq (.w4 314339063642393246 240732799040554046 62420196712062334 202598433068227506) (.w4 203159072121752946 63412578817609826 60871731890558954 84374415851296607)) (.seq (.w4 2466705060334130 210476497988026434 72693414808983530 223431253454030574) (.w4 95634814974629502 147713586895849182 193025968868103822 215436218929317570)))) (.seq (.seq (.seq (.w4 255653068741482057 65235268347306934 62983228169455342 61857044799096570) (.w4 203159072301844186 343755007012048994 338831685933668558 320642985813019974)) (.seq (.w4 255655727190055622 81986933587122662 249459102997088274 121110791543268906) (.w4 61715276371004782 338831703138312934 92964848622047330 299527135584520278))) (.seq (.seq (.w4 137149423330075774 123778623204165982 238765506462556130 130677049388639262) (.w4 64671094474089398 111255254495856606 99012514814691054 147713586896635638)) (.seq (.w4 147142210395246690 3028624242312898 75652973555941442 121111427310487306) (.seq (.w4 193029821453768318 61019245814847118 309420041972548810 229753964897961074) (.w4 14434571465723706 2326156474654410 147145508811505750 202875926360561642)))))) (.seq (.seq (.seq (.seq (.w4 273805898318812810 343758928195553942 120967567249447118 193025968741748838) (.w4 60870130130036126 355685392051668746 112106130682351006 91838819908783770)) (.seq (.w4 192886609937766022 254104930502248790 314339063642393246 132085408033609834) (.w4 100842024862811842 357270221173098222 203159072233292986 294637520496824418))) (.seq (.seq (.w4 63406273666289006 253541353579155106 202595310514939434 338553169125942686) (.w4 2466936994989434 203160455243566446 90709333537916114 223431253422313134)) (.seq (.w4 253548925594570098 270429108001146634 124202540794056346 3027451691470470) (.w4 313362323810094350 2605149231456578 98447928501404686 357270220976360178)))) (.seq (.seq (.seq (.w4 62420351297722474 203159072121756594 43421163912106082 90709333537916310) (.w4 132086064923086510 223431253457836010 228669417126301042 2331937506271565)) (.seq (.w4 130964146619613270 50317683033839970 215402761172354258 62419294512553574) (.w4 202598433068227506 61857044675104114 203159072301844186 253544475957208478))) (.seq (.seq (.w4 15100670231774986 15277737800828030 339116072827945634 294643967063033190) (.w4 299139075854108334 131100992643342706 147711340750116198 147566952568006186)) (.seq (.w4 273805898251969950 357270221129979246 43418681477371518 15129509821451919) (.seq (.w4 284228684294327598 493055840421154 192743686310929094 265648209235746406) (.w4 38217965660743594 337814716004369618 338553586691276866 193029821250995886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 313248013083022990 289716793466356849 313215517323500274 321661416068290182) (.w4 120970054054913578 121109112318529638 203160455243564046 138802823598507070)) (.seq (.w4 191341512726087082 343755006846771522 338831685933668558 15592876800417382) (.w4 240037417918336537 40469941465717646 124627261558557998 221316548806643466))) (.seq (.seq (.w4 60174405496413714 46093050261079446 46513750638920758 203022488030348594) (.w4 95352150434190698 74381925179524986 314339063642393246 98589614979226662)) (.seq (.w4 240732799040554046 62420196712062334 202598433068227506 203159072121752946) (.w4 63412578817609826 215399200702533262 321800241134668306 333345414988637426)))) (.seq (.seq (.seq (.w4 3738384632054898 15554496838176618 36527264660395654 61996759916289638) (.w4 314339089412983550 240732799040554046 62420196712062334 202598433068227506)) (.seq (.w4 203159072121752946 63412578817609826 15589445142384270 283797259132673993) (.w4 203015332384280426 223431253401343334 36531718550654322 286371804396068454))) (.seq (.seq (.w4 240592443881492309 337850672389491982 299563980996806318 15551572186833226) (.w4 240739829731102350 62419346041800722 202598433068227506 62701572684451186)) (.seq (.w4 203159072301844210 38216118773556638 299810036605323794 2604345991306618) (.seq (.w4 299139015457579722 71500580717582 192741156499038578 203160455243568490) (.w4 231028689870291599 23020799222940322 48634365005997446 301257722824687618)))))) (.seq (.seq (.seq (.seq (.w4 131101435151188074 38212163055720426 273805898318943590 249459102995515674) (.w4 121110791543268906 61715276371004782 338831703138312934 107842036588548194)) (.seq (.w4 122936792485399766 80856150290631895 199360731902712514 200768317393018714) (.w4 253964094408822826 106329738763115070 119558379758619294 115620294237030770))) (.seq (.seq (.w4 75654124525521642 244961331662887726 62983228179553318 108729526194996986) (.w4 147707685785634542 63408129189156494 338829199242896938 85117179021041022)) (.seq (.w4 1338485798797365 142218841920576462 130119163415697702 268466528076505274) (.w4 85082183409147534 2325168700198958 75654124492489798 244961331799067218)))) (.seq (.seq (.seq (.w4 273805898363504394 62420084811434002 61996759937915826 260295893884537598) (.w4 314339098003180454 147707685873460150 338831393900533390 357270221053565134)) (.seq (.w4 129797084828341886 337428283892638750 240735221268685222 65233988428957714) (.w4 120971484129069122 314339089412983550 253547478139342950 284219428715040070))) (.seq (.seq (.w4 333341068528649330 125045351015317518 202874255727461390 43423715122683494) (.w4 343753250438057950 338831685933668558 325318665444894634 5145407583751470)) (.seq (.w4 134061118503583754 333762606583448994 83677888029596722 289708135122276286) (.seq (.w4 125048258441183298 321661416077858438 72699268628421306 108721700537829166) (.w4 62420321025198146 77962162 0 0))))))))
def a18 : List (Nat × Nat) := [(2225,4868092775802518771108851879616556),(163,72539718577931008573038637),(821,149916210557186677040226479),(450,12952657997),(594,32949352452456762154013938830165141626948794844789286523508855274373126995489846970412507362639265796)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62983228049787209 62559727074084602 147569456463422182 38217965743445358) (.w4 343753250323760338 265652349517240526 143308502138300330 191898303647387918)) (.seq (.w4 289716780771906890 285767485181592926 74952666267985154 192746185981890154) (.w4 273805898438874474 249459102995515674 61715276371004782 147569456463422182))) (.seq (.seq (.w4 38217965743445358 343753250323760338 265652349517240526 117730557772638122) (.w4 287324255173708106 123782042152275298 122654213703536618 294924458823456450)) (.seq (.w4 238764831937470394 202883043283374014 36527264660395658 74383080563088998) (.w4 61857044799097946 62983228179547866 123647699960661754 85220300964431058)))) (.seq (.seq (.seq (.w4 253547478079833914 62420153539960002 142921657506143154 240742376853669642) (.w4 223431253410910310 193025968741223794 112072179876046238 355717680591080862)) (.seq (.w4 238769870240294194 192746185981890494 111256427260745066 61715276371008566) (.w4 2466679210582758 100842024862817894 142920218884769518 240742376853669642))) (.seq (.seq (.w4 223431253410910310 193025968741223794 143316250183280030 89444800884054550) (.w4 211179141877139966 321658388139942986 74383205090400954 104923489325614830)) (.seq (.w4 147713586896897790 142924810109916814 202599721446352426 63411131294485830) (.w4 357265810324921382 8806394777471295 326162752145919934 2465459483641042))))) (.seq (.seq (.seq (.seq (.w4 100842024862817894 89721448286455534 357270220999823326 343757515230747322) (.w4 147569439258777806 326198005475513710 343755642495640953 338831685933668558)) (.seq (.w4 357268314155064934 120545078652274442 136164982686551474 81980701644496378) (.w4 61857044799097990 122796536175331034 104929613903631954 75368814165690110))) (.seq (.seq (.w4 326866426902156622 223993344292225274 62138528432854830 65093251173123810) (.w4 118434369675008306 74387109373485146 120971484129069398 83671037567373414)) (.seq (.w4 42574415260483654 343753250323761654 265652349517240526 193029821326895018) (.w4 48916607681795726 193029821146400414 63406600083805838 338829199242896938)))) (.seq (.seq (.seq (.w4 89726331764678014 143344909575422203 637083491311978 8804753867612230) (.w4 223989848372219182 42583044008646218 83670423333178662 192886609937766022)) (.seq (.w4 112809452809692086 104922874982238174 62138528187614974 61857044799096546) (.w4 253547478294660826 142920244633601086 357270221164971786 343758928195554138))) (.seq (.seq (.w4 120967567249447118 193025968741748838 136135262435354014 296605762226952246) (.w4 291399536106873154 321662240633855014 249459103027760570 42573165526847590)) (.seq (.w4 120972862758260194 142920244633604066 203160455243570558 338829199242896938) (.seq (.w4 294671051315423146 273813775154619797 60166601458521454 63406600254722018) (.w4 338829199242896938 294675299182124414 141795306810188621 143344720387182050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 282822168413668018 48634360990990410 70863543961722470 120971484129069122) (.w4 314339089412983550 193025968741748838 50314977320575066 142925845192836782)) (.seq (.w4 357271105824955774 121111427310487306 317962707406886526 141795306721581690) (.w4 191341667179110630 291538993580277846 129831868734316418 202880015232213174))) (.seq (.seq (.w4 36528724949407370 74381925179530854 99012514814691054 147713586896635638) (.w4 291402860324787854 142920244457839654 121111427310487306 202602517509383582)) (.seq (.w4 118715724301506867 125048258741344830 48628764467334738 143348538870928790) (.w4 308153404572503838 212328461179742 493150296933406 289717368991581234)))) (.seq (.seq (.seq (.w4 301250151064346322 226943420039495786 192746181613126866 36528725069337962) (.w4 70863298992086630 98588880584378174 120971484129070058 99010740819528614)) (.seq (.w4 147713586896635638 291402860324787854 63406600078957606 338829199242896938) (.w4 226980567283211646 48910604708679657 317433476067566754 120971484129070262))) (.seq (.seq (.w4 314339072232589990 253547478139342950 37084442209619950 192881894155157506) (.w4 42157077727485542 202878971458953102 223431253280755678 357270221256330610)) (.seq (.w4 250446686941451902 85783435819814890 81989403422035426 95638736225110034) (.seq (.w4 147713586895849182 18655454862053474 36530945394672982 129831885751125054) (.w4 192741203895592178 193029821141685894 357270221073880718 121111427310487306)))))) (.seq (.seq (.seq (.seq (.w4 320636650966161022 70025114651531974 231024914431281774 48066218152895718) (.w4 136164806636408426 202874303084437390 36528725069338250 249459102997088274)) (.seq (.w4 291401473050479982 3736469209816102 38219421466035230 63406600223004006) (.w4 338829199242896938 273810966533447038 332810528408147310 123219487370710257))) (.seq (.seq (.w4 280990115816604322 129834097652731326 247068816503413502 203017578627925350) (.w4 117032814672552886 249459103034444778 291401473050479982 51727952738982950)) (.seq (.w4 121954920193130498 48344759657235498 266776582901268494 36531533678576690) (.w4 203160455243563114 138276135187189726 121111427310487306 192750893265790366)))) (.seq (.seq (.seq (.w4 250446686682322566 85783435819814890 61715276371004782 119700517577860943) (.w4 123364498218880166 243124893863054530 335596063950049258 136163599704065394)) (.seq (.w4 317443221243504462 108723152238479642 249459103034444750 254103452987100070) (.w4 314339063642393246 291400661301530726 20484230324100134 192889921168540702))) (.seq (.seq (.w4 38211372810830354 40039830514499634 212259679707022 273804897445946610) (.w4 265646370999178606 143065848288052646 223431253280761770 106368539745521010)) (.seq (.w4 48910604708679657 114499634390574234 95916290070873838 147713586896111334) (.seq (.w4 38217965743444066 492635107692526 37796156998616178 3730658295349254) (.w4 142925119389900390 338832321796179722 354066519268072830 0))))))))
def a19 : List (Nat × Nat) := [(1612,8523472973),(2364,2332923436152234031),(367,783688464750731341),(755,47455688480117558316998703),(2515,40047171821778093497011199115560083485)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 192741543046096717 223985947503990406 281130505401994386 281162009000482190) (.w4 121811773166001929 281130552760929714 243413129138343106 98305206484405538)) (.seq (.w4 129833577972048782 9782833974421326 492591948301662 121957707383637102) (.w4 212259466190238 202873658594764018 112802211685016382 100841419100458002))) (.seq (.seq (.w4 95920211201821878 95638877958637286 104927741168387806 321665122504083198) (.w4 291401473050479982 3736469209816102 138283775686673438 142924805857018942)) (.seq (.w4 121111427310487306 202602517509383582 18689101544234598 287462447061864221) (.w4 349665796791673346 114492955502912318 62138528361416430 62983228179547874)))) (.seq (.seq (.seq (.w4 120973687681910522 253547478139342950 42157803530814526 122802587676254430) (.w4 265646370827346342 343753250319433834 202601954734053582 203160455243573162)) (.seq (.w4 290696874952140019 123359408688660694 278741120782107922 143202651593836218) (.w4 202883090544796162 108720824522711870 62420570145098482 61996759937915826))) (.seq (.seq (.w4 62841210646240486 147707685852881638 143489607033229410 71766770260274) (.w4 283803027261825394 42152194349536906 122802587676254430 138274696143118758)) (.seq (.w4 332778165952122654 142925119389900390 223431253280759166 357268297110982002) (.w4 152350558226783671 153760402717479178 156997433671225642 160515982552797570))))) (.seq (.seq (.seq (.seq (.w4 164878960658813422 167975288485646946 113509957805216446 123361380115876462) (.w4 21040913806593982 290844080655507526 272541739020124590 151367813875698870)) (.seq (.w4 149678908178899702 147849256403800210 143490762245871198 299141897347733810) (.w4 351893395279266 143351347596428594 7536901063386354 6966619714429190))) (.seq (.seq (.w4 203022487797956626 201893152068148262 173464226630537998 175997578732704594) (.w4 179656856512304030 183034672200356886 185849490688513134 189368048160806086)) (.seq (.w4 256917679043187986 40744901139959230 38214448174399490 254107417223435626) (.w4 180220042787758910 61857044754404894 18656751710045914 207100623873576926)))) (.seq (.seq (.seq (.w4 62841210646238794 198656241369817830 321663142523767486 36525069890031718) (.w4 172198516967808614 338829199242896938 357264049231566462 129840260956721903)) (.seq (.w4 125045329586365838 64671094283900550 62419346036557790 62559727074089906) (.w4 45817790114636518 192741156666802178 143347018331660162 123787698532459762))) (.seq (.seq (.w4 147567764332944822 296042593138314606 3737650325291538 223431253280755546) (.w4 357268297110982002 339007625040961126 224691014435283757 170503929036347358)) (.seq (.w4 7539800165386630 123787698464427310 143351347596434870 42155243711046898) (.seq (.w4 296050435990684874 70834790793746 192744210111471986 81986933763544426) (.w4 249459103002594322 147569456463416686 38217965743445358 223431253280755678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 357270221256330610 122796925831190142 297457754872684966 114497293614259814) (.w4 147707685785634542 38216118773552782 138277466627051486 226943578928259162)) (.seq (.w4 338829199242896938 3770910477985706 196680655010594853 303086855174423666) (.w4 42573204234765514 74946322590138438 202880878704266542 74388118488683878))) (.seq (.seq (.w4 38213919845189358 138277466627051486 62701572756677502 291403895408101106) (.w4 223994615728113418 61996759937914422 147569456463422182 121111427310490990)) (.seq (.w4 24811819152381566 274798924862655818 36522677469259394 38216428053536358) (.w4 223431253280755678 357270221256330610 346886944340514430 36530357077082817)))) (.seq (.seq (.seq (.w4 38216428053536358 223431253280755678 357270221256330610 119701453762926206) (.w4 92261534789443755 143348040448282594 229762928482649270 114493389488980094)) (.seq (.w4 95638878133225198 38213919670339294 319691340288690814 62559727074088458) (.w4 143486372789035750 2329906212837682 40039830792506986 37090519417167758))) (.seq (.seq (.w4 299700483604677318 203160455243564046 142925166737036646 357268949746916734) (.w4 121111427310487306 1302585513285246 241160736595842518 1759981071697150)) (.seq (.w4 71590696910862 43145289672105870 36527260374865594 142926532312500290) (.seq (.w4 291401189533097342 320677292986014758 120968379033785866 223987528798113890) (.w4 338829199242896938 273806718666745770 143315094913619310 122802592139649254)))))) (.seq (.seq (.seq (.seq (.w4 203020018412233126 114491061616711018 99012514814691054 147713586896635638) (.w4 38217965743444066 226943578939527134 2328226738015558 223431253430308322)) (.seq (.w4 202602517577534834 203160455243564810 143348040478008311 317439329932354946) (.w4 120971484129070262 138277466627051486 62701572756677502 147567764401489650))) (.seq (.seq (.w4 253547478213267438 343758150864797762 357272454436559054 193029821197260414) (.w4 143171136289707662 45532354944509026 118296771823083782 323913254634725634)) (.seq (.w4 223987528798118214 273810841832989566 61996759961246394 314339089412983550) (.w4 193025968741748838 94513330314478654 143489607033229146 121111427310491954)))) (.seq (.seq (.seq (.w4 202593549702997406 142920403650651007 121111427310487306 202602517509383582) (.w4 349248849951237507 273814763058827198 98589928679351102 38218171862812398)) (.seq (.w4 321661656654352350 104929553805413742 147713586896897790 143487760063338126) (.w4 357266480153041202 121111427310487306 141760845032924574 48910432852188646))) (.seq (.seq (.w4 143062665671288106 249459103006137958 94513330314478654 143489607033229146) (.w4 200763962354374962 223431253521277822 104923493500917374 147713586896897790)) (.seq (.w4 193025968868103822 48635774035331827 94513330314480370 319692358303293530) (.seq (.w4 314339098003180454 193025968741748838 338835993884430318 121111427049400234) (.w4 211144426732197502 136167336122845538 2642476483805250 0))))))))
def a20 : List (Nat × Nat) := [(982,11677589581),(2271,125899383611406),(700,3948017606375438925836),(18,4794974671825713510307328829537315742587920395)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14435700822576609 111116209251224102 136167894626147830 122663039806539126) (.w4 303087323051270458 317439291427201246 70864767870900922 114492397125175102)) (.seq (.w4 119564603241733174 95637413502589446 200762106653247198 62983228236702590) (.w4 143484753741547258 253547478130694450 62419642661275402 147567764221402034))) (.seq (.seq (.w4 343757515272953446 202601954734053582 251851958273220831 335592215437976774) (.w4 496736591751046 129837482018151926 42152177123532686 2612678090097846)) (.seq (.w4 319691331761936902 317443221312706182 84092867897918478 74381753373363334) (.w4 249459103034444010 254103452987100070 314339063642393246 193025968741748838)))) (.seq (.seq (.seq (.w4 94513330314481006 143489607033229146 121111427310491954 202593549702997406) (.w4 73120811341749303 129832620294611118 321656824608395242 74381981022755514)) (.seq (.w4 95634815094163182 147713586895849182 94513330314481762 143489607033229146) (.w4 3029672187599154 203160455243570230 338829199242896938 72728032179070890))) (.seq (.seq (.w4 337703226225009525 123782128058306530 214870814170794 49056581776117738) (.w4 317443221322145638 62420570110755854 62138528241753010 147567764401489634)) (.seq (.w4 94513330314478654 143489607033229146 121111427310491954 202593549702997406) (.seq (.w4 191338871229713678 193029821374862670 355687449324230286 221032599931789154) (.w4 201049646187225898 198938566630908946 84522562137696090 321661721094852382)))))) (.seq (.seq (.seq (.seq (.w4 70863891706223290 120971484129069122 314339098003180454 142920085645889638) (.w4 138277466491002238 226943578928259162 3029672256277774 203160455243570230)) (.seq (.w4 338829199242896938 72692847806982058 136171437889193023 118721818934708598) (.w4 123364837532047594 493717271026662 283798573388857354 191336431565210686))) (.seq (.seq (.w4 117586264053454154 143486089271647286 63406600314755378 95923501336042534) (.w4 61997133617366758 317442997828912878 147567764363746226 120969757809649194)) (.seq (.w4 203160760120186222 343792682398193870 314484040414600169 114492873889486598) (.seq (.w4 62137514595125482 62278230588589806 203159072304734950 317474772075747534) (.w4 102114885526948697 197250107778078258 118577516657580238 343753151722985399))))) (.seq (.seq (.seq (.w4 101825815912219858 322889227963795410 252560662078884178 223430390028113766) (.w4 118577387884449138 114071219780094799 271873416365022766 275080713373557721)) (.seq (.w4 323627767987770906 62138163245553870 289606262752221030 262830173740669185) (.w4 122936629267080250 70617188902835970 208821681511663377 105626472398791293))) (.seq (.seq (.w4 200764460435545195 105449997434299462 79871907027559458 121107041942839522) (.w4 270260201945110022 209073388221963110 208966112801003266 3873173702123125)) (.seq (.w4 120683081327512874 110551446826683015 316458213636639514 271239360085691146) (.seq (.w4 211781637866134 205694125184975470 147712934183376250 100418102853410951) (.w4 199220230708994834 100003603167546758 46796892083626751 139512618709227506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142922598150118566 48631392027778430 36809378380744082 58902381940907406) (.w4 121955121830372398 121671254593051078 38773918971759307 29632970347545679)) (.seq (.w4 70379496211014 120409595281212526 46373914326696866 36671601178903718) (.w4 30479718713196802 120406807720165454 18086264080238134 63827936411156995))) (.seq (.seq (.w4 232044513840404930 22449062030155373 46974785427150402 46660690251292701) (.w4 634424672321542 22211829424784002 22172358687924257 244919091820954538)) (.seq (.w4 327711659274995370 56090514395958718 286620568911678850 192750480780891850) (.seq (.w4 33006589709194586 200345933039212090 36241709322538386 249844916639825938) (.w4 81700326250845682 106857153249086786 264101475476770210 70166049732757266))))) (.seq (.seq (.seq (.w4 97041764845554358 76352301546014486 200205131027778338 200345933039605246) (.w4 63967170694157878 86768923439106770 144051611934720874 121529847063840686)) (.seq (.w4 201331116932535814 121565731686387050 141234401289506689 261564300776508762) (.w4 34411348873910182 341081320971108730 121533794187807558 134197586807031194))) (.seq (.seq (.w4 345723669720402310 64953325458365094 117732954360450418 87048187454232038) (.w4 32443764307200898 295868360347294734 219765606140936570 320674080309840702)) (.seq (.w4 201049616186414878 122097482872329814 198375535245858438 118437535251994727) (.seq (.w4 240068870077617458 134196865255147445 345584680333280202 208368214617561422) (.w4 9087246933104410 200064453767925122 120826864119518798 103655292867511194)))))) (.seq (.seq (.seq (.seq (.w4 122097482790276142 198094068735345618 58337529362941891 204844889677432142) (.w4 280560198069065398 288723522186445934 14146250296075878 131661898510834342)) (.seq (.w4 70710240419130 200200003017056778 119421778380002898 32443639755769626) (.w4 203020018261629966 147709893344298410 198375535245858446 91415713036994422))) (.seq (.seq (.w4 81706059959437526 63968832921736710 86346758108057014 139686353172628258) (.w4 279156478522890722 23582379079697362 228490303923619506 62420243726272946)) (.seq (.w4 220045560643389158 198373134190709286 201331116935157246 122095936809141146) (.seq (.w4 344214912067901062 131662065752938805 22879128867935854 12606508550393634) (.w4 198379946175696898 203159072039310846 122095936809140602 344174470645189031))))) (.seq (.seq (.seq (.w4 11197712166887818 118433248869679106 32446036417123818 190911960068724358) (.w4 203159072189125942 202036376160240874 58767188211633550 63969348154630086)) (.seq (.w4 198375655309902746 147710189633082878 208227464316262030 32299659455567650) (.w4 633951161781646 30900995024822750 193309131639554698 249009111877226598))) (.seq (.seq (.w4 103941350544050726 62137506003094318 144051362816658486 34273355950261042) (.w4 200906379119494082 199076864688068182 198373649706587930 110699450265081342)) (.seq (.w4 31180068986358982 198373649697541474 103801307841795582 23582954739271398) (.seq (.w4 144335711055711562 202879147629282202 208227464320061542 136306686335714198) (.w4 198373220028326366 58301495799387758 112101814079262130 33890506851949246))))))))
def a21 : List (Nat × Nat) := [(2442,647245),(2255,23295336424956825086189085608915419293711937953796),(1517,4616600020203355506353604980715358593401733199),(308,38387564173817732441415691),(522,1025091429629824976411948073099),(723,37819198529488286625313671963319981588925293609039),(1931,42540468496134736392600745331641532600),(2057,2843655386722959683427396442745026375347912783),(501,2687554253721749784749853527723643304236113966),(1483,7991769568138368584226403987316746),(1818,759592660235339511943153594129319290060940),(566,732367748322640977834330020942233673678990),(2104,402624158875329373697312694967074968171908364445532239),(1484,1624516990739356691981911912955190707409956788980119803775861707112502),(673,48051839654801302651545828809165423950371387334662),(706,89395755357455332153304373841118879834),(165,6125718537592688733919842809495593),(2081,1940354046882268829063020559494027049538240518),(1415,5111766453829660655103965409149090),(2239,165027709519897946897359010),(1532,38387490400335193987956743),(1887,3167050217181267061083519159232643208256372761),(356,38882393610487225271530591650612330503),(690,856039166254567903510195018265690961972185828096005765101503012539871718239715338),(275,7464520984052467385828671150727185),(2340,95792573333856843399363365122002476742689754022494220),(128,21270224063526805759988578139932827677),(1648,4645171980211223222904775561543819),(333,1302382137017131720205804879876),(160,87735193858932604687239025622363004934),(515,10953127652850900950891274108502155),(1424,42208120882845350545106389582562336907),(863,326274853755965644137908667274165495305986509797400605),(692,404099085237629947486617716619543246283566787475136541),(1561,5664733684235817741362659448238999651366445061),(1705,5760511365584210027747531760574469),(1850,27118483431171163306915106443253239728205591418443616332668957),(580,3310379706266664550232797678994683721815141658081796415517),(1656,68791910005074170751131986877785669662),(2167,2819502546794528400231595128389661),(2192,2843656748849084643166906883637124900130750493),(230,20920251310807292213846794132335950133449516638237),(240,14025952850663512653115070781613639831211579098410130909335645970512805950)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62701632806519745 144188346606225694 70379801609870 50887157198947438) (.w4 143772464758595998 136306209608893338 3870686834270686 198375655446220070)) (.seq (.w4 201190375149606398 203159072186895762 112669629071857178 233133794857125950) (.w4 202034739795529374 121110654082684422 304916072975336347 120544448491619290))) (.seq (.seq (.w4 39905793209991178 62146156067627594 241297350918736538 117310716133974938) (.w4 120829239235646986 119421958792351090 198094180417865942 144159678627911174)) (.seq (.w4 91413390568136246 308855133457026402 198516272676407574 303820697446845802) (.w4 98026948544499717 143913163685562758 78673073874470 31182306577424654)))) (.seq (.seq (.seq (.w4 198373104324124826 120829269300942334 193308766568257158 144300072489386094) (.w4 111116024595154554 43566209297222770 201190375149604238 260757435491225602)) (.seq (.w4 143906699734092789 201049633365890566 11190423484796019 260725416549096634) (.w4 282109848039523990 122236674172461354 193308770851952262 59357021598060646))) (.seq (.seq (.w4 34412963862224637 68330715623793634 60307918600216626 76635966974790770) (.w4 32449407986632558 141943062183086294 198513905992926058 63968832924751446)) (.seq (.w4 203159072198036774 143771055998828922 308608293201450494 258746213845893477) (.seq (.w4 13309109646727846 198092402404560310 202876703867344390 147709893344433458) (.w4 79588038868571790 31462719817090842 141934321803003454 121668471659109562)))))) (.seq (.seq (.seq (.seq (.w4 298723928577474578 200064453767927270 198092402404560274 202876703867344390) (.w4 193308770851949938 32413657736876134 30333260499060950 143771056028327986)) (.seq (.w4 290030944738547198 108587934002778113 75791155704170214 63967617502481710) (.w4 198375535137201166 203159072198039150 56225512675972634 642348874269522))) (.seq (.seq (.w4 298301715953680910 118434326740666474 203159072189126278 252698491845804894) (.w4 202034718474964982 295911025635001171 118434983995441530 199079377201469062)) (.seq (.w4 198375535191461826 345978388162085714 347553115265633726 9791806096875334) (.w4 118289869997934642 241727191407199342 289998698216620558 63971302528322822)))) (.seq (.seq (.seq (.w4 193306636264344870 208227189442154598 141934716959790886 258746785155718158) (.w4 202039120754575154 103345351863244294 100700836252949414 342486574198362106)) (.seq (.w4 73827363298674746 123507542110315394 143771056155334154 18513025069944478) (.w4 123538521788325786 141231935754142665 113653182008987646 144330686142549190))) (.seq (.seq (.w4 260438001515963482 62983043350072366 74663133858170614 345723905809123398) (.w4 272260281441257522 11471417528487938 39899088713745370 200345872911640166)) (.seq (.w4 120825086003058254 147707689959623974 208227464316262030 31455754407057186) (.seq (.w4 29911103819943874 342629433403317434 123538375755109998 260437872667201541) (.w4 202033064861961090 190179480235611646 189931633859167730 185709504825726098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188101432239396114 247070409797604598 187822126104775650 183456944798504118) (.w4 180360625562391626 176419855625819114 173745748854510462 171353134240830262)) (.seq (.w4 168679057535866466 165441987925971614 161501217989530182 158123419481608658) (.w4 154604870600167790 152071505612574994 638758280174358 52426151253581118))) (.seq (.seq (.w4 186415464380564614 258613860096212994 121814259915756574 29625591385096498) (.w4 200908874402045506 173603422252766802 284085004890608414 119560110684051006)) (.seq (.w4 203019451325027974 191196686324536886 198516126626944602 150382608658403534) (.w4 148130739970838690 190914966540456046 208082328785195110 30335291928680222)))) (.seq (.seq (.seq (.w4 14154573705446270 9081955543359538 202036560963636662 50598878902425086) (.w4 226097474563900811 141238391145303354 92116949179898294 170790132744655538)) (.seq (.w4 172619775930078822 175293869815698238 179093880788292490 182049067399451638) (.w4 183174915768390282 185145197656871522 186974707698176550 189085727075537394))) (.seq (.seq (.w4 197671078937825738 227086004332728766 87752772584280486 61858951596935578) (.w4 119001494410170734 21888396915446102 154600816230994238 29348458574315522)) (.seq (.w4 152356223289590606 152072295761249854 290137777815625602 17381876566525234) (.seq (.w4 49891450365608406 242142600391230878 122236618411417154 209212059774030662) (.w4 202876738225512330 200064535359065458 176279848293831038 314904749617255798)))))) (.seq (.seq (.seq (.seq (.w4 149115941045211326 197248106226061438 203159072186896538 208227464316258074) (.w4 31455754407057186 342629433403310930 252703010135281194 141937525848608758)) (.seq (.w4 198094180419968186 104219439809009158 98025690115934078 144185833979447686) (.w4 29911103644175634 342629433403317434 342666645124355694 342634436997094101))) (.seq (.seq (.w4 258750203845086646 198375535137201166 147709893276800622 98034176034182798) (.w4 342485345804685306 258334210766081966 131663530336783166 55521852108514770)) (.seq (.w4 120401881230417210 67628011789030994 241297337984550990 203159072274187686) (.w4 22448164305049226 29626463217452362 39899088696837082 258755658537576038)))) (.seq (.seq (.seq (.w4 198516246908439922 198092402404557686 139647678173091334 85360067803815702) (.w4 141936186012407918 252696112515842890 203159072197251062 17529181110602018)) (.seq (.w4 71161202933774 40180572276589670 258755658537576038 198375603835573758) (.w4 310371902336341478 81702516586384454 99859954702157930 108730264770912834))) (.seq (.seq (.w4 62137505984482430 320673294327286434 121109116538918662 200345872908883598) (.w4 198094180419573302 214560946626860550 97462598414568418 99574803213783046)) (.seq (.w4 242144868431628006 119558448606811706 143625551180015126 202033051936169146) (.seq (.w4 70476447109813758 112100585704852501 99855397733735706 143771240971833330) (.w4 70480351234823790 343471706606865789 69069948279132158 0))))))))
def a22 : List (Nat × Nat) := [(230,20920139768966849856094935904061787978630695346205),(796,82417267755339055737335522307651240008),(421,3114387145446696570636788046506941562176634411748841218077),(1838,4645100170318514856930834517450781),(500,23112548377827267101876490189027653150244734361629),(490,6617982972739031113021814862272686010375733353466412910940913671558209258781101244445)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 228490733350620901 340938831339521894 67204807223479306 324198427358332646) (.w4 197390346937632722 117733014491829818 143773813573093146 258750255415891702)) (.seq (.w4 206855089120548350 99153269307543549 66646173720055526 103656469763531206) (.w4 117732928468486570 118438308177315610 143624589127919126 117768258991625726))) (.seq (.seq (.w4 324473447046515837 201049616108686194 109004505910711894 122942195559369614) (.w4 99860332632676306 104360114240031414 117728796737735414 206817357660488598)) (.seq (.w4 200064453769500138 143773813449104398 198095911291258678 97427509703284230) (.w4 101124290174192814 200205100937579330 258750255489291838 64991700858377726)))) (.seq (.seq (.seq (.w4 101403265281628801 199779628827222802 197247019750464190 198094124635854314) (.w4 201049607598183946 315718844571129430 98730532992650042 102395995386481314)) (.seq (.w4 197390347008936806 200064453767534138 257488265252345407 99262972386944482) (.w4 70759485335735378 141232008815649273 131669345910327014 76070908175781418))) (.seq (.seq (.w4 252697783372420582 79452370341664366 273243025694296275 143910071265861210) (.w4 241727071007086234 190354842601070710 34552258162786842 5286247905951750)) (.seq (.w4 284223070743625742 70753430078566 8518232505385278 122095936809141122) (.seq (.w4 106756133421684086 106790704837496230 144332837748019197 24707982745739946) (.w4 69738683346787446 77057084249016458 324195081712895710 222863836636059290)))))) (.seq (.seq (.seq (.seq (.w4 200908874330737966 118574948270937686 202036376177279838 298404684564073870) (.w4 39481265861492826 307449717260881758 39619391830819798 492587663426550)) (.seq (.w4 11188984669601794 118713035655814450 202032485021195278 202069748221021478) (.w4 120545376391207613 232294163283119478 201049611711086910 147709820377568854))) (.seq (.seq (.w4 121671104288986766 106611785134414791 32585133326011466 250160888017259878) (.w4 132792621457278178 121110808628763662 3170216479233594 108551423406181606)) (.seq (.w4 107738707238128770 119697966250397046 250169800037573014 202033056270322918) (.seq (.w4 122097483037474906 201049633366283910 147709893344433458 144191670816544398) (.w4 294464176621030886 190919407634284818 9679316719441206 144328190642953705))))) (.seq (.seq (.seq (.w4 7250791903992570 231584394064757702 269727620660265850 119697948980613114) (.w4 7818762732641078 211301658461334 26247543726211094 11188984669995330)) (.seq (.w4 282117381635112978 144193268546339678 191056966791007634 208365745020540278) (.w4 147704288347497370 198513953398265486 282147175783405758 73261278054910013))) (.seq (.seq (.w4 136313519656340006 119697948980612958 86736893656369102 89304677613636062) (.w4 61856623719156142 73256128353208038 201049560449616486 201362306988054102)) (.seq (.w4 144327473597976569 3308303984566646 123221815202219430 120120303164004222) (.seq (.w4 30758621021281778 41306695760422398 58617509677964042 211129855312054) (.w4 5418554448084994 298578741226176654 208510004581046430 141937470071055258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129974964146733330 222861830822627426 202876815583677802 122236566874426738) (.w4 190917792554489318 203159072189125942 125190396272643374 298575125108133127)) (.seq (.w4 121105324162621554 203159072186899170 144301622945451306 293793254347971986) (.w4 234123909425471794 96197240935749382 112945268289898214 200062035705535678))) (.seq (.seq (.w4 147710013612955218 100313704992413326 24422113979469541 7678025099707050) (.w4 141942864484565130 138421485344066338 3170985200264766 252697980824658134)) (.seq (.w4 191056966791007630 118718271350576502 11159561046136382 193310965680375430) (.w4 308851856418184499 79589001831975302 287001353120847370 345017954984985502)))) (.seq (.seq (.seq (.w4 85216890762363126 30896103017881994 141936185937306078 144189282939510066) (.w4 122236618340374150 147709893344433458 129973112863659662 200342127636318330)) (.seq (.w4 32591536973586399 208366256101727198 320680896388339482 302096306665491478) (.w4 138416262622159118 287036536308305698 252700961537199334 202876712452820366))) (.seq (.seq (.w4 193308770851949938 129973112942301286 127580846156613754 198516337050454146) (.w4 201225563819021902 298715583220095437 147704730644588010 93386209452594830)) (.seq (.w4 27100601565219423 26922932813628110 352618987986794 120119835017805830) (.seq (.w4 195279215990973931 336577403552306599 205547622766583514 493683057956982) (.w4 213008029076234594 24597511891780282 142078920764100617 321378283272736790)))))) (.seq (.seq (.seq (.seq (.w4 121677370650073006 314339072232589990 211600680117508015 277886920440086738) (.w4 915770978017154 40744699059306986 118156884678739334 46655742265726370)) (.seq (.w4 338826428804570986 147708497341523498 15698120754011750 300548598114747246) (.w4 194992741500392810 13299879506804954 36105888573391722 227784022505619470))) (.seq (.seq (.w4 275499494051087566 338835993928082366 28077315787789678 118149527355857982) (.w4 30752066779157922 254809626398135926 125190379038379810 322222904613375838)) (.seq (.w4 315472754691346374 88882220168189442 61856692456196586 312087281008445166) (.seq (.w4 312124277980734182 133352844305829569 230044979085119162 123219268380861898) (.w4 195417638536151354 26959795446947794 53269652907032926 633342331912974))))) (.seq (.seq (.seq (.w4 36241013500870670 195983165238477826 39768740987213254 118574999704502994) (.w4 13300669867167014 194851909479632158 147708497310193054 30752092569668962)) (.seq (.w4 35824706805072903 214238735903687430 256212973394269618 36099176501018990) (.w4 340801808983983102 191896658441863490 3588911182452030 32021392926252646))) (.seq (.seq (.w4 194851909479629178 12279435167990006 12596350985774590 7670431486115846) (.w4 190775496063917462 32021392926244946 2920567029563770 290976405483095549)) (.seq (.w4 280709255126254522 300551793617608554 11048225899872418 52565986675597986) (.seq (.w4 52996733199778242 774552278205186 191332617566748686 8234489723027554) (.w4 273805017678282978 203723735891385694 192605478548608642 5475))))))))
def a23 : List (Nat × Nat) := [(732,44032933245354763786030853462469676588560171663456),(461,42041480466872816688817976989628882973),(1829,968653928771834239478617981926382653868945517453903110169),(502,1173643629991976406954813120651),(758,149916136770208734075543727),(68,2515256502544354049183240144789509),(2447,4888417283224453871622284887973905),(1423,311736036775067867116609006426844838854728),(1868,3164251512343089104889859530670085),(1429,22016422153909986561474800073968663340574266982472),(171,3164400079655651204287830390202397),(663,1064684957819790574709481021582),(1603,1272621100875649493718008119318),(2426,710596323040086848913805721622),(1385,10330559518034148663318),(2407,705150801311802559715561758525286684762127),(254,10547065943162335798745703314014214),(20,1845887462581336463888915802300431),(383,113643749955257345633878072),(1368,525781493752872986516101389271963184549243213989755358179631661441030)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 13300669864940897 194851909479632158 192640611209909662 27093055496722073) (.w4 11329700988125186 273805876842659846 2891009379075250 118434262394017122)) (.seq (.w4 28077315770352526 282501202245784994 290983392256525150 336996738597716126) (.w4 203583500920494986 121673445256011650 46655252669334482 493682880217094))) (.seq (.seq (.w4 13158978833285490 285626734771772478 229898293034947998 247768741239390986) (.w4 120120303169639778 290948234683548558 282532150895387266 262695891749897054)) (.seq (.w4 337001823859704574 194856861748762234 28084144937307522 21329745145859414) (.w4 60457117423179942 494146921891074 13158978833285490 12877490947430790)))) (.seq (.seq (.seq (.w4 268038378799336790 66220808761970178 77198006416509062 62981922329791506) (.w4 62841180596668142 45532161635190506 291124868721877938 266910521532818918)) (.seq (.w4 118439476513415018 229900629428999586 227365915919322454 321096824432725438) (.w4 83531932158070634 62419642417089154 223430355872974570 92114651394640215))) (.seq (.seq (.w4 132508397711462086 197817149649686222 84100203570368178 121811936417743542) (.w4 250589826197292458 118997221026371482 120126574054154090 147566952473234794)) (.seq (.w4 228320481971604810 297872657504469114 117172104517592714 118152808745730258) (.seq (.w4 25404016625255198 493090201470058 775870859379058 12877490947424630) (.w4 193590400381160818 220471590066494 53832313763365226 280711286672916602)))))) (.seq (.seq (.seq (.seq (.w4 118149836609099942 13018232753029594 12877490947430790 7354250064233246) (.w4 21328633890407930 228356940966855314 59469631213470362 147712350070448662)) (.seq (.w4 33995926752662910 194713920877173054 53415685963711922 41448614114557974) (.w4 12736749172884178 13018232738878882 12877490947430790 221557557744567070))) (.seq (.seq (.w4 237080629273756242 333477802937745446 147712350167310866 8659042943440326) (.w4 30893598846156842 282959848107615722 43982030655259486 41448614279583386)) (.seq (.w4 12736749172884178 283797542553453570 57211668174675006 35396674507703574) (.seq (.w4 7670534589449170 194719031775789082 13158978833288490 12877490947430790) (.w4 28077534980676482 194851239488851286 193590237286801747 71449038496158))))) (.seq (.seq (.seq (.w4 302837837132144566 60455081357154457 7389029720850470 1478007880752534) (.w4 196128111790064158 233563020992647270 51299752984125290 45811798421210338)) (.seq (.w4 118571361867072602 302802609884045842 53418537809680026 41448614114557974) (.w4 12736749172884178 25967116754027654 285626734771772478 36102771569661342))) (.seq (.seq (.w4 27380457326313486 192606814116184074 32021444381573498 219343186318426286) (.w4 125189842151345618 77198096584607578 62417413316872058 62276555604558482)) (.seq (.w4 256500835164294518 221459897885336498 122100188862547638 8659068645608742) (.seq (.w4 30332624768009322 43982030655652718 120120303371359898 39196788572096214) (.w4 300126312428536126 302802609766600802 118156884891997474 53410269820683018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 493682880610326 25404381559456114 247768736944292886 25967116754027654) (.w4 192607969450459354 13299879662130590 7424128105644942 272962113178769561)) (.seq (.w4 10203787882079494 306878319041649234 300127201740916190 233563102727968198) (.w4 30892817462402922 203578119131038558 254390026295645474 46655579098645258))) (.seq (.seq (.w4 1478325619459226 45811798421210134 34411396123657350 915027760448226) (.w4 211121265639434 13018619264303106 192606814370201962 120125392874832118)) (.seq (.w4 13300669867167018 194887093851720990 282959444300995053 27093055492793998) (.w4 28077315787784910 282952726804473487 205415785482879338 57351738783010090)))) (.seq (.seq (.seq (.w4 27344200538719226 308708455961003546 12877859239071018 194711532766167050) (.w4 273805086414151566 118578277067856466 30752066952561550 13299879506810278)) (.seq (.w4 40322366619025691 205131347025921502 7671436689998106 30329867514347522) (.w4 13300669867164614 52888057657884846 337002128860585573 229896454616717634))) (.seq (.seq (.w4 40744334270994302 211129888473306 39759570968969218 120128120035017830) (.w4 28077315770352526 228743888378336674 220332893882483946 12597094192191098)) (.seq (.w4 193308890940375042 6122486647694698 282959847076758302 291256251502494482) (.seq (.w4 203442307946061414 6122486647694698 24427391660426014 293375311052873514) (.w4 4011514512081910 237072533210333542 203301239912601294 13300669943584458)))))) (.seq (.seq (.seq (.seq (.w4 205306757546705070 347410788788412005 44261950825242614 194711532799731242) (.w4 6122486647693198 7784532842447646 193168153700664926 118439381986121130)) (.seq (.w4 287914573654589818 12604021818196309 202458369569653506 205274412310140534) (.w4 336996854322365390 13300669867167018 59743920658517278 281413280893076958))) (.seq (.seq (.w4 211606047803016298 211344641299878 6122486809042750 347375545258935070) (.w4 249995566904050922 324051899355598214 125787955003067902 206292010325449977)) (.seq (.w4 144612178192835493 321134058464287994 323348814257786929 139128956667077607) (.seq (.w4 112804054302920774 96942537972188910 330669749328880321 218818286637327543) (.w4 144189716581654289 61715276485693314 123788420284359398 123357115305367270))))) (.seq (.seq (.seq (.w4 191614157202069790 117171589310778634 230745943551841642 20478612400710150) (.w4 211134156964158 307449029815762946 273815385903404690 191057099714662498)) (.seq (.w4 34278587219902686 336999590239600882 52848767326815906 32021465940561194) (.w4 28077315868000634 191764209222391202 293235510112362086 39617850198136230))) (.seq (.seq (.w4 34973268004372838 211713316606641106 12320472508727582 352236940761978) (.w4 9928253108585582 70602862564774 33989029031913102 118573165783615158)) (.seq (.w4 28083075582201194 293262718477861038 285204754282513509 12427847684529214) (.seq (.w4 193311296122716262 203615580052723354 191052079083881421 233554122026196842) (.w4 203583045697086022 194858815893867818 35677724256436602 1090062058598))))))))
def a24 : List (Nat × Nat) := [(940,4462533725084310785243544488935468),(1384,3357600185629567852569),(1383,14955559447803720923861060924813262854),(180,14456612107174358069349956089813319691),(70,5679292588232445050176335912345625),(375,53171716294291689184747799412553785369),(1999,1282533084703728041043486285830),(2468,2576088872749516805665455524257803),(1776,12839492374438441861196),(893,46405531820960172013435769261076035035952853876752),(1465,110509576273996),(2281,34230420195793810619253008206773452872),(2297,46407806501052149147136083315846436762690891022408),(2083,38386051396675304901812249),(1807,27203524458728132522008601),(253,46954308640467397384373968225848011361410116403206)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120120303182480373 290940662656205710 262687460702619342 203445507990821134) (.w4 118572422902781562 13305639268720782 28077955922200034 27127337741389142)) (.seq (.w4 284225532036587109 8098356523114642 39618429785800722 13300669865066854) (.w4 194851909479632158 61435673961464167 196128081976435906 16962631938416510))) (.seq (.seq (.w4 191339519790096058 13303306868430158 314020648783388262 144720979262118874) (.w4 144049275489690674 145280742478384842 237504160380295718 62278243521858578)) (.seq (.w4 95914481714924190 114534724016342758 125612638751761365 133464175020805934) (.w4 322788449958567014 125192655531582423 132789980073107922 132936287226930134)))) (.seq (.seq (.seq (.w4 136452960112021514 275361462302221270 123778876672508198 314302312815463754) (.w4 144612178192834030 223424926977953818 2188335251006422 147570646041435462)) (.seq (.w4 206254442169704038 144614978580807975 138560479197728234 223143764346115814) (.w4 112808344968564806 95633023918607378 62138528186566366 278275083560224482))) (.seq (.seq (.w4 139967884001747802 61717561340661822 314339080822787206 144193753969493723) (.w4 222862075692650490 121812524759582426 104922724611858106 146443204336749586)) (.seq (.w4 62418998141329194 62841180720012470 61300769257359082 261420200618041166) (.seq (.w4 307310697689320850 262686648950399098 56365873073554186 352966882295850) (.w4 13018610662572046 308711458242625898 256354380871566034 5563634318246854)))))) (.seq (.seq (.seq (.seq (.w4 237079241958431458 203301562035411358 118577525247776406 118150098691886374) (.w4 920740293451918 52425794628682046 7676143849899542 6122937601163266)) (.seq (.w4 5567764805419386 341224764531999486 36106929026962846 634098271453198) (.w4 211937522812022 194993669429199978 13300077049217242 32021444381578658))) (.seq (.seq (.w4 3589185198063790 266451506563449070 8382236593689910 352236924507790) (.w4 194993669429199982 194851437027590362 13300669760340766 280701639975796911)) (.seq (.w4 289146817059946978 120824171247633270 16683295991338634 52425936331015498) (.seq (.w4 54853645119850006 78186858216753345 85359646870537986 143907902351019562) (.w4 202595709868904226 326444960483616298 320392115706995778 326723966959690502))))) (.seq (.seq (.seq (.w4 202595310514935302 97604491478469403 320391943950765566 326723967148824066) (.w4 202595310514935302 146306602932013843 114633954975879226 62700447395023614)) (.seq (.w4 326731955690473182 320391278279992070 78221041871689934 76639257027355741) (.w4 106048680423786874 145174823198852890 223424935460933106 137119527279201650))) (.seq (.seq (.w4 199080721684568958 121111427081249770 105629538951698046 97890304257860587) (.w4 125471738043894150 105633357125455658 198375672555051214 85789289630835691)) (.seq (.w4 137011791148026818 343757343595761706 190494373207152846 241864014932186598) (.seq (.w4 85365183083383522 143908469269008386 134197526751416098 121111427310488566) (.w4 265224084357092990 197813542953226046 223252936036652810 135182212418308566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147250723709718438 135186451568468590 104781458916312822 325605961321088734) (.w4 78182962772514294 121111427310488870 220574478384699006 139686117002775486)) (.seq (.w4 141979432024739778 128144461766925641 323489560255991294 78465481325483494) (.w4 67346103196129098 104358752491079962 200909132158667678 16118082512819986))) (.seq (.seq (.w4 121111427309705030 280666229110937214 30892903058710098 60729865036696930) (.w4 123217344060131018 282956476558279422 203158178767775146 191056966743172650)) (.seq (.w4 203022513638020410 17522326291415062 53129232967598094 634098271191046) (.seq (.w4 71612382512246 193309131716101222 57076375635859070 30758908677920830) (.w4 204710689189072210 118293580593038550 118434214972555606 343751502151353230))))) (.seq (.seq (.seq (.w4 191197708526621998 263249628767257210 39617605143691590 12496351418064782) (.w4 290976498995504553 31175176940886078 191057336121625894 25967297110414650)) (.seq (.w4 212727619584002 227231026950276202 60448621977868590 203022513701983542) (.w4 52425506871377942 212727619584002 193309131716101226 290976597811037651))) (.seq (.seq (.w4 26959795586663926 30752165871296362 120121269573722506 202597814461861158) (.w4 191056966743172650 16678622878963002 40039830513844722 39758346952311558)) (.seq (.w4 284220583947338454 140069521262843526 343757498044454390 140958535496273827) (.seq (.w4 137856662794735378 121111427310491126 76639569430681214 127159299382119646) (.w4 139826966142193334 140812064150589314 202595310514939434 341788362969222991)))))) (.seq (.seq (.seq (.seq (.w4 62700447387946006 116186495471389822 121111427081243422 100173130894612094) (.w4 125470458243782753 136592864371216330 121111427088714526 257869487670498942)) (.seq (.w4 97603868487129818 137012297992834558 223423986261233706 133390008533847410) (.w4 270718040080714893 106047662514310366 146159715050524726 146056511270358830))) (.seq (.seq (.w4 224831571578915717 116181788153421326 125190396204878782 136308649210089470) (.w4 136349932490526774 241439351254227993 197817150712911486 215824792277198378)) (.seq (.w4 207523463370182470 257768197252683534 241439359733927746 104640227472903050) (.seq (.w4 347701553683309458 206397567729080046 343755522355303926 40751541022955726) (.w4 202881763187556354 160656731832555134 169523254757233134 164738412149936702))))) (.seq (.seq (.seq (.w4 165442060940939846 166708625321824930 165301297681470086 163049557995885242) (.w4 161361683090969330 159671922696065798 157701640807322402 156153562793448266)) (.seq (.w4 154605493369639790 153057441125831578 151368651393799130 150805761721308182) (.w4 183033744458323010 149257722367643806 95494927949432738 148131891051041586))) (.seq (.seq (.w4 272544234502163370 200766543462995090 176283292850263158 148412979636671334) (.w4 206538571514320658 197812872997049854 187261718903592726 209212059789628646)) (.seq (.w4 202595310514937738 122517887225894190 208226523722096538 62420431693911686) (.seq (.w4 99152268764974122 109426951372998786 144048639839374890 202595877376561142) (.w4 139931588528246130 146019424233786142 101944358 0))))))))
def a25 : List (Nat × Nat) := [(1782,24299003610893126866733884210173250251778840158214),(813,191583959019224672756506962989039200115921583839379528),(59,708125581043715303540936327179),(43,292764214429458457),(389,253699147648409179759801282959864987053902994214199301),(710,348491185451047816933799271728826752294970),(1403,98740569112255523210326318365027687888982431496840684933426053130),(2298,7068240966580287631377462024980403201919890940383110533947373780983742469),(960,38732603598979877374653642392621997665247121571856),(1008,582603459300126456586206365314519184867372),(88,5843184539998198240572684437971610104632557573),(124,212525814441603985897999598053974223836565597833052165),(1000,1116991671688093748),(711,344407298587498142074042896047923423739983),(750,5342808236543747746036981676502870069962179487621523717470987205515886208926431313936),(947,5342802676487863189605328309867185523436395025522153461709917946463154351730617221136),(1715,8113518499351919082818660630626320),(977,359215182618922061194380838210775687962981375605571600),(979,2937236832985072168728823561616002823435135664784912658206991426279045825585787119401649012146192),(1259,91746973766022731520414988930589048902365282071453319573195112453),(777,13228157063480014524504623322081219478485336139290128050701477766183468349191537080025225089947400842592125124624)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 137858724413246501 213009961993702834 280709800480539106 123075756298274326) (.w4 211890642001139586 31174292130434378 33996622755335522 3166711611064818)) (.seq (.w4 204568190840280754 118574999705554190 6122486647688554 19211725912872574) (.seq (.w4 122512333898319502 40321314225201050 40744724797522394 53129232967204866) (.w4 634098271191046 193309131716101238 126033038728922235 140286274254212918)))) (.seq (.seq (.w4 136589561491689193 202595894515665850 199501482389573523 223426954153370338) (.seq (.w4 198269986370686322 219623833617245289 134477090397555066 125612638748479338) (.w4 140248968165003322 290978530542554546 204984270162559738 203020018259793598))) (.seq (.w4 115062858024195710 145175063781903302 223424935460933694 99963262690332018) (.seq (.w4 116217526806189542 134618639873547621 97604993806700342 202595310514939434) (.w4 270148596273024231 125471570513824134 136589999634452426 209632129026165990))))) (.seq (.seq (.seq (.w4 290975575627343378 12036776884770490 33434377139328702 302096628786987886) (.w4 118434215072833730 223431253234090894 190916224959581554 39336808790562102)) (.seq (.w4 203022513638016654 27233925915410906 27937604766991846 634098260057962) (.seq (.w4 213147276399150198 6128263386432290 284220566766945414 59080614673585798) (.w4 43559637963316089 290975574334475662 204984270178295594 203020018177740118)))) (.seq (.seq (.w4 78746062953420483 63129076509251146 105205720101096654 229195438754303722) (.seq (.w4 202595310514933790 320817840473216518 262407385766366146 121111427310488814) (.w4 262373735744083582 147004212967442562 202595310514933270 320817840406629078))) (.seq (.w4 124486150406081474 223431253339868674 126209321431141746 126737632356015393) (.seq (.w4 97605298738105806 97642815264725198 78322471803619529 64390383836142922) (.w4 139967536129706134 342909869064916466 119002112738006534 44269952620233466)))))) (.seq (.seq (.seq (.seq (.w4 121814551802613130 31183960295804234 118434215072827022 5142744625784362) (.w4 16683588125527450 53129232967598094 27940061525114886 634098260057962)) (.seq (.w4 45388190279599222 202592845021910954 39617605157453998 46097426762899342) (.seq (.w4 302059637224964474 118437037021660086 193449508340311594 193311613979787278) (.w4 203020018413012366 204145965529859471 271977118347335339 204990832745449342)))) (.seq (.seq (.w4 6125974247902478 343755410693360558 79032347220481662 61857302357673718) (.seq (.w4 12036777077446902 76634588272724910 127582087370836362 143908469286571494) (.w4 59043428791684994 121111427310488874 190775491593574858 27233213215477146))) (.seq (.w4 120261397128087014 634098260057962 50032527395325046 6128585513703082) (.seq (.w4 46092736469730438 203014679704044430 40039830513849722 28223765741772686) (.w4 13301279677552254 103515946832004751 218357866166421674 229476600108492438))))) (.seq (.seq (.seq (.w4 135009440042913062 121108802993854666 85786282107708970 140530498976816154) (.seq (.w4 305052700259454530 290975575476739882 32021444468999402 203020018153619834) (.w4 207945542590338686 347698306694453002 128534854153606646 139407970617204054))) (.seq (.w4 211887656900431686 204993371169686382 247490461908533358 67346060084582162) (.seq (.w4 104641507368568542 347701553683309458 207523467635922670 50033979033327338) (.w4 118434215072826634 191054836469802538 42995889004021022 5137895620155850)))) (.seq (.seq (.w4 122517805619282298 53129232945848218 215261658526056454 47645543429899034) (.seq (.w4 27804289019215886 263250698182394582 40322151753253190 71612142917246) (.w4 193309131716101222 121955289510221175 32021504700521126 218357930797635206))) (.seq (.w4 222263293884170618 134901072564914554 121110791454789530 197852214897354394) (.seq (.w4 247487691467726633 120121291040301134 203055207003915150 78605050600166901) (.w4 6131858539742942 7090107390410 0 0)))))))
def a26 : List (Nat × Nat) := [(286,713279362792748808663657768307081311600645),(1408,21559635966869448767126235258580123701436037586988),(1456,18782988906770484059749747874444338202507084503622673223507973),(1409,1434583461677974231316410900327618078170631673457240375312),(901,812264666664660458746396328399602775686488943084176752270485307621400),(896,812264666664660458746396328399602775686441899548999958425973790277648),(693,812264666664660458746396328399601611881763984317237596149343766904848),(355,33615965060128384838109374169300030768127284584453),(1450,86441184830804384442195990),(1373,713279363563507612514857932827653524602885),(1405,70453627534032672165290135007459999760),(1442,2292845325533528661139637161305826288697114253092865679382),(1650,1715710565075844891764757683711990223365418741392933937964004840430838047845089935655220768990332503279599621)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 46 then (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d240ec81c0ed519e233b86720cd4163a2c6857b0af1151e2a1053c0a6f133a24ac48d8919122e2450448088e10a61ca439307230cd014f829d051309280e281c4838705ec0bc4164826404c4097812c824e043805b809a010a0124006800c8016 else 0x286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f6) else (if page < 3 then 0x28ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436 else (if page < 4 then 0x296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b9476 else 0x29ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6))) else (if page < 8 then (if page < 6 then 0x2a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f6 else (if page < 7 then 0x2aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b9536 else 0x2b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb9576)) else (if page < 9 then 0x2bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b6 else (if page < 10 then 0x2c6c58d4b1a16332c6458c4b18162e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f6 else 0x2cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c1637)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c1677 else (if page < 13 then 0x2dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b7 else 0x2e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f7)) else (if page < 15 then 0x2eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c9738 else (if page < 16 then 0x2f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc9778 else 0x2ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b8))) else (if page < 20 then (if page < 18 then 0x307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f9 else (if page < 19 then 0x30f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839 else 0x317262dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d1879)) else (if page < 21 then 0x31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba else (if page < 22 then 0x327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa else 0x32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0x337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd0999f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b else 0x33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc) else (if page < 26 then 0x347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc else (if page < 27 then 0x34fa69f0d3d9a7a34f269dcd3b1a7534e869ccd391a7134e069bcd369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c else 0x357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e))) else (if page < 31 then (if page < 29 then 0x36006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0 else (if page < 30 then 0x36806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b01 else 0x37006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b41)) else (if page < 32 then 0x37806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b81 else (if page < 33 then 0x38027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f2cde51bc937906f1cde31bc537886f0cde11bc1 else 0x38827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c02)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x39047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c42 else (if page < 36 then 0x39847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c83 else 0x3a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc3)) else (if page < 38 then 0x3a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d03 else (if page < 39 then 0x3b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d43 else 0x3b847704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d83))) else (if page < 43 then (if page < 41 then 0x3c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc3 else (if page < 42 then 0x3c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e03 else 0x3d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e44)) else (if page < 44 then 0x3d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d687accf591eb13d607abcf571eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e84 else (if page < 45 then 0x3e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec6 else 0x3e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f08)))))) else (if page < 69 then (if page < 57 then (if page < 51 then (if page < 48 then (if page < 47 then 0x3f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f49 else 0x3f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f89) else (if page < 49 then 0x4010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc9 else (if page < 50 then 0x40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201a4032805d00b20154028804d00920114020803d007200d4018802d0052009 else 0x41188229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c))) else (if page < 54 then (if page < 52 then 0x4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d else (if page < 53 then 0x421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e941d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd else 0x429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e)) else (if page < 55 then 0x432286410c7a18e431a86310c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bca17742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f else (if page < 56 then 0x43aa87510e9a1d243a287410e7a1ce439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686850d0219f433c86750ce219b433486610cba196432a86510c9a192 else 0x442c885510a221344248845108220f441c8835106220b441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d6)))) else (if page < 63 then (if page < 60 then (if page < 58 then 0x44b4896512aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217 else (if page < 59 then 0x45408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26b44d489a5134226744cc8995132226344c4898512fa25e else 0x45c88b8d17122e145c08b7d16f22dd45b88b6d16d22d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af515e22bb45748ae515ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab115522a945508a9d15322a545488a8d15122a1)) else (if page < 61 then 0x46588cad195232946508c99192a32446468c89190a320463e8c7918ea31c46368c6918ca318462e8c59189a31246228c41187a30e461a8c31184a307460c8c15182230346048c0518022ff45fc8bf517da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e6 else (if page < 62 then 0x46ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35d46b88d6d1ad235946b08d5d1aa235346a08d391a6a34c46968d251a42347468c8d151a2234346848d0519fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32d else 0x476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba376))) else (if page < 66 then (if page < 64 then 0x47ee8fd91faa3f447e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3cf479c8f351e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6 else (if page < 65 then 0x487090dd21b2435486890cd2192431486090bd217242d485890ad21524294850909d21324254848908d21124214840907d20f241d4838906d20d24194830905d20b24154828904d2092410481e9039206a40c48169029204a408480e9019202a40448069009200a40047fe8ff91fea3fc47f68fe91fca3f8 else 0x48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a4454888910d2212441488090fd21f243d487890ed21d2439)) else (if page < 67 then 0x497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a else (if page < 68 then 0x49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497a92f125da4ba else 0x4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a089409280a50049fc93f527e24fb))))) else (if page < 80 then (if page < 74 then (if page < 71 then (if page < 70 then 0x4b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225624ac295792aea55b4ab495652ac25574aac95552aa25534aa495412a7a54e4a9a95312a5a54a4a9295152a1a5424a82950129fa53e else 0x4b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c42587) else (if page < 72 then 0x4c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c7 else (if page < 73 then 0x4c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c34986530c26174c2c985530a26134c249845308260f4c1c9835306260b4c1498253042607 else 0x4d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a648))) else (if page < 77 then (if page < 75 then 0x4d909b1d36326c54d889b0d36126c14d809afd35f26bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a688 else (if page < 76 then 0x4e109c1d38327054e089c0d38127014e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ed4dd89bad37526e94dd09b9d37326e54dc89b8d37126e14dc09b7d36f26dd4db89b6d36d26d94db09b5d36b26d54da89b4d36926d14da09b3d36726cd4d989b2d36526c9 else 0x4e929d213a3a7464e8a9d113a1a7424e829d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e4e5a9cb1395a72a4e529ca139327254e489c8d39127214e409c7d38f271d4e389c6d38d27194e309c5d38b27154e289c4d38927114e209c3d387270d4e189c2d3852709)) else (if page < 78 then 0x4f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e053c0277f4efc9df53be277a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624eba9d713ada75a4eb29d613aba7564eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a else (if page < 79 then 0x4fe09fbd3f727ed4fd89fad3f4a7e84fce9f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e627cb4f949f253e427c74f8c9f153dfa7be4f789ee53dc27b54f629ec13d427a14f3e9e793cea79c4f369e693cca7984f2e9e593caa794 else 0x5060a0bd417282d5058a0ad41528295050a09d41328255048a08d41128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f1)))) else (if page < 86 then (if page < 83 then (if page < 81 then 0x50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f50bca17542e285b50b4a16542c285750aca155427284d5098a12d4252847508ca11542228425082a10141f283d5078a0ed41d28395070a0dd41b28355068a0cd4192831 else (if page < 82 then 0x5174a2e545c28b7516ca2d545a28b35164a2c545828af515ca2b545628ab5154a2a545428a7514ca29545228a35144a285450289f513ca27544e289b5134a26544c2897512ca25544a28935124a245448288f511ca235446288b5114a2254442887510ca21544228835104a205440287f50fca1f543e287b else 0x51f4a3e547c28f751eca3d547a28f351e4a3c547828ef51dca3b547628eb51d4a3a547428e751cca39547228e351c4a38547028df51bca37546e28db51b4a36546c28d751aca35546a28d351a4a34546828cf519ca33546628cb5194a32546428c7518ca31546228c35184a30546028bf517ca2f545e28bb)) else (if page < 84 then 0x5274a4e549c2937526ca4d549a29335264a4c5498292f525ca4b5496292b5254a4a54942927524ca49549229235244a485490291f523ca47548e291b5234a46548c2917522ca45548a29135224a445488290f521ca435486290b5214a4254842907520ca41548229035204a40548028ff51fca3f547e28fb else (if page < 85 then 0x52f6a5e94bc297752eca5d54ba297352e4a5c54b8296f52dca5b54b6296b52d4a5a54b4296752cca5954b2296352c4a5854b0295f52bca5754ae295b52b4a5654ac295752aca5554aa295352a4a5454a8294f529ca5354a6294b5294a5254a42947528ca5154a229435284a5054a0293f527ca4f549e293b else 0x5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d2a9a45346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990531ea6394c6a98c5316a6294c4a988530ea6194c2a9845306a6094c0a98052fea5f94bea97c))) else (if page < 89 then (if page < 87 then 0x53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d553a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc else (if page < 88 then 0x5492a921523aa46548aa911521aa425482a8f151daa3a5472a8e151baa36546aa8d1519aa325462a8c1517aa2e5458a8ad514aa27544ca8955122a235444a88550faa1e543aa87150daa18542ea85950aaa145426a849508aa10541ea839506aa0c5410a81d5032a055408a80d5012a015400a7fd4ff29fd else 0x5584ab0555daab9556aaacd558aaaf555caab55532aa45546aa8954faa9e5536aa6954a2a93551aaa29544aa88550caa11541aa8054f0a9d5539aa7054dea9ad533aa6654caa991531aa6254c2a98152faa5e54baa97152daa5a54b2a96152baa5654aaa951529aa5254a2a941527aa4e549aa931525aa4a)) else (if page < 90 then 0x618ccd815f22e015bc0c42d9bbad7564b2c42969a33486594b8496a4ac736258d039a64ae745b3eaef98deb2975e0ab199785ada359a0d2297c12e6f6640d409929ad3b6470c72568daedd69f6bb4da2ab4f364c4d1756b3ad7b68e0ca19912b2bc6740d1e572a314b66d4d3fd56baad655aaab41567aac5 else (if page < 91 then 0x5d88c301877b0bf58bac7c97032f275e5ebbfd702acc456d4ade97363235649ccd89a1c342861f0baf1917b4e3661cb2d95f9b0a65dd6b2f961eb0a86972c6096eb2bea61a8ca2d86734ce5706b8d569ab2645a18b86d6722c25676cc6dd8f430cf5a84af7d64631af577ed18d6292df15946ca7989db3fe else 0x6362c38585e309c61d2b2896fa2ebf)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11071 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-11071)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 8, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5832) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2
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
