import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3a00e603700da03640d703580d503480d1033c0ce03340c803140c4030c0ba02c80af02b00a702940a2028409a0254094024c0920244090022808901b406c01900630188061017805d017004b0128048011c0450110043010003e00f003b00b002b009c024006c01a00640180058014 else (if page < 2 then 0x6b01a9069419706541940648191063c18e063418c062c186060818105d016d05b0164058815e05741570544150053c14e053414c052c14505101430508141050013f04f813b04e813904e013704d813504d013304c812f04b812d04b012a049c1260490123048810b04281080404100 else 0x98c2620984260097825b0964258094824e08f823c08ec23908e023308c022f08b822a0864218084420f083420c082c205080c20107fc1fe07f41fc07ec1fa07e41f807d81f407cc1f207c41f007b81ec07ac1ea07941e307801cb07281c907201c707181c507041bf06f81bd06dc1af)) else (if page < 4 then 0xbe42f70bd82ee0bac2e70b802d80b5c2d50b4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c40ad82b40ac42b00ab42ac0aac2aa0aa42a80a9c2a40a882a10a8029f0a7829d0a5c2950a4c2920a3828d0a2028109c427009bc26e09b426b09a826909a02670998264 else (if page < 5 then 0xf1c3c60f083b90ee03b70ed83b30ec83b10ec03ad0eb03ab0ea839e0e7439c0e683990e5038b0e283890e203870e183790ddc3760dd43700db836d0db036b0da43680d883610d8035e0d443500d3834d0d083410cf43310c943240c583140c4c3050c103030c083010c002fe0bf42fc else 0x122048311f047a11e447811d0461116c45a116445811504531148451114044e113444c112c444110843b10e843910e043710d842f10ac420107041b105840c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f20fc43f00fa43e70f983e30f7c3dd0f703ce0f2c3ca0f243c8))) else (if page < 9 then (if page < 7 then 0x148c522147c51e147451c146c51914605171458515144c512144050e143450c142c50a1424507141850514104ed13b04eb13a84e913a04e613904e313884d813544d4132c4c213044c012f84bd12f04bb12e04b712d84b312c84b012bc4ae12a04a6128c4a2125c49612504931238489 else (if page < 8 then 0x18005fe17ec5fa17e05f717cc5f217a85e9175c5d517485d117405cd17205c317085bb16d85b516cc5b216c45ad16a85a916a05a0167059a165c5901614583160458015fc57e15f057815dc5761590560157c55d1548550153854d1518541150053f14f853d14f053b14e853914e0537 else 0x1ab06ab1a9c69f1a7869a1a586951a506921a386891a1068319d067219b06671994664198c662198465f197865c196c65a1964658195c6561954654194c652194464b192864919206471914644190063318c863118c062f18b862d18ac62a18a4628189c62518906211860615183460c)) else (if page < 10 then 0x1e547941e487901e3c78e1e2c78a1e247881e147841e087731dc076e1da87691da07661d947641d7c75c1d587551d507501d107431d0073f1cf873d1ce072a1ca47281c8071f1c747161c547141c4c7121c4470f1c2c7091c207071c187051c0c6fe1b306cb1b006bf1af86bd1ad06b1 else (if page < 11 then 0x211483520d082b20a882920a0827209882520908232084820207c817204480e2028809201880220047fd1ff07fb1fe87f91fe07f71fd07f31fc87f11fc07ef1fb87ed1fb07eb1f987e41f887de1f6c7d81f547d41f487ce1f307cb1f147c41ef47bc1eec7ba1ee47a31e7879c1e5c796 else 0x259896525909632578954254094f253494224f493824bc92e24b492b24a891e247491c246c91a2464918245891224108ff23f08fb23e88f923e08f123c08ed23b08eb23a88e423888da235c8d423388cb22f08bb22b08ab22a48a822648972250890223088a22148832208881215c846)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x28a4a282888a212848a112840a0f2838a0d2830a0a2820a0627e49f427c09ed27b09eb27889e127789db27689d927609d527509d0273c9c226f89ba26e49b726d89b026a89a5268099f267899d267099b2668998265c9962654994264c98225f497c25ec97925bc96e25b496c25ac96a else (if page < 14 then 0x2a14a842a0ca812a00a7f29f8a7d29e8a7929e0a7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592944a4e2930a462914a432908a412900a3f28f4a3c28eca3928e0a3628d0a3328c8a3128c0a2f28b8a2c28aca2a else 0x33bccee33accea33a4ce63394cda3364cd63354cad32b0cab3294ca4328cb312cc0b2f2cb0b2a2ca4b282c94b232c88b212c80b1c2c6cb1a2c54b142c4cb102c3cb0e2c24b032bfcafe2bf4af82bdcaf32bc8af12b38acd2b30ac52b10ac32af4abc2aeca8f2a38a8d2a30a8b2a1ca86)) else (if page < 16 then 0x3738dcd3730dcb3718dc53704dc036f4dbc36ecdb836ccdb136b4dac36acda8369cda33684d7435ccd7235bcd6e35b4d6c35acd68359cd663594d64358cd5f3578d5d3564d58355cd54354cd493510d433508d3f34f8d383454d14344cd053410d0033f8cfd33e4cf833dccf633d4cf0 else (if page < 17 then 0x3dbcf6e3da8f683d8cf623d84f5d3d70f5b3d5cf563d44f443d0cf423cfcf3e3cf4f3c3cecf383cdcf363ca8f293c94f243c80f1f3c6cf1a3c58f153c20f073c0cf023c00efc3becefa3be4ef83bccef23bc4eee3bb0ee83b70edb3b68ed73770ddb3768dd73758dd53750dd33740dcf else 0x406101740490114015004400d0003ffcffe3ff4ffc3fe4ff83fdcff63fd0ff03fbcfeb3fa8fdf3f78fda3f64fd73f4cfd13f40fcf3f28fc93f20fc53f10fc33f00fbf3ef8fb33ec8fae3eb4fac3eacfa73e98fa53e78f9d3e70f973e58f923e44f7f3df8f7a3de0f773dccf723dc4f70))) else (if page < 21 then (if page < 19 then 0x432d0c543110c343050bd42e90b942e10b342c50ad42ad0a9429d0a54285087421908541f907d41f107941e107741d107341c907141a906941a10654191060417d05e417505a4165058415d05641290494121044410d04240f903d40f103b40dd028409d0264089020407d01c4069019 else (if page < 20 then 0x47391c747151c246e51b746cd1a9469d1a3466d199465918d462d188460117e45e517545b916c45ad160457915c454514f453914d452513644d513344c512f44b51284499124448d11b4465117445910f443510a442110643fd0fe43f50f543c90f043b90e743990e443890d0433d0cd else 0x4a912a34a892a04a692984a5d2954a4528d4a212874a1528149f127649d527449c126a499926349892604961253494924e4935246490d242490523f48e923948e12364891221487d21c4865212484520f482d208480520047fd1fe47e91f647c11ee47b51eb47a11e1477d1db474d1d1)) else (if page < 23 then (if page < 22 then 0x4fb13eb4fa93e84f9d3e64e3537d4dc93714da93644d8d35c4d593524d253484d1133f4ced3394ce13374cc132c4ca53284c8931f4c753164c4d30e4c253084c092ff4be92f94be12f54bbd2e94b9d2e54b852d84b5d2d64b512d14b2d2c84b192c44af92b94ad92b44ac92b14aad2a7 else 0x51614575159454514d452514544f513944b510143d50f143b50e943950e143550d143350c943150b542c50a5428509d4265095424508d4225085420507541c506d41950514135049411504140c502d40a50254085019405501140250054004ffd3fd4ff13fb4fd93f54fd13f34fc93f1) else (if page < 24 then 0x53554c953214be52ed4b952e14b752c14af52b94ad52b14ab52a94a952a14a752994a552914a352894a1527949d5269497525949552514935245490523d48e52314865215484520d482520547c51ed47a51e147251c547051b946d51b146b51a946951994655191462518145f517945d else 0x570d5bf56f55bb56d55b256a95a9568d59b5655590563958c5621583560957e55ed57755d556f55b956a55995595559554551d545550553d54f153a54c152d54a1527548952154795175459514544d512543d50d542150554094fa53e54f753cd4f053ad4e353814df53754db53614d7))))) else (if page < 38 then (if page < 31 then (if page < 28 then (if page < 26 then 0x5bb16e45b856dc5b696d85b596d55b3d6cd5b296c95b196c55b016bd5aed6b95add6b15aad6aa5aa56a45a8d6a25a8569f5a7969d5a6d69a5a5d6935a4968d5a2168559e967859d566d5991660596d65a592164558f162c58a16265861612582160458095f957c55f057815d0572d5ca else (if page < 27 then 0x5ecd7b05ebd7ad5ea97a75e997a25e7179b5e4178f5e257875e157845e097805dfd7785dd97735dc176e5dad7695d917625d8575f5d7575b5d697585d557545d3574b5d157435d0573f5cf573c5ce97395cd97325cc172e5cb57195c6170e5c297035c016ff5bed6fa5bd96f55bc56f0 else 0x62ed8ba62e58b862d98b362c98b162b98a662958a2622d88a620d87f61ed87561c9868618585d616585160f983d60ed83860d982e60b582c60ad82a6091823607581c606d819605d8156051812603d80b602980960058005ff57fc5fe57f85fd57e85f997e55f7d7cf5f317c45f097b7)) else (if page < 29 then 0x67999e4678d9e167799db67619d5674d9d267459d0673d9c9670d9c266f99b766d99b466c59b066ad9a966999a4668199b6665997665599266459836601970657d957655194a6521944650193c64e193664c192c64a9929646d915644590c63f58fb63d18df63758d863458cb63198c5 else (if page < 30 then 0x6b41acb6b15ac36b09abb6ae1ab06aadaa56a7da9e6a71a9b6a5da966a4da926a3da8e6a01a7c69e5a7469cda7269bda6d6999a5d6971a5b6961a546945a4a6925a456911a436909a4168d5a3468c5a2f68a5a246845a0e6825a086809a0167fd9f967dd9f467cd9ed67b19e967a19e7 else 0x6f49bd16f39bc86f0dbbf6ef9bb36eadbaa6e9db9d6e6db976e45b906e39b8c6e29b876e05b806de9b786dddb756db5b696da1b676d99b656d85b5a6d65b566d51b4f6d31b4b6d19b456d11b406cf1b336cc5b2c6ca5b206c49b0b6c29b096c1db046bf1af66bd5aee6b91ad86b49ad1))) else (if page < 34 then (if page < 32 then 0x72e9cb772d9cb572cdcae72adca87299ca57291c9c7265c977245c8e7225c887205c8071fdc7871d9c7571d1c7371c9c7071a9c657191c5c716dc537149c517141c4c711dc467115c3f70f5c3070b5c2c70adc287099c1b7061c147031c09701dc066ff5bf36fc1be16f81bdf6f65bd6 else (if page < 33 then 0x75fdd7875ddd7275c1d6f75a9d6975a1d677591d627579d5b7569d577555d537541d4d751dd467509d2b74a9d29748dd217481d1f746dd177451d137449d11743dd0d7429d067415d037409cff73e5cf473c5cef73a9ce973a1ce4738dce27375cdb7369cd97341ccd7315cc37305cbd else 0x79c9e7179c1e6b79a1e667995e607979e537941e497915e3e78f1e3778d9e3278c1e2d78b1e2a78a5e277895e237889e1e7871e1b7861e167849e10781de037801df577a9de87799dde7775ddc7769dd0773ddc9770ddb576b5daa76a5da4767dd9e766dd8d762dd897621d84760dd80)) else (if page < 36 then (if page < 35 then 0x7d9df667d85f5f7d79f5d7d71f597d4df487d1df427ce5f377cd1f327cc1f2b7ca5f257c91f217c7df1d7c69f197c5df117c31f037be9ef87bddef67bd1eee7bb5eec7b65eca7b25ec67b15ec07af9eb97addeb37ab9ea57a7de9a7a61e967a55e927a29e887a19e837a01e7e79d9e75 else 0x81b2069819a0658192061818205b815e055814e051812e047810e03f80f603180c202b8092023808201e805e0167ffdffb7fe1ff77fd9ff07f8dfde7f65fd77f49fd17f41fcd7f2dfc97f1dfc67efdfbd7ed9fb27ebdfae7eadfa67e81f9b7e69f997e55f8a7e21f7f7df5f777dd9f68) else (if page < 37 then 0x85fe17e85f617685d217085ae165857a15c8552152853e14e853214a851e14084fe13884ce12f84b6115844610f843a10884120f783960e283560cc832e0c8830e0c182fe0bb82ce0b182b20ab82aa0a78296098825608c822e087820e07e81f607c81ee07a81e207781da07481ce071 else 0x8a922948a4e2918a3e28e8a1627889c627089ba26c89a2264898e2628952250891e23c88ee23988de23388ca23188be22e88b622c88aa22988a2226884e211883e20c880a20187ea1f987da1f387c61ef87a61e6878e1e0875e1cb87121c186f21ba86961a4866e19a86661978642188)))) else (if page < 44 then (if page < 41 then (if page < 39 then 0x8eae3aa8ea23a48e8a39f8e763928e2a37e8dee36e8daa3638d8a3608d7235b8d6a3578d4e3528d423498d1e3468d163438cfa3398cd23338cc63308cbe32e8cb23278c7a31d8c6e3188c222fd8bf22f98bbe2ed8b822dc8b6e2d98b5e2d68b522d38b4a2c58b0a2bf8aca2ae8ab62a9 else (if page < 40 then 0x93664cf93364cc932e4c993124c293024b692ce4b0928a491923e48e921a48491f647c91ee47a91c647091b646c91ae46a918e4629172457915a455913e448911e44090ea43690d242a9092422907e4199062417905a415905240e8fce3e68f563c38ef63bb8ee63b88ed23b38ec23ac else 0x987e61e986e617982260097fa5fd97da5ef97b25e497325c697065ab969e5a4968e5a2968659d9666596963a58d961e57c95de56c958e55e9562553954a551954254e9512543950253f94f253294b652a949a520947e51d945e5149446510943e4fd93e64f393c64e693924e293764da)) else (if page < 42 then 0x9cba7289c9a7249c867209c7670e9c366ff9bfa6f69b4a6c99b166c39afe6bb9aea6b99ae26b69ace6b09aae6999a626959a3e68c9a1e68499fe67e99ee67499ca67099ba66d99b266b999e664998a65f997a65d994664c992664898f663c98ea63798ca630989a62598926239886620 else (if page < 43 then 0xa1a6860a172859a15a854a14a84fa13684ca12e84aa116844a10683da0ee836a0ba82da0b282ba0aa824a06a819a05e815a052813a04a80ca01e8029ffa7fd9fea7f59fbe7d49f327ad9e967a49e8679f9e527929e1a7799dde7769dbe76e9dae7689d967639d5e74e9d127429cfe730 else 0xa7569d3a72e9c6a6ba9aaa66a98fa632987a60a97ca5ee975a5ca96fa596963a55e951a50a940a4e6937a4da92fa4b6921a47e91ea45e916a43e90ea3e28f0a3be8eda39e8e6a38a8e1a3828dda36a8d1a3368cca3268c5a2fe8b9a2d68b4a2ca8aba29a8a4a28288fa22a87fa1f2873))) else (if page < 47 then (if page < 45 then 0xaa96a9aaa66a97aa5aa95aa4ea92aa3ea8daa2aa7ca9eaa76a9caa71a9c2a6ea9aea66a992a5fa972a58a936a49a922a46a90aa3ca8dea32a8c2a2ea8aea2aa89ea25a892a20a87ea1ca852a11a83aa0da82aa09a8169fea7f69fca7d29f2a7c29eea7b69eca7aa9e7a7869dea7769da else (if page < 46 then 0xae36b88adeab76add2b6fadb6b6bad9eb62ad86b60ad72b54ad4eb51ad42b47acfab3dacf2b32acbeb2dac9ab25ac8eb20ac6eb14ac4eb0eac32b0aac22b02abfeafbabe2af3abc6aeaab92ae2ab86adeab76adcab66ad8ab4aad1ab32ac9ab1aac5ab12ac1aad2ab2aaaaaa9aaa2aa7 else 0xb2d2cafb2b6ca3b276c88b1c6c70b1aac65b152c45b112c43b10ac3eb0eec3ab0dec33b08ac1eb076c1cb06ec0eb02ac07b01ac05afe2bf4afcabf1afb6be8af96be4af7ebd8af5ebd2af46bd0af3abc7af0ebc1aefabbdaee6bb8aed2bb0aebebaeaeaebaaae9eba2ae86b9eae6ab98)) else (if page < 49 then (if page < 48 then 0xb5aad69b5a2d67b57ed5cb566d58b552d53b54ad50b53ed4eb536d49b51ed44b50ad40b4fad38b4ded36b4d2d32b4c6d2bb4aad23b482d1bb466d14b44ad10b436d0ab426d08b41ed05b40ed02b3fecfdb3f2cf3b3c6cedb372cd4b34ecd2b346cd0b33ecceb332ccbb32acc2b2f6cb8 else 0xb7e2df6b7cadebb79ede6b78ede2b782ddfb76eddab766dd7b756dd2b73adc6b70adc1b702dbfb6fadbcb6eedbab6e2db7b6dadb1b6badacb6aedaab69ada5b68eda2b67ed9eb672d9bb662d96b652d92b642d8eb632d8ab612d83b60ad81b602d7eb5e6d78b5dad75b5c2d6fb5bad6b) else (if page < 50 then 0xb9e2e77b9cee72b9c6e70b9bae6db9aee6ab9a6e68b99ee65b992e62b97ae5cb96ee5ab966e54b94ee52b946e4fb93ae4cb92ee48b91ae44b90ee3fb8fae35b8cae30b8bee2eb89ee26b896e24b88ae21b876e1cb86ae19b856e13b842e0fb82ae09b81ee04b80ae00b7f6dfcb7eedf9 else 0xbc32f0bbb4eea5ba8eea2ba86ea0ba7ee9eba76e9cba6ee9aba62e97ba5ae95ba52e93ba4ae91ba42e8fba3ae87ba16e84ba0ee82ba02e7fb9f6e7c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3234 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 34, refAt (3200+i.val)<12045 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3234) : refAt i<12045 := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := inPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := inPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := inPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := inPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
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
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases he25_38 : i<2432
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
        · by_cases he25_26 : i<1664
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
      · by_cases he31_34 : i<2176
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
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
    · by_cases he38_44 : i<2816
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
      · by_cases he44_47 : i<3008
        · by_cases he44_45 : i<2880
          · have h := inPg44 ⟨i-2816,by omega⟩
            rw [show 2816+(i-2816)=i by omega] at h
            exact h
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases he49_50 : i<3200
            · have h := inPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6991, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3234) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6991, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63556125120082565 122796497346301102 328559743400226366 126315737739635962) (.w4 168824781507867078 126737898634548770 164877122281341838 454103347134279934)) (.seq (.w4 348548469875880502 222802903544446 442422126606225266 123791593973023646) (.w4 210057103204494322 199368454289954662 442455550042246602 289709217143784465))) (.seq (.seq (.w4 240877234342396714 69888603455033090 159679391737645158 264663102662586654) (.w4 70159959467691286 370362307815081742 108582127320902066 454934573617189454)) (.seq (.w4 50736842080724658 453530346956590610 423843026145970018 452265071060660218) (.w4 453568258408781346 122230914864582381 157133489538018850 105486296661986934)))) (.seq (.seq (.seq (.w4 92677871844395078 71438133164050574 199359804263959946 234682726856623986) (.w4 257767347908582346 70300705569445842 63826407648070718 83811736363011166)) (.seq (.w4 400758032244214514 449167355621738850 124063955436253654 213442246280423202) (.w4 287881837601167286 71698346741254 353692748809570 48906292286784874))) (.seq (.seq (.w4 210904074982990126 168821049181148702 125898795148842530 113372097130761194) (.w4 134478056789313310 146297025246989266 2745607456751742 209773201527607802)) (.seq (.w4 74523719270436591 77056603178736550 206116346084526062 236938500293560355) (.seq (.w4 90322138004000630 129693476136229021 425531906117410310 76356635194490962) (.w4 83953311330281038 84525091890858738 73267570164959506 448886095374520046)))))) (.seq (.seq (.seq (.seq (.w4 210762023234112490 108299544027009726 206116337573110054 48765550457061646) (.w4 298857553319232678 127026338951564794 89872472192520586 13313327089782534)) (.seq (.w4 84517116059389330 433971275925228154 162063888620651638 168821019163954834) (.w4 126320681216972322 60587637223527966 126883966160797706 254359412856259838))) (.seq (.seq (.w4 81700691122261394 127584651561471314 454099292679638854 389220280907793202) (.w4 67067815083061854 333059121194142726 4856922964559062 48765550508967118)) (.seq (.w4 298857549024134674 199220351048551958 199359804264879642 107316176997254398) (.w4 400716483417411010 73256871441664634 61439513736973550 123920314178014746)))) (.seq (.seq (.seq (.w4 293238142762550438 210762023302010394 361771797795772266 206116337573104646) (.w4 4861956859177266 125898803742310410 376265066104662567 416937302587153730)) (.seq (.w4 207242469357851138 433968302769015558 115900917672939158 94649433645460030) (.w4 107313612691932690 361771797795775730 213434725775772678 390056691439406831))) (.seq (.seq (.w4 147004036778635674 236931697025550690 153057063028065398 379643478801977854) (.w4 298857544729034890 209776860815625722 295173284386902718 295233292595962234)) (.seq (.w4 270990950858687205 154742524181421250 244684070043718138 123785031442699998) (.seq (.w4 391711719411748374 295483298162083510 207659493402548542 126878700831058170) (.w4 165337439862202510 165303646989389549 50173445302062482 73968590461809246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 375559918369311814 213580440844831854 199220351048554418 40180636873594394) (.w4 138419075888122902 146302703123771438 165332406307455606 61436855126138785)) (.seq (.w4 370918446045400602 138419784482496026 152218488244994678 361771797795769974) (.w4 63264952116381554 63546392716847538 126881359269144862 222297532558905715))) (.seq (.seq (.w4 63264484284897726 63545409162258866 165337877962238238 633917867634505) (.w4 395542799465783694 199368454289954662 425568662150394086 127579759688098293)) (.seq (.w4 369370582741495614 263256878717015742 441426454471575906 285208301957099998) (.w4 210901205973011794 102388569516085950 83679898006392022 126886217023162126)))) (.seq (.seq (.seq (.w4 370774860946542014 453530411368393254 395837120710914614 432140975806688234) (.w4 121669712853766515 217945600800528910 204849652878084238 84520895514349434)) (.seq (.w4 356993882846333562 131242653688736314 73959596868309694 63264514010843106) (.w4 83670758322416050 213434919048644366 75367268298559999 146298799167707478))) (.seq (.seq (.w4 416937963926785886 152212543938572334 213434485069254262 263957833538439026) (.w4 88184476168728998 204848458985572506 67063992574347574 63545529421334474)) (.seq (.w4 70621548299102494 70583791446855493 108582127007770590 332778045796320786) (.seq (.w4 83672034013286770 63545958912559218 375569290228860678 423843026145978918) (.w4 199368454289960954 440451810539018162 371030790842289670 214560539686934694)))))) (.seq (.seq (.seq (.seq (.w4 421863200718129294 121812271284031018 76071166112767894 39068072712801350) (.w4 63263440233497130 44965629677470362 126177379920455966 17382873015975942)) (.seq (.w4 289721986198613978 292383998631155950 199086365370428402 199359804181124638) (.w4 452261965580670898 31456175166918162 448323124299246570 228207802386919387))) (.seq (.seq (.w4 122233044881312086 416937302595800926 40191447514161418 130257190631047246) (.w4 67067497179716550 131385676094152971 76356738402163214 83951859631327182)) (.seq (.w4 263263106545682766 126314775650568546 67067926704886462 298857544729034890) (.seq (.w4 416972345185865210 76498115688074393 152918511899709486 168827341243093250) (.w4 48765550457067042 131074511062507822 122237932592505334 92964895880579794))))) (.seq (.seq (.seq (.w4 118433442218453806 124765714113825886 265370290728274674 395545204329884798) (.w4 126325083890723826 108299544027009726 103385487166878150 433968242699504258)) (.seq (.w4 416936477946482262 58344740681752842 351845923489278 48485806465943270) (.w4 298865168565339498 207239793552337202 199086365370428402 199368454289954334))) (.seq (.seq (.w4 50739732285429682 440450040842880230 289615720418053638 214567437273471129) (.w4 108867472015959466 131383120851566670 210758243611777722 213575652082782910)) (.seq (.w4 31456175166916466 103374573671460783 429462114412203326 117871144878287202) (.seq (.w4 110551438215153994 341782921117894422 375569290227951942 379643242857963558) (.w4 432147392657697770 213434485333234366 379678337056708534 0))))))))
def a0 : List (Nat × Nat) := [(3222,67707483751280242743418910),(520,5192923329947888850017600025108619),(297,191585055256986346426976324116375556763548006803308590),(2097,316951037030845259914760257543),(1174,23112604124243752121428124853237001348737999659038),(3023,272254474514791114613428545522813267869725),(501,1551070336715865459481831188830935396302780325679061123102),(2697,2687544723821532548173177675488842295084957726)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 448323124242624741 97041240681654823 92679366273475538 143772679566331218) (.w4 125898795525932246 433968217941807074 22170464601313982 92684339160917922)) (.seq (.w4 449841035258563922 44123068971819054 372611337433974178 370774843719355578) (.w4 210758261126539698 143063434535835570 433968217941803086 305870901164970686))) (.seq (.seq (.w4 89864951513817466 119277905867774014 136730780338294778 433967367579566710) (.w4 143063984130172834 395836257358515766 452265071045586702 126325337321444898)) (.seq (.w4 119980943633265094 371068117034011626 143105881691721210 131241369437282217) (.w4 50737730924490715 114642055592742418 375569302826452758 30342743621701602)))) (.seq (.seq (.seq (.w4 43558254793918086 34423310627841014 199219990116376718 210901558209357050) (.w4 213575652082782910 16970027933830590 131100219665327087 62139357077244990)) (.seq (.w4 117032368006305558 370354074414026234 31456767884068646 76070929662150050) (.w4 126325543281692306 199359804378781214 108579490008602546 131381333841481022))) (.seq (.seq (.w4 115900918038505626 131241180617845310 432146529117876822 395828195452465718) (.w4 123083211464749510 210898981377614970 322503907255359414 234682585894293058)) (.seq (.w4 250304588946540990 274199451482655362 131105455115928350 15129879368638258) (.seq (.w4 127156958532275778 122232873308070286 210762667707145162 97743141295691626) (.w4 359094023033785486 63546573136537954 114633997928966430 213575652242425622)))))) (.seq (.seq (.seq (.seq (.w4 110557339476102590 44275776674662150 119277910163131946 432142135550480022) (.w4 395835346593197838 168818472425554402 199224078992749110 129662051188814278)) (.seq (.w4 127156941669604854 19073659862974466 250305379225379534 110551618778367378) (.w4 375569289941550862 127578621282169430 119278176122778022 251570307288469142))) (.seq (.seq (.w4 379650535326813814 423843026145980646 199227596502937594 168821027716277498) (.w4 213575652082790966 59040292620448346 129700064743457510 395832812560784922)) (.seq (.w4 30754918691844550 199220351048559594 452265070839404058 85931542309869090) (.w4 245940876232296862 127159411151538310 233426973903235378 285208164532031118)))) (.seq (.seq (.seq (.w4 251579300766616142 233452262434474406 200911721995248357 23996654760690510) (.w4 70383777154742 59322666007330822 224559781918344838 259034470643467494)) (.seq (.w4 76071165920880990 370774843719091990 50173445376911646 127592378087706106) (.w4 30764681363129254 448323124291505598 210901558199522842 213575652082782910))) (.seq (.seq (.w4 129139580094318450 395556513303964658 129520797993733654 407508169947941238) (.w4 128425486056757654 79730340596747450 63544923874724190 222408784293890)) (.seq (.w4 71849384836664826 44130125803626538 439456675054814094 126876737902817354) (.seq (.w4 199219990115856378 213575652082782910 108873381771151218 452273154140212822) (.w4 117839586820041706 118579672972725470 299676909716442274 380487804872886006))))))) (.seq (.seq (.seq (.seq (.seq (.w4 439911143080922618 122802085239000673 88035218447468850 407656831719377342) (.w4 71431239699990662 361771797795777514 452261965784225714 95775015896812566)) (.seq (.w4 423838623804755542 123076464950020555 19634376499077422 392453386144388798) (.w4 210758282202644850 251572050929455806 433694650082733838 87797079395873334))) (.seq (.seq (.w4 88180044647049569 83672033969113534 79167489407518834 63263440252897474) (.w4 375569290227951942 432138235447423190 108862493993670578 131381368201228742)) (.seq (.w4 251580340150933994 395556513253634086 128401199168565006 123505772806474078) (.w4 182468964741353058 181908767999857706 180642169257792590 179797761506481982)))) (.seq (.seq (.seq (.w4 178953379525235842 178108997543990446 177123873779422418 176279487503078650) (.w4 175435109975528738 174168519665194314 192884621340513654 177412628721505438)) (.seq (.w4 280855043467056750 193726958771308158 48771460506517514 298865168476870370) (.w4 125892713614092594 199219560903939842 210760902307024234 318283076378759986))) (.seq (.seq (.w4 67066616713253642 169382744977119050 171072793132208838 126738117705141114) (.w4 199082095819294114 81429571541862394 195701436857921738 196691933776123334)) (.seq (.w4 289708126270850506 233426398063560438 129129968033402374 448331340565392370) (.seq (.w4 168821053489616286 226061183215546934 122242944835069890 230605339300004258) (.w4 79730340596747842 123077508473096306 432417863618725654 52154700900804906)))))) (.seq (.seq (.seq (.seq (.w4 289710312436072454 434962618827343606 131381600122384598 432146537710819818) (.w4 250166965495336454 213434485069256530 251570307102742454 423843017541234726)) (.seq (.w4 127128261055165018 76776253682942738 339959570089053586 339535734276696370) (.w4 121812301341199658 244253804497407046 63263449033158622 58899225496718350))) (.seq (.seq (.w4 57502725458690902 125891214489882262 344455628089140138 30764114170151838) (.w4 432147392657690046 199219990415740422 168821049191372618 433689088178591266)) (.seq (.w4 21044006584256370 322081742199172074 117877299660918302 124770867201804402) (.w4 91131215592227914 63544975384981806 58482600615289794 439312080693691474)))) (.seq (.seq (.seq (.w4 81847970119746922 432138299935755438 126736155011390406 108581164888032674) (.w4 439456816830155642 20487099259358822 32019692278579206 434962588752356602)) (.seq (.w4 209782160921931990 126317975510782654 452273154140221894 28500437758618602) (.w4 240875941617667726 76072209561625374 129692093387835150 20478423693591466))) (.seq (.seq (.w4 214419896076946 438469837821644438 434962618827343606 67068536424181974) (.w4 379643165551041518 432147392657697770 333061346136624646 199368454289954634)) (.seq (.w4 379688399941605298 164595243641023809 217935876983035966 76353869198729542) (.seq (.w4 64108071509889610 83951859643391310 411172606280275870 125892713509366066) (.w4 120829209379018498 395542794836973490 411213597256263010 0))))))))
def a1 : List (Nat × Nat) := [(3062,735051455812661214171410534434924778815504),(1840,321783110882517301119761653089125759091952118061678608),(2703,5172640919437616700954114411585726),(2697,67707483751280239522193438),(2921,3738396991511376075157009374615788057885186198881514928484647836074956287804941987076166054690846)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126325530555527733 319687135448336438 108873635054422370 353613593247035846) (.w4 65982283665452018 41728830654064029 7530750830910466 340658915232655146)) (.seq (.w4 200768149838572078 31318216805256666 122238112947964058 263259743497295558) (.w4 63827004419941738 199084479830361870 210760794988811806 213434485069256554))) (.seq (.seq (.w4 108860531057170358 353859515799636322 423843017501509458 348550192206917626) (.w4 122948036979134090 371029489403242178 432422257403572358 84523146205268234)) (.seq (.w4 349103091620711034 432147392657696578 453533069964161478 36215004605916850) (.w4 197254033417111254 196968130399770610 164736505215260110 199219990028825122)))) (.seq (.seq (.seq (.w4 381580505826266570 195982942020242298 193871819593291190 191619959648359806) (.w4 188664382195963186 185849546526758110 209071150498387086 181064325889463386)) (.seq (.w4 179234674113975306 177545772712530906 346430698607678374 173464265287603062) (.w4 190774916223800114 18374718601630478 5841909303281150 76233694970406))) (.seq (.seq (.w4 200627399241826322 122230910332245578 48767036556383702 305758487918352098) (.w4 287887524224115482 99296223287648558 126317541726424570 361775878043014682)) (.seq (.w4 213434201838923770 210901644094674790 318428843115746682 67066616713253634) (.seq (.w4 170095056712046410 168960515331527382 130956918147585842 448331348893699094) (.w4 157807070663738218 245939867008303874 331792754232069442 205694176569393526)))))) (.seq (.seq (.seq (.seq (.w4 199225187187892722 2755017705854794 102390519266479562 371029330253909206) (.w4 69320679896323858 157847562317924942 13162715530992462 5147834012077458)) (.seq (.w4 633441128350546 355855321292800002 361779395744694766 336714524704452366) (.w4 73958488723358334 76080073635203494 210904075209737998 168821049181148702))) (.seq (.seq (.w4 372603503481270838 63827949335285270 169102610070579498 427353629368592050) (.w4 395552995744222858 341052245469768690 451566013384032258 164734778512713098)) (.seq (.w4 199082125873587414 168821053486994974 22447713330213430 30763220943441546) (.w4 348546674368654314 19185609669945894 17391939641083534 228209567852468478)))) (.seq (.seq (.seq (.w4 63545297731261006 432135396602882334 213434485069256522 336714524704446390) (.w4 336996601238729270 152784384263793642 17632532262103590 343752803775610890)) (.seq (.w4 222270170129047854 341643025497786818 126883768603977994 76072480259642906) (.w4 114633482781525774 213575652242425622 164594393472739595 103378649710792082))) (.seq (.seq (.w4 82836448319181390 76071045632953622 370363896953243998 94929920854396410) (.w4 169109383183926158 126325083638270998 213434485069263302 452270194601564086)) (.seq (.w4 395552995342755506 453538636174134922 355854745766761159 425098101441626694) (.seq (.w4 210057103387460458 355896007920915134 316170497885542853 209773068334342474) (.w4 82861243006784190 341647603877089861 75368655264886082 70159959484734290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103374213130159886 441287426680228878 139129867469656506 336996601071611982) (.w4 130958279469114722 395556551908337330 448323124291513330 213434485333234366)) (.seq (.w4 102961242438473654 342909816677833002 63264071643506118 66501862817467122) (.w4 61300321327745298 96489307329201570 124203885166003110 125475350014922174))) (.seq (.seq (.w4 141795603041684986 102812371293611463 141795603257692154 99997840271551014) (.w4 50745009928113158 413279510875016850 125475350014925806 385694279432506874)) (.seq (.w4 104677335990078318 110981252924255581 105625441460094778 119841246344448942) (.w4 365570018027573238 13162148596747978 22456621185961362 4865826791959146)))) (.seq (.seq (.seq (.w4 205975604233043978 125892988656754990 168821019163956994 30754192978679330) (.w4 96028535704460458 253826316218211774 123366752247978670 311390371288648278)) (.seq (.w4 448332203592453454 30754918745059894 395554790735027370 61295027040067475) (.w4 32873656326096098 77769241607868674 199080064469764974 100000069454862182))) (.seq (.seq (.w4 125475350014922186 76072140869274202 370352639877515950 63274826498770786) (.w4 63827949335292338 340239395910658346 423844628221604442 225720935015328754)) (.seq (.w4 331650732545090977 119848629522861262 124203885384765430 395828015203156842) (.seq (.w4 115619044373900266 63274826498772342 448333110109219250 63827949335293710) (.w4 432140975806687530 344738485875673687 291264536779754898 93101716427055622)))))) (.seq (.seq (.seq (.seq (.w4 50176979918980822 205975604441461278 225545631534885422 332354900987159126) (.w4 436644944734523386 199219990111127394 199359804265011046 258183860953484058)) (.seq (.w4 63264874776432110 63545529424751026 452273759678834974 395554791012905414) (.w4 225714260466675706 331654752634217133 219011133023650 299709322928259566))) (.seq (.seq (.w4 119841293613991330 210764630281883162 124203885233509054 83679898006389610) (.w4 452270302258202382 432146529395356102 102956359910758326 453530385428841382)) (.seq (.w4 60307127509691378 26821686517635486 157984958295380050 411315486997154142) (.seq (.w4 213435279771901374 125475350101953306 102951519386799010 59039961701518358) (.w4 327714111833964678 30757225184040778 442236859972517966 333478820882482894))))) (.seq (.seq (.seq (.w4 333067650921992586 293229930925589354 210760464228882282 102956351307715262) (.w4 75616037886561774 137573074812734122 147004037102637450 299700565225451378)) (.seq (.w4 199359804264874918 125475350101953306 70169099124280766 63546014771382386) (.w4 395554790935046430 356564940265041914 452261965776499142 366806226655054702))) (.seq (.seq (.w4 50739740785320454 333487827735351894 411312188255836654 147006562320850366) (.w4 131381767914848894 67064555249012994 168821049113388950 30754931607410210)) (.seq (.w4 110552494823120042 76070753847019270 340244180364626702 423844628221604442) (.seq (.w4 213582326644681714 349214040398436274 99997814551422214 320539402931316135) (.w4 143764892747767918 143802920604214694 0 0))))))))
def a2 : List (Nat × Nat) := [(2442,28581221426777161214019504369083719697),(3222,8265073700107450949662),(2697,589327468636444171675947376782),(685,371922756634372086709327850912934799286790904426774574),(743,4827770625185665991130130232369291),(2417,180359078347963665976162854974288362757947406764318750),(2666,1557120414577408903800047288949802285880638072820532392016851031801886),(1603,512567628901461190904184684574),(1044,425893386527493776694782984209),(2129,512567628901524241298967871518),(2409,10060701633917521654128568744403104),(1021,18639199169150680317539710153851661148392943651874482924641105538881767928762321620486440858704203901397257748487)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 12740915597348853 2745066207120786 225681708829839294 340244339278154822) (.w4 432147392657425258 250166965263217094 168821053486995274 125475350171955766)) (.seq (.w4 131353645533442650 379643251160327662 356560473685035934 125903463837272858) (.w4 50739693755892622 206116337566683838 102812371270932751 225676889891349014))) (.seq (.seq (.w4 125892988656759330 213434485069256450 258183899540163354 77206286221151726) (.w4 129836588716077198 108872226568608814 126737898665750286 448323124294648718)) (.seq (.w4 395828015203167210 36216498996840306 342066913028670214 124064719883803118) (.w4 71856536130891178 385976502588344482 93240679947635482 70169099124280226)))) (.seq (.seq (.seq (.w4 370352639877515378 372464904763410990 63827949338044310 213441335663995178) (.w4 212225270427642 199368454289956906 126322279287948174 125475350354670022)) (.seq (.w4 269277779986035290 75651277072305606 379786368058596798 258186244923009750) (.w4 102951519376969198 330558002863581911 75651023665696198 133913912994896366))) (.seq (.seq (.w4 18653943121514714 225392897930232362 4296223586198414 121245429990893038) (.w4 289708126278200026 292384002937004142 209776860883523098 126737160023904958)) (.seq (.w4 125475350016099746 76080073635204002 299711783718292238 448323124205924442) (.seq (.w4 432146529369272078 452261965580539830 75622996062833518 71848972851284114) (.w4 385979195540443394 356560473396029786 258183899610942922 375559918350831086)))))) (.seq (.seq (.seq (.seq (.w4 91701775929116786 299711796603456698 453530411275071578 395837120710914614) (.w4 213582326475074538 282115036422900315 68617202906116666 251612814379781190)) (.seq (.w4 246365283588313033 405826080543017310 335878904693460458 8797353635152426) (.w4 59323039627673614 320252220066432646 223139689378682438 2745066388390010))) (.seq (.seq (.w4 250164573015313782 50738916322645834 375559918332880370 63546014759717082) (.w4 432147392568174878 81419959369537462 292384977606086614 168816488012518942)) (.seq (.w4 395543688313385526 395838026648329386 126322279287950866 233667093555130822) (.w4 331647979397652526 251571990932423810 451565072578446474 199219990270510798)))) (.seq (.seq (.seq (.w4 452265070839407866 50739732263278114 126322279287948174 125475350354670022) (.w4 362582633071850074 143907219427895834 93242913500896238 395553094511698246)) (.seq (.w4 126325083890723826 448333109781148214 127023342424335815 126178019623773394) (.w4 14567444647718782 375558574215998094 211125559952442 20346370447443346))) (.seq (.seq (.w4 32591240505786958 423831885028327906 209775301742505978 452265070839404370) (.w4 124214515185030690 258194993710301782 297214471052266990 213434725640382769)) (.seq (.w4 62277453534894351 233562823528742914 267906361241833870 411344323294333030) (.seq (.w4 77761721181605525 70159959758014610 370352631254027170 159950348306819506) (.w4 199224796129069934 213575652082782910 441283371862788890 320923545992895658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48769325729120842 114212060523863398 362612069452556350 119145826854183826) (.w4 142641836153310058 297180497849555214 258185974278980182 395836257427328494)) (.seq (.w4 448323124291514126 168821019241158174 453568254100714038 130230614700527249) (.w4 345028108376022282 68612899674459114 261599111650807302 83534857164492405))) (.seq (.seq (.w4 108299990761539334 153065846353861899 340271904648532198 100138732671143569) (.w4 340242247813765074 285636841046085062 168821019126474570 10916267221521954)) (.seq (.w4 125898803742310410 376265066102826439 428338018390445266 152775575317317906) (.w4 213579522074292554 99293603127306282 213434725775775458 352176794697974)))) (.seq (.seq (.seq (.w4 125898795385292138 138390519768224446 109852367853662414 106612021222780114) (.w4 83951842451457950 354737444664324506 213575652014764618 339366685314715022)) (.seq (.w4 129693476101108122 81711527442984782 207239677604999162 423839662910671878) (.w4 168818459438951402 353884781803017762 453538636238107190 69034957207810255))) (.seq (.seq (.w4 133914316887631278 152211534416908498 446781513353111358 426086703926544738) (.w4 353475617428016790 124061133333659990 285636841046094158 209775632454985546)) (.seq (.w4 229613476507487630 127021667219079478 48765550507664578 298575923752411438) (.seq (.w4 453536939426516474 423844134296695350 403680685500738546 130967028408190798) (.w4 223002280489455082 32725711760073158 10917538842620234 298865168341073930)))))) (.seq (.seq (.seq (.seq (.w4 432146537958936058 199368454289961414 307979193473111986 126325719555443698) (.w4 103659918397479982 213431723535177398 426095899451889859 168828299295271922)) (.seq (.w4 137548865092006454 66505268765339866 432146537994989530 68611503519379910) (.w4 168827551842241606 395556551740437046 223000416863164611 19070640543969098))) (.seq (.seq (.w4 395551428073947138 210768070548074254 375559918449660606 126886217023162126) (.w4 370774860946542014 432144841277380530 452273759394145866 139119353250224323)) (.seq (.w4 434113486705199690 199359804222016850 64820915653250446 375559918366951326) (.seq (.w4 114634461807323486 213575652242425622 281272757992661526 164737098053256902) (.w4 370919936469570118 222022263812598066 108869816792718382 395549516540618562))))) (.seq (.seq (.seq (.w4 110562979116166130 79739248332442766 293229973727545674 210760464228882282) (.w4 126881604069036734 370352639881317774 213434919106192838 452273759394145866)) (.seq (.w4 431010424652339395 19070640543969098 395551428073947138 448323124291514126) (.w4 122095855126648678 164641478913238602 411036318384467293 135184652031700338))) (.seq (.seq (.w4 338547758428793082 84517889019158890 164597155147878026 124770339894528798) (.w4 34562424638347458 423843026145971734 168821049181155782 453530282294850102)) (.seq (.w4 63263667887082942 370352639850129842 340244193249791162 223040252686440370) (.seq (.w4 379927732579020621 168821053476251906 213575652082790966 63264875134913934) (.w4 448322591715568050 125337778226108683 284794628037086610 4679))))))))
def a3 : List (Nat × Nat) := [(2348,2576168113607412396435189602377776),(3222,932355085571825694),(3085,544493662643942048499132295488214264938512),(2417,581899525947880009440768253998),(3062,6021541519204378046985410537046300106785259536),(1584,4543772318846875555090295515734062),(1602,38884138130473977842147806023317561408),(1169,919030516327715936502604420623541797280157534487918295582595617533558131517546503)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 23162327095775813 126325719572483486 199359804254131738 108863821003556658) (.w4 204431537023058582 94508734780479166 426095899451922890 206257079586197142)) (.seq (.w4 434255676007328050 70950733950794 225533356261454206 126323975495819798) (.w4 68613251653644742 375559918366951478 63546014759717082 213434919106193694))) (.seq (.seq (.w4 452265071037849526 425989264307459618 395555778471471149 333068947928853490) (.w4 428235076935553726 152211534698581829 221604998888984807 341782784020647450)) (.seq (.w4 17394684238823426 307025713928930706 395551428057567462 448323124283780082) (.w4 199368454289954662 63264874776441434 99574326443714994 213582326621210382)))) (.seq (.seq (.seq (.w4 80582078838839218 339918678756635194 336407650431994442 121949379671033442) (.w4 125329192371168230 341787241986202670 221602447771240758 242430483515902590)) (.seq (.w4 353606261935902014 395547356172063310 448323124283780082 209920128107615770) (.w4 168821053486995274 453530282294850102 79739248332442694 370352639877515594))) (.seq (.seq (.w4 213434919106192838 92686009643538626 229906062640092850 342769037185587946) (.w4 428206811456933462 423843026145976246 199368454289952262 110553074949229966)) (.seq (.w4 117870200205412102 63827949564921614 213582326475073834 100141275137251290) (.seq (.w4 31324907304497606 204849653042315586 94512617430919522 164884758835567338) (.w4 214698094699286774 152211401344882642 423843026145974466 199368454289961414)))))) (.seq (.seq (.seq (.seq (.w4 63264874827821658 63546573105473970 370774860946549022 213582326475072966) (.w4 284785591507785923 64813468199625266 375559918366951326 432145760260655434)) (.seq (.w4 448322591511877558 308052112352944662 95494339685977701 131248043984620110) (.w4 126602770430365334 240313060455810438 395827508442504238 199359804486135566))) (.seq (.seq (.w4 99583234190542902 432145760260656406 453540044768614326 395543241497850422) (.w4 124486171819681179 66500471205994158 137581484210326826 338689440941542998)) (.seq (.w4 49893052406510190 206257079164796934 125328006876827014 291265447347433426) (.w4 361907982477764662 285627113056973130 448323124283780082 210758076351714842)))) (.seq (.seq (.seq (.w4 122095855126648682 63546573117132222 63826957143714078 213582326475073834) (.w4 30764943494680010 338733790661782506 146974522937647665 454231761129275738)) (.seq (.w4 49893052417640034 125326748530976822 205132635545477690 122240646953632238) (.w4 65807096273642034 108869816835967334 395834521980440434 199086859014582030))) (.seq (.seq (.w4 168821053600896542 63263594925987362 370352639877523890 213434919106192838) (.w4 223007241195827474 338732021525983834 84383233521421925 78746578515463746)) (.seq (.w4 213580690142988878 375559918337460278 342772709272659398 131382386129842450) (.seq (.w4 369084593950500854 301955998759333882 430731088282190754 26107742953735570) (.w4 361915339779145734 338687821718290786 223007241533993414 168821049364132442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 342807412678406710 123083809436143205 120970109908885298 41447196787418638) (.w4 79257192956446 321666574191231470 129130642044694858 338691322194627358)) (.seq (.w4 222999488779853726 340244180364626250 448332457221630954 210760790646396442) (.w4 213434485333234366 230010624924260278 48774801812423242 333061345997432394))) (.seq (.seq (.w4 199359804264224586 43569223273907150 139517008210112326 264908088631439578) (.w4 72976852474858946 395549606972824846 233943118401572702 121816729442258118)) (.seq (.w4 321242532140092842 72976118228396086 427923657217742562 122097405638026482) (.w4 50173960537705918 96197447056557874 213580440844832022 19082864232175538)))) (.seq (.seq (.seq (.w4 66504895376588802 168825588927237134 375559918327895586 395543228773895674) (.w4 65808457826897414 453539624031686494 264942785502622262 127017479691509850)) (.seq (.w4 44122940314551930 138425750529966974 213439441489827354 423839662921155986) (.w4 72161943290398 162203269093077374 428199892299491306 125901144512989086))) (.seq (.seq (.w4 453538627246430402 395837988279225862 409061555581202886 12037107872111454) (.w4 132824842302328210 6966722595593181 400480740279256238 240313447002872454)) (.seq (.w4 362197729662009938 206257074993047598 119282411125021174 108583196445716698) (.seq (.w4 423843025839526402 34275984591230490 106610814304062170 375559918369311814) (.w4 370352639877515210 428200321837895162 445785996519866526 223009522195437414)))))) (.seq (.seq (.seq (.seq (.w4 395543228983741958 199368454289961562 339391041267208707 360362219817741730) (.w4 70161363943096662 360399809182633278 339957633162877613 121811653006789194)) (.seq (.w4 321242532140092842 371065385649645622 131382085465611322 359518864072322894) (.w4 423843026043613066 122095855126648346 71004040798733262 99583234190543942))) (.seq (.seq (.w4 223002392492181262 452273759730336226 213582326693826054 64673000292718514) (.w4 122230850223277970 10779592680997458 7952624079273990 66501059965423474)) (.seq (.w4 210760790656355702 34273304455878506 262972735424266722 253680222584901038) (.seq (.w4 57492181098237698 211451988345078 21194167014859690 353603255294820430) (.w4 333061341792768514 361771797795772266 34273356232988594 63264153221924242))))) (.seq (.seq (.seq (.w4 16965672839752114 452273759678835690 162248327816220166 38071245134833789) (.w4 10495940489969910 10524102443079194 290414188806078661 376685285681208106)) (.seq (.w4 129700880668099658 339538753624411502 20903234504822338 301963545032330666) (.w4 361916040157537194 7389901513228586 359517807391608470 130256542338724222))) (.seq (.seq (.w4 214698094554981718 162203763018110930 250166961177570290 210760799246161742) (.w4 123782347078308542 97743716850535846 113084738773387058 117871063493838598)) (.seq (.w4 63827949564921614 16965672839751978 452273759678835690 432140971730472454) (.seq (.w4 30055649786304438 21053429620473862 34270096165769730 126323975762814406) (.w4 316912070 0 0 0))))))))
def a4 : List (Nat × Nat) := [(3042,495228003103410701673454362653),(572,27119715705000656463603456465037345601893509958629673516752942),(2023,425893386527493776694782976017),(1584,344181184755341479275328258079),(2554,2576130968151461405200457440419847),(2560,1833460690367526689259952134160375654438885463983264066556567000178704),(2417,2497965249269429142152634438394440000561274884)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168821053600900549 340281903188881974 122230854617599857 240313257949995510) (.w4 99854590371637090 371063499940105098 353886370887043126 63267825472310022)) (.seq (.w4 319698401164331350 84515715838975042 353607812234551830 395836257415139574) (.w4 452265071045586702 453530282307950114 448323124205924442 365284161818762307))) (.seq (.seq (.w4 168823737923339626 159924119923136034 151341306411561078 281548156653340154) (.w4 344318463732943390 58203556592815630 58765647585674878 74154788720106)) (.seq (.w4 340804854207421094 100138590696576842 35933645340870498 226387900436918338) (.w4 152919615606818982 65796771018644158 281978065685516498 10204479484923270)))) (.seq (.seq (.seq (.w4 45117147823809758 436500634018710586 120829209077548898 124204559553075022) (.w4 36662444322660278 212710825854282 395837563083104298 333061350171285354)) (.seq (.w4 126744538986785338 375559918332872606 63546573120276810 63827249201490206) (.w4 62709698767169834 50743632030269794 126322279287958506 213442203390652870))) (.seq (.seq (.w4 277149303818629114 35962381907331642 79590805840932158 108869817116730890) (.w4 127581017921235090 65658000545362422 63263440267708746 365287993224276254)) (.seq (.w4 438195011184690194 285627113129969398 168827805374032882 213575652082790966) (.seq (.w4 32021568956740186 340246169243688002 454630649926716934 126322279287949006) (.w4 84656655216352322 448331349159645430 139121015467324027 48765550461394382)))))) (.seq (.seq (.seq (.seq (.w4 99292297620300070 83681676123115002 454657488081848974 120836815773838314) (.w4 340237750976459354 395837562817290774 146838261087023670 293088394365839242)) (.seq (.w4 95068175531847682 62281370155679882 341649459454610938 2744752558514506) (.w4 152775416673537674 395836257242001578 209917598371753978 452265070839404362))) (.seq (.seq (.w4 340246169297688098 353716261548658182 91844639772060090 338522114303793074) (.w4 434812716128341498 126883768579335710 199219990400674794 122095855390626494)) (.seq (.w4 254527499750158938 126325337047770946 343374670667002310 58313938545086321) (.w4 9084566836544182 8093391550749670 40616198014304338 59180403781731470)))) (.seq (.seq (.seq (.w4 206111539943505930 371063508689950438 164887404606459386 423834646389663262) (.w4 210764553037623290 213434485333234366 435513706169315930 159677471881505770)) (.seq (.w4 395837867735331046 84806385510884806 413428915876736350 70159620264629982) (.w4 431819970917107686 71154124238165774 63551611127270914 91831222226059850))) (.seq (.seq (.w4 139122814773169922 336301348901945678 34841631829860686 168821027716271622) (.w4 130956879420921378 71150559567585567 361629101704285258 316170497780288986)) (.seq (.w4 168820696926068842 91835207732631074 73961280545923179 338545959120480506) (.seq (.w4 139127917266151858 199359804264879642 130956879309779034 298298138234391566) (.w4 453534323822110238 423844134300358578 126325337228389354 353651805851821510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 299850356601202069 130956879636529474 395836257415144990 199368454289954634) (.w4 126322279287960154 111231242583749062 371057478514575142 108590506650052862)) (.seq (.w4 122234384911370062 164878840341923682 130967290607374194 33438436081740358) (.w4 122947637499462230 340246168922561602 432147392657697770 168821019348504070))) (.seq (.seq (.w4 453533069728625206 151366289263601095 145747162094964990 261432342383103402) (.w4 250163280057146838 448322320915829438 30764629612367222 68611503774040558)) (.seq (.w4 125901144512989238 125475350016763466 452273759730607558 36815112527130618) (.w4 41596245433581578 137579783403549242 79730340923123270 63263440257354822)))) (.seq (.seq (.seq (.w4 344881057412753694 210760464445812494 213575652082782910 441988111969487642) (.w4 258183921336136246 453538636137434606 251439096073859351 353751655025544506)) (.seq (.w4 300126424158113258 199223026823407718 100000498980033214 258183921029680502) (.w4 65802976255774190 436642732824267110 125901144512989086 395556199779213766))) (.seq (.seq (.w4 453540238245834510 395834569199656106 151341478488770402 145735857691237210) (.w4 261426780304642266 78463158035488214 99997814680263622 401712434826513782)) (.seq (.w4 84667405660266050 83680894508010518 68611782681495770 63263440227600178) (.seq (.w4 375569290200940550 441143527825285162 168827805010702882 453533074036692514) (.w4 126747910203312922 442140110474380706 258194993810968070 408256349259107822)))))) (.seq (.seq (.seq (.seq (.w4 371056576686661045 121251859729033014 353217919410571106 68622850952728833) (.w4 65805554376312582 353219611607238838 363736049400618445 363780343667557738)) (.seq (.w4 127020409050173193 11473891402915394 139555090722527526 79730340654027202) (.w4 63545069891956858 375569290200942342 408219863533817338 395556204068015634))) (.seq (.seq (.w4 333059121328500494 213434485069256530 125475350408665014 448329652332473330) (.w4 442175805979692406 20485501500982101 210057103414994494 125901273640771027)) (.seq (.w4 147150164539673450 218001817404774 20479312811990510 363880652408685562) (.seq (.w4 50749331721495458 16256685541240922 321242278734135298 122934838207129658) (.w4 395546411198918934 333061345836740602 168821027716275142 258196763105636918))))) (.seq (.seq (.seq (.w4 340235930041912814 281272758251008454 120123451490379154 125899924801654094) (.w4 199219990271305290 199359804265011046 131276721467229090 102812371270968641)) (.seq (.w4 108869816836230806 423843017452883542 125475350408671798 448329652332473330) (.w4 125337755462512918 125473902767712266 341922593683712011 129692488422598154))) (.seq (.seq (.w4 78190680677620090 83672437951237662 307021315519874742 213045522140182) (.w4 370360942076825194 125903188977328170 292395912871610062 432147392407208894)) (.seq (.w4 452265070828656154 453533074036692514 32019327348312858 448323124011282522) (.seq (.w4 340236707302812650 119142093629271026 129130655203920746 22458118896847642) (.w4 108300527734427222 432147392482053626 255979799784796726 0))))))))
def a5 : List (Nat × Nat) := [(2595,2819571885340556083380020803010591),(505,49693743200364222995684759584854182938562079621144),(2417,1008920129407647821),(2161,1477494086298605592938868827359968789837100576248269488159),(1908,27505460738700615524540423),(3141,932355085572382797),(932,7637852861004396322862),(3144,7637852861007751913518),(917,180359352379513859873121604366123977624993038896316432),(1818,180359078347948692388294617028913383091550097972248621)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131250998697466985 258194993810968070 442561112045719022 131382081382030443) (.w4 147144366435896983 153231795322688086 108582109976537153 58344740789489922)) (.seq (.w4 212903694239234 56791452817358982 43989615857047806 2757521486709374) (.w4 375559918366953110 50736842069318762 395546716485258770 199219990115856378))) (.seq (.seq (.w4 199368454289954634 395828015203168858 442140501603453722 212590422036115) (.w4 320955851565370874 321241514521735422 131248224138363830 340236707302813974)) (.seq (.w4 126323975762817626 209779390619267526 453567824839512766 124062976081989613) (.w4 125892992682239434 270431204139050234 138980982138142802 432702220468034402)))) (.seq (.seq (.seq (.w4 34128843185396158 449881226720776766 410886969284043046 392914047289723514) (.w4 44966789633221529 424398910551032046 120965879250358126 333068200730112130)) (.seq (.w4 210904074982985078 168821049181148702 68621605485614626 77629577576516678) (.w4 17382611388926310 453540237961015482 278735072512682986 164322912867394398))) (.seq (.seq (.w4 71432330818684750 307022531114241418 69456830661594646 63264625673308062) (.w4 143484452873383618 270962906051187190 157701365813282310 393434361084316162)) (.seq (.w4 265083180362699326 295487202298888198 2886469307674430 424397703869828974) (.seq (.w4 261853073239901586 63264514029718670 77619604995779998 210057107682430958) (.w4 199359804265011046 362904801807108454 438902796175746502 448323124199232054)))))) (.seq (.seq (.seq (.seq (.w4 453539490940267506 43145547362248135 221872978957370522 45541645256042058) (.w4 395547648404423638 209775632522751994 199368454289954662 395834350192242874)) (.seq (.w4 453539494892867078 74105594749104582 71426373778474766 30188464380356947) (.w4 352129350173214 291266641043324930 427104984750036506 135038726091253241))) (.seq (.seq (.w4 47359992743921178 42433806641864082 126881251929031698 199079257001238670) (.w4 199368454289954662 32874274565197258 62008545356492986 395834350461850166)) (.seq (.w4 98876841058665795 414121998880540730 351256661253629694 222726032476674461) (.w4 146729270791701286 250174116324116270 210904074977744718 168821049181148702)))) (.seq (.seq (.seq (.w4 32863142096999970 443679173392008930 438900841948589034 453540358519983622) (.w4 164289065313446898 164180998569528642 58899375491330082 126172603567244118)) (.seq (.w4 43559624923487894 261140499261108074 17383427072797010 453671535110849938) (.w4 32864095877271534 293236940100413430 199086365344075286 210901558126515742))) (.seq (.seq (.w4 438893635045495486 126323975704613430 423844748345412982 448333110082865510) (.w4 340411293504939463 243273628807797785 100560223330312810 448322909241943290)) (.seq (.w4 453539490940266570 370638740775672579 100841638184032286 414268220883798342) (.seq (.w4 432138098067842506 84666533960950294 333065649429482514 448333110082874354) (.w4 100882346160858571 375419520181545441 307031340130967514 50742699268475554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 446217731073576474 375423531777858510 443819910875252874 48765550507655438) (.w4 307022685858636070 100851052671470610 84663763419466402 389746402660520638)) (.seq (.w4 446210137840487262 375423531777861998 123780800776046414 438890795987706390) (.w4 414272868097135158 340237896857488178 333065653721960430 199359804463450470))) (.seq (.seq (.w4 395837120710914614 47193632573042682 218789063792856538 5568985949606458) (.w4 41306463569772814 126320784550855838 634450574642194 212560118492050)) (.seq (.w4 164030893457483218 340700439105705498 17391475833778753 431154310061294434) (.w4 2897095028180634 164456760956227438 89165308900517114 135039434730836354)))) (.seq (.seq (.seq (.w4 18517479084854678 15129879407833326 2886469643993106 50173445374676846) (.w4 95774938507845926 210760468740771822 307024914825549674 108722293572055606)) (.seq (.w4 30764080111489602 164042936850649590 448323124257694970 309948246945772122) (.w4 63270380954258502 235396052965333022 235422252257583638 117454137893391629))) (.seq (.seq (.w4 92822491797589518 157706824829445534 26120666316081818 214724788946398) (.w4 41451015142047758 362200568919819426 125891214505877590 441999630991298414)) (.seq (.w4 161778681592873314 340237896869553610 423843017582512486 210760468523724794) (.seq (.w4 199368454289954666 395834350192242874 340281903420739078 373871077194147877) (.w4 92678383006059230 366130450862641722 225957845377682970 66360094495287634)))))) (.seq (.seq (.seq (.seq (.w4 229627027147657070 47503379833619294 20900846313603470 452835863508484098) (.w4 199074227671214030 210901558209353246 122937896378372798 333060203337023970)) (.seq (.w4 19915387688757199 146721797304551898 48766177609449482 298865318925503218) (.w4 209775306037075934 122940280056780626 425846619581907426 376826907909763313))) (.seq (.seq (.w4 377398929094026962 107877765271334402 63267778209057050 97755034116622110) (.w4 88737952174115558 20618649813455234 48766177518096458 423840066827789434)) (.seq (.w4 168821027716273694 16962619116033570 94658955728324446 85080830491166878) (.seq (.w4 126325697986499062 432146529369272774 205700686858269274 365849929486637886) (.w4 118255283490326686 75657358671285174 47640986672500202 62144442299253138))))) (.seq (.seq (.seq (.w4 124764391317898110 351221760295375418 168818338937898830 85079511977891362) (.w4 94648329655225662 414270961164685294 409907459158082103 373872102707793414)) (.seq (.w4 107883008583764478 384296349954673726 164324407273263674 205834854194817182) (.w4 362892221591528102 143484238140878662 432145399577382206 438900240670198130))) (.seq (.seq (.w4 448323124199232054 423844748427865074 88747438610559578 219483713120818) (.w4 138978357838946510 124771615647009354 85782993190718754 63544941275320634)) (.seq (.w4 109426783893129634 97181557210417374 215406368881842746 409910899585783778) (.seq (.w4 19920932615689942 425813913561269650 423835324973517442 168821053486995282) (.w4 85079563480012322 340243819681353022 425841461293166778 0))))))))
def a6 : List (Nat × Nat) := [(933,4888640138427894829679935989809168),(1088,5530933300587199022018629277631249665818476584),(3222,113812876656717),(2644,8133786041284347822146526628634654),(3034,1918036968296421487121516995449394517151825930),(2495,12857030899989977109520809170751336298779572955879160297906253),(1728,89728062309354398207988391985246732365),(716,22016489030284122267360333632721441682014188609543),(2667,190835030662441192033533064652177902399329163872919598),(1672,1563334791232575163666500032767419876405757309917414383662),(2417,8265042159515084628014),(2547,180357525290592411872517531435920084791812220256641069),(2217,191583959130733844097818603398084180097734843269472286),(2551,2854834347528022487727019414149910882300133440),(3025,1477493338009756123698295044170354961480695727436010463262)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 395555899116302901 333069107093639670 205696546600366534 365849929486637626) (.w4 236265448836893042 164178365776859209 58478206733459694 164311977621128786)) (.seq (.w4 438890375165187610 395829123481800198 414272868026230010 56977339346390522) (.w4 41448507018256469 236229610485159450 164455395207229198 452263773971752910))) (.seq (.seq (.w4 125903365320552442 453538635971233970 12044017304708346 414128385432555262) (.w4 290981034486603694 250164740625467978 78324052333761214 365893360075607918)) (.seq (.w4 296613153755824857 44122987212637926 157707520622658430 126175636033964662) (.w4 431722731900699218 211731174589966 19071576846828746 50186519293394946)))) (.seq (.seq (.seq (.w4 34276383919640058 358533770651053962 199086365370421750 210760799246292510) (.w4 199368454289954666 438901928758542818 126323975704613430 36215661804728774)) (.seq (.w4 425840245758304230 287457761188188233 314347898345425262 202173020928938554) (.w4 268179525528392254 126180841331830750 47500695496764046 14989124511925426))) (.seq (.seq (.w4 164451761586247890 43560007175569410 20477938180621714 143491672914604614) (.w4 21053227778638750 16969809130619754 423843017504525734 209775306105237498)) (.seq (.w4 452265070839404370 333060272386020898 453540237961014258 366132426817709511) (.seq (.w4 100423922593378290 100560223330310914 164312948271940838 384437654657511106) (.w4 143486110746355462 433968982803418538 433693731171934134 438900240641361014)))))) (.seq (.seq (.seq (.seq (.w4 423843026145972790 168824781739855366 164078567768011318 252986362010603501) (.w4 343057972528615278 210760794988811802 48484067071562430 26249038374961318)) (.seq (.w4 125898803742441486 157741704240107906 50736842077704769 157701224453189422) (.w4 290842629327756866 98588721647782118 125898443020640214 333059121294415622))) (.seq (.seq (.w4 125475350171947710 307023836724931570 423974267487990326 226772039189607002) (.w4 289853098660669778 40609592282000010 219689762758742 164171828772024866)) (.seq (.w4 127025841881944638 126315767985023618 210901558199522842 100279160753164990) (.w4 125475350014921062 382921685616494754 382881355829160581 382921685600505838)))) (.seq (.seq (.seq (.w4 344887542725550165 164316027887362190 127025841881943354 138980664256441070) (.w4 126323580669068194 210764553037747738 258189006366250858 382914104958979566)) (.seq (.w4 159534703052009617 435513134938662138 423984618250381954 126325083917202010) (.w4 125475350354670022 68728693030720054 71718070716796126 81419697250830158))) (.seq (.seq (.w4 83531292181956599 119137602150796338 71709992008094274 435513706466709486) (.w4 287045182430450102 395555649897564518 333059121328500494 453532640467423934)) (.seq (.w4 100287540165549226 409871511539880502 120975435748284966 138988390903123334) (.seq (.w4 383302928504658718 268601132243943970 321238335840519778 32582260107706950) (.w4 30763504284806962 333061341826592526 168821049191372618 121259186935902774))))))) (.seq (.seq (.seq (.seq (.seq (.w4 287034750015834914 164033371881941994 15978181404765170 16256685542153474) (.w4 62278346853519102 122230871594696706 362337625519492974 435375798977507410)) (.seq (.w4 50749331575213370 21041785813545050 121248406649638310 448323124291513322) (.w4 210058335984883230 453532640467423934 395829191900601514 105212635232116703))) (.seq (.seq (.w4 110973448805616438 290951060883180618 109848957789083406 109891868724242890) (.w4 4727760413196833 209776860701991706 22447713330205374 336164988024431387)) (.seq (.w4 336196839534431770 367965668844574841 76632428081121870 361626962835867626) (.w4 64390409700051962 105636964824712990 226942401969064882 254246750573768066)))) (.seq (.seq (.seq (.w4 376404987516881986 124214515209538610 287039113401932970 143484049199931926) (.w4 432147100541463538 453539490940266570 119144542575300351 124769910384692990)) (.seq (.w4 13163196768789274 147004685420134762 452273600565813150 287038099693699150) (.w4 125475350354666746 453539495182668342 318003650241794131 120119461496554026))) (.seq (.seq (.w4 155167201988124210 320249449731262010 218917169658662362 289715530830381430) (.w4 366139942905520238 199219990116376694 126740192242374502 384427943483737506)) (.seq (.w4 343755157442205598 448323124294648718 164033371881931390 414684948678258682) (.seq (.w4 81418829880298122 2757319748817334 452271990102756998 333067345922043662) (.w4 105486356475261530 164462177139624062 307166060536597686 414684948675757910)))))) (.seq (.seq (.seq (.seq (.w4 2748759830497274 159528428084077078 343755157541957394 448323124294648718) (.w4 164033371881931390 395832945706995794 432146529421829370 269727872938521178)) (.seq (.w4 16545521874705902 364481935115650 4860453427675158 62280146090000534) (.w4 300973804117626394 81417008809190894 32028269175711818 423843884907966554))) (.seq (.seq (.w4 250166961200369158 168821049191110478 22447713330213430 453536720532475526) (.w4 164033371881941994 59039961691302898 405125833577923142 452265070838749002)) (.seq (.w4 287038099693704738 258194993815823610 147012386335428078 300968203599130495) (.seq (.w4 226239320332894330 95221510365851010 441287413518371698 159539233945093006) (.w4 138990001520586622 147010823219777518 287038099675349630 453531562126285994))))) (.seq (.seq (.seq (.w4 452267553291441994 395548795029234938 126325083890723826 96623047529443782) (.w4 208092095616195658 308289842964011158 264107660273979954 123781677295404910)) (.seq (.w4 206257302620287138 373590968162260706 63404177932759034 103795918522222654) (.w4 63827833348753414 274654197509064466 152643487890213218 264142015933526582))) (.seq (.seq (.w4 218360761182390369 110833763642185882 84514805289519222 345196226120714874) (.w4 23861200064419865 157556660160103942 254812565030641178 125896201061993990)) (.seq (.w4 152638028898831366 316561572947887690 271840654546508718 123779662954833874) (.seq (.w4 48202827392714314 42151369542664670 14707941571362842 267757544930083446) (.w4 121537767065722394 254848183277520994 0 0))))))))
def a7 : List (Nat × Nat) := [(306,1282571771104863090307381026847),(3025,53175042594612617435429585627864498213),(509,2687558338107337543794169062306196937587671179),(780,23386713755632554028807703857770187738789868462219),(3213,13423181901),(1876,60452637313790632327118894),(2452,4315542685107183153126313838859161348046585886),(1810,8348272934097140241225880000687321508736702091349893524526046962396114271829079811056920880444017567131687043024322620226541404111760175114334847297930360145594426067077267473)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 345162360478306857 77061048487711030 205694133623524746 74242867072014046) (.w4 63263667897699090 82968488268859138 84516166797298298 118016456529610442)) (.seq (.w4 451139016373244454 143349165820155690 116046282006006094 99752627701090070) (.w4 292951110367519297 399483362882563294 61153481804021834 451139020564923978))) (.seq (.seq (.w4 208227481627073886 361770088486737710 371198937512613810 83817397378420218) (.w4 63685661358361826 163471525636812082 243980957161856638 107317327964739546)) (.seq (.w4 127017458343159374 126323615033397806 269453322547828662 63827833363958094) (.w4 64248628456261394 138841258225380658 208227460102662819 229901054879637455)))) (.seq (.seq (.seq (.w4 286477920173365202 384007238578014846 208787790156739054 163474652352551782) (.w4 123790692269887986 371208807273148578 83817397432953210 118011766339995482)) (.seq (.w4 152642229373568790 264142015933526582 7819170809846749 634471919714466) (.w4 199642305542553606 302797820774646814 157556028408279354 394991763607850746))) (.seq (.seq (.w4 63827008686329338 269443972331800338 202487953334930966 225815050313991841) (.w4 52426550901809286 402157375222776982 227794832654275118 62001042052678270)) (.seq (.w4 125901011426422066 269455109501291526 30764075868295410 438046435498994666) (.seq (.w4 264107578634744374 100007469678761595 423843025929842838 108308825457504822) (.w4 441894211084429690 28369794783190901 130684428069442090 394993331076792946)))))) (.seq (.seq (.seq (.seq (.w4 103385379852718150 441851523154653674 126325264252997002 205694352886142902) (.w4 108301339483379426 83822856336386426 63685661358361826 64389842716003274)) (.seq (.w4 63967144909276962 269443972549127474 423843026198794482 265229699005067535) (.w4 779053433031658 443402697720276934 271134888189428478 125892739570936746))) (.seq (.seq (.w4 63827833333942182 126876896627853074 305726250833478566 233131729221916514) (.w4 302800694094536886 125897906060855010 163722125055820650 163479948310416718)) (.seq (.w4 452273600842902514 226072947347761530 95775015897213914 125467868435255858) (.w4 441849581973745814 123790692147595126 373601344575189154 432145786087610070)))) (.seq (.seq (.seq (.w4 79026425503620586 152642229373568790 124213768136241718 60317190412541266) (.w4 130684797814768654 126315724820001306 373591505066593726 122090709714279914)) (.seq (.w4 388625162725688226 134901875640575942 272551922425990478 108309551342094190) (.w4 63827833353734054 99994984084997906 27657749137106887 36955966675423790))) (.seq (.seq (.w4 451709263345942542 130682289183981914 451279745109010374 395828844083227002) (.w4 32733537076841930 206259458689801554 123781032746361718 72282382006431906)) (.seq (.w4 63685661310126142 432145786163244338 451322875498667498 284646563311063421) (.seq (.w4 394981803691942534 108301352135494430 63685661351676238 268883960165761378) (.w4 350797798974922218 36533668319133698 130675443226980250 163471589930772422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 213439441554715114 371198937512618362 63827992420626426 64248628480640786) (.w4 407085137190128442 30764075868295410 79025098405129194 448323124310257826)) (.seq (.w4 62008501549112658 331931245656448211 450856660824822318 84655641756512798) (.w4 110832874567183322 395017997074892566 395975478426019185 259595286243774082))) (.seq (.seq (.w4 163902577131716934 79027825626130374 395547369160639338 448323124297018354) (.w4 125901011426422066 452268141947201914 288589286413545230 199645033119162614)) (.seq (.w4 201326349587522342 429320668205876938 121259032193602094 269445226550859698) (.w4 34414187949392354 327433830612251083 395556397057645414 124910811087055226)))) (.seq (.seq (.seq (.w4 66219254268897590 437635643293107990 423839169265602538 438053492044139914) (.w4 448508872752312886 146580222692364669 100136761259007302 13444418130218746)) (.seq (.w4 417645448132758930 30751783360995958 206251839721902578 373591505033172702) (.w4 63122694181302266 395550770544586034 437636901776863394 452268141913378794))) (.seq (.seq (.w4 234125695362903822 203014335951739422 30617552690806806 387952547134931806) (.w4 313074350689950378 27937678183438994 163615196458057754 157563789613403898)) (.seq (.w4 126312821611627458 269445076125554614 21183880515486590 323028646923275906) (.seq (.w4 163615660448875458 92398892039997158 450156130145079366 246796910516967190) (.w4 94659363726633322 206257306912884878 125893495309145814 74241127585221638)))))) (.seq (.seq (.seq (.seq (.w4 118010709813954394 63122694214453218 121962389106655714 449590903774841722) (.w4 101121828915449058 213439441363863326 432145786163243386 64248628480646634)) (.seq (.w4 395555645685312818 448323124310257826 146591659922993347 130678875030368566) (.w4 417647969257455998 161637647504049910 449590903774851266 213439441721954866))) (.seq (.seq (.w4 373591505033172706 76212891209117690 64390641534699286 63967144909276962) (.w4 395550770544586034 437636901776863394 452268141913378794 272409741054291726)) (.seq (.w4 451134931721459494 231025584329788394 21181071466374234 125897906416324226) (.seq (.w4 451170253443760610 126325663720083953 297849478352539130 348401847932885626) (.w4 231027229594157058 16959513741820270 423843025906893690 448323124310257826))))) (.seq (.seq (.seq (.w4 13028273557056490 161637647504049910 44412244737470870 451139020831134254) (.w4 448464244010197862 395836257138454678 448323124297010622 124910811093739562)) (.seq (.w4 432145859102976310 68903935265152490 63826776761240802 64248628480640786) (.w4 407085137190128442 83667444276562 163761169840275702 449728892541150050))) (.seq (.seq (.w4 373599742803120626 63404177740596998 264094942826530726 319410024361561482) (.w4 438049210337267086 74241230990675462 407085128599930714 269455109499066082)) (.seq (.w4 435832689372115510 435794274847631561 395550770544585714 319410024361561538) (.seq (.w4 438049210337267086 74241230990675462 407085128599930714 269455109499066082) (.w4 41143831806554678 38371346 0 0))))))))
def a8 : List (Nat × Nat) := [(1844,19915234756895950749859368956453921904556157280285),(1876,900814492735750190),(3109,900814492735750174),(3096,60452637367833831144169550),(292,4366673)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 393574106358424865 53835913975506186 241861490504041226 450160914777575806) (.w4 213575652228932298 118011375622493926 121248986319752590 100142112573163890)) (.seq (.w4 110834626965609962 125789063046825750 322512017069642109 438057503648062622) (.w4 106619975596971958 119283080946059014 108300553384167794 251715343855062534))) (.seq (.seq (.w4 110842851825889734 373600086091433750 423844748310425594 125750842225896419) (.w4 155028689605699470 449728892540886002 110834077174403570 122099518768619402)) (.seq (.w4 126325263999905942 163750088552679430 116051358667846122 64109011939165974) (.w4 373594176494044954 269455109499066082 407085145780325322 423843026198802886)))) (.seq (.seq (.seq (.w4 21042168259195375 163902525615321582 213439441672941666 64390641583466874) (.w4 63967144909276962 123931429748408802 122099518768619402 126325263999905942)) (.seq (.w4 66219253933748678 206122474948593430 452268141947201846 119842967861178126) (.w4 423843026004553854 63827657583440326 60316567795631890 130684874744736606))) (.seq (.seq (.w4 258191128075508494 395832855796716070 124910811086788326 269453322564217142) (.w4 122936216929644302 437626946222497106 126325698084277694 63826656837317062)) (.seq (.w4 163726184148436754 446921281041672610 63685661356531178 446951315743386930) (.seq (.w4 228920122641818645 308854897350093922 449590904122057094 268179147800384050) (.w4 213439441315114114 125901011426416354 63827992420624762 64248628480640786)))))) (.seq (.seq (.seq (.seq (.w4 407085137190128442 7952714030318050 367089883182072698 11479685532812978) (.w4 163474472163017302 437636519536437558 395554112130587986 126325264287083506)) (.seq (.w4 423844748310426054 24840168865442171 163608144159512990 22166697865845442) (.w4 17843207577732682 77543699325829 447475387777363658 395547519583978442))) (.seq (.seq (.w4 269448439267921342 163749796570140182 452273287310289906 80972897516195334) (.w4 81034082203011546 82225273056397 22176155485541054 410461290738159006)) (.seq (.w4 126044076920082170 374293079062291306 92396989699658286 64811780274195906) (.w4 63544906654099494 112382352744712518 444807126413413854 371057396786076986)))) (.seq (.seq (.seq (.w4 99302528366741778 123790692207103482 67067926636867746 84516733771778030) (.w4 130677109520413126 143344853827006830 395837373947384050 371032792274252342)) (.seq (.w4 204427749736781990 110551618947193230 370352631254026294 94366837851498930) (.w4 213575652299573602 373592037329930098 269454001193946134 445271910797226550))) (.seq (.seq (.w4 67064469149395849 268184881415106915 8797005737952298 17382825716154374) (.w4 36522497255872130 22448044069170430 445227977210659750 120826988894170090)) (.seq (.w4 444804819925536138 269453322580463858 452271998827835846 81705268894215950) (.seq (.w4 63544932694952274 213435747703261306 76388194592561078 501482533627697) (.w4 36522505990897666 146578955388626891 265367618921105542 218743817325054998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 305056222204462630 201326310732793138 58900290336654530 211129855320234) (.w4 4714866925830146 84375931982250114 124915398253813622 81709723779928622)) (.seq (.w4 213434725547444998 108864276272711538 161637419936713378 152643380487194746) (.w4 48202827137257450 42159525685560350 146583087047837434 134909323213873966))) (.seq (.seq (.w4 75648700017479038 70159959452880150 13583742804100878 76355020231344766) (.w4 445228045990693754 152633128692813442 126325264287083498 250167403363250630)) (.seq (.w4 143343311836743538 373601465111358450 100137319637758319 107314569692940146) (.w4 267757187316682066 33854729817620858 70375467319430 239468528324519866)))) (.seq (.seq (.seq (.w4 63544906649241570 232148808542653914 163891959931411130 73258859912703706) (.w4 99301621908051678 361772038273960966 71432498117679026 130675404402262498)) (.seq (.w4 119981537324468259 163889855614226990 76072110931126622 370774843719091990) (.w4 130676993818175774 213575652012403594 404385957550562794 30761678965643594))) (.seq (.seq (.w4 227819451403141602 404420496588611233 73964063561555930 125901144512990278) (.w4 163892118776655098 269445776303003978 76779767061848027 155026460214102606)) (.seq (.w4 272965166905623294 62844285860254250 13587887466284042 108582127186808450) (.seq (.w4 73961147377979954 375569289941550862 32593091939208698 392169944100700758) (.w4 438057503926190562 361772231847775750 121962221607917490 423843025911089134)))))) (.seq (.seq (.seq (.seq (.w4 99409439701676598 99297176802756358 13163072295212802 356430035551060998) (.w4 108872217890722350 102952524372707186 22448567958702226 32874274896154242)) (.seq (.w4 373595885886181938 448323124297011178 423844748211723434 96027655487959406) (.w4 76071548136660414 405116702423975694 22448632557539570 356562217178567218))) (.seq (.seq (.w4 258194705726507154 67063593311867430 432146537958936554 448323124297010622) (.w4 452268141743642546 103490826863980302 440022515537874194 117768606792495010)) (.seq (.w4 26681764958637817 257906178374830250 80433925098770986 370495245730650902) (.seq (.w4 342914718337797182 110974136021754426 98588549848828126 116182350830569246) (.w4 92678911295036326 361772231547882834 84522231329918446 99294140001096178))))) (.seq (.seq (.seq (.w4 206116346113100050 322682389937596722 60875064715314241 8664145545337090) (.w4 56648705519453402 322645689278344214 99293890896527710 120826911294426618)) (.seq (.w4 269445243730333070 161641663346844182 322677265880780310 163751729247362985) (.w4 124767582612660219 397662559109716226 201185573199353386 397092552175854322))) (.seq (.seq (.w4 130675134015800190 68613024233892190 370774843719091990 45538424045250846) (.w4 123782475859821526 122093458576578482 269445243764018670 257031685537341974)) (.seq (.w4 117304703278059022 369792743560122106 313359308929567226 108868081746120774) (.seq (.w4 83811122187668622 123640445527854366 119277600600037438 100992868320478078) (.w4 371060678365351130 112135826008774402 0 0))))))))
def a9 : List (Nat × Nat) := [(2654,109962706632782),(575,4728035685734514444607413554079430494525128744),(3160,4888600518905549239612663858815006),(2546,240213872163420571179955281360744120866498912136183825),(1618,1550074673351433672938166622649972057501442076),(3163,900814494010818590),(836,1557195828872111450385001733726505674042630277194553868427),(2046,89727960914631495870533512502920708168),(2292,12103588634606349104962390957692053742764329987308418308087839),(796,20369038497669878664432558105157787606629317256400782179862359327059794158702943813803412425815621038741536366609)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 12317083648330865 63263595222077058 94507716877551942 126325264185102898) (.w4 152639175960899578 448327492021332346 445235979127303154 207943077424303219)) (.seq (.w4 84523021726588062 112698917596632834 214565483138718437 122653397663944154) (.w4 213572993720331242 125897906150116750 64109531648689926 94507716877551954))) (.seq (.seq (.w4 373597032727908914 452271998547067230 62140593044696846 118153594787142278) (.w4 449592570602656302 115759567090945166 63544906678864694 234545314401683782)) (.seq (.w4 361772038232811826 84522231479474098 322645693632023870 126325264232558958) (.w4 161649076784148934 423843026198794482 267614582839610655 229906011100485298)))) (.seq (.seq (.seq (.w4 73960923905465066 375569289941550862 322645693632023838 395547369016074774) (.w4 448323124297019386 373595885753014194 452264852014435722 117701572292062990)) (.seq (.w4 99293603073952114 122934842736807187 68753800312037299 285489983415717138) (.w4 269448439267921430 19038339230797198 31466015093227522 229755588280363187))) (.seq (.seq (.w4 348824271109685526 31458546282997390 107318689427561906 429045176182574590) (.w4 66501059628566350 120826988599118622 34270096071789962 222835722812591610)) (.seq (.w4 288311342923981538 130674854586155610 206257079280676770 120829647263967538) (.seq (.w4 119283244197151694 429073935276511794 254251861344725297 347273560201566398) (.w4 12315176892182422 110562725440061530 429049694430365598 117731910599773502)))))) (.seq (.seq (.seq (.seq (.w4 161646851604415438 438058620571692010 269448435191713286 373591350463377974) (.w4 77902315757613422 163610837415831590 107320428947773766 276480735204281314)) (.seq (.w4 96485755544481418 36522621665479454 22447631676673666 405264766896243314) (.w4 395546582978070242 121955547093086202 32725256468106638 322641072276844706))) (.seq (.seq (.w4 307032512566866286 99294140251574514 373600597554437610 134897752471806523) (.w4 68612899489917850 155030939926037291 157568101560819290 63263637839750674)) (.seq (.w4 22026518723232554 163749981431341702 100137306448933478 122096284583791990) (.w4 108860827463126510 345761482694925802 115486591894097125 163751686317345770)))) (.seq (.seq (.seq (.w4 345725628042915058 371060678315545138 213575463011027218 373600850735081514) (.w4 438046431454233450 445232890636209670 269454001193946134 308334334627492406)) (.seq (.w4 100139531417100361 46939708437110818 278459327904422570 40744793560788710) (.w4 221461606989628430 126315767754327778 30754970282694578 269445243625079714))) (.seq (.seq (.w4 287709369917317654 37089480192884754 62846266147680594 236091945084325626) (.w4 65803058915650458 32722404586228070 307027053663420770 371027487697864606)) (.seq (.w4 363176896305765434 229050415093062346 36663243145674766 269448435176644330) (.seq (.w4 32722404840901994 22461311128645794 423844748428119682 92819012092275690) (.w4 433125914803245366 371058861580822490 30762181655861394 163609982429103010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163751686549604090 271416234191301874 99574936461054514 213580440844831050) (.w4 126325264232552370 375559918366960618 152633128681022010 445223424934223338)) (.seq (.w4 452272853492507602 123218503825528979 134900655741276470 210057137698316546) (.w4 310546749230225230 7671320867710706 54395625547307374 70375187088098))) (.seq (.seq (.w4 4574112257610110 124770331329372974 363175006556199058 22459984018607402) (.w4 221455439669300866 83671475613142294 63263440274394182 108869855718484254)) (.seq (.w4 361772231798886642 423844134130096050 30754931862211946 452273286946040810) (.w4 322641072576728582 420598099889467758 433125910419411254 254254258165715014)))) (.seq (.seq (.seq (.w4 100136730930908230 163612327529219846 405395445806337038 163892681456289526) (.w4 227796520863993338 308285985805511930 124201771954405730 432146537958941650)) (.seq (.w4 213442082826825890 373600597554437610 96309474108050826 403708412431764406) (.w4 65807409771776314 108863498895952054 366278291385714962 12174478022475778))) (.seq (.seq (.w4 126315738032705154 269444973144247742 163474471872695754 414018378424459798) (.w4 78463157907432021 154995421607561574 104359680510996502 333486182707565098)) (.seq (.w4 163751943966762406 366270441250824022 249610229942124558 270712546739946110) (.seq (.w4 113085988646758750 374574755904685846 413990783462353194 361772231545523734) (.w4 30754193182365618 163474471872703466 445226899553199058 307032512716409878)))))) (.seq (.seq (.seq (.seq (.w4 373599742855942386 254253595707027214 119146054456257022 307031464646085482) (.w4 126325083638139926 163469644646913970 452268141913383890 381446412952612622)) (.seq (.w4 293794504136272934 202592132390922978 73959643946888442 3166965376259711) (.w4 202596614906154382 63261597774196858 21052617689737650 258185973992599030))) (.seq (.seq (.w4 121962621089419814 438058620571692010 452268141962268166 397350702549905166) (.w4 58764646844006638 125328088495359690 265365531604746242 81711755299467706)) (.seq (.w4 213434725547444998 125476840469241322 447091516389263994 63545069866922557) (.seq (.w4 447064093225846534 213575652014754590 152632385500154902 232431769828635043) (.w4 231162680009232942 63556434385895686 83671836298117386 447905090518974466))))) (.seq (.seq (.seq (.w4 125892713509366910 307027053663423850 12877559783557754 395543667069226626) (.w4 448323124297017722 395837773257715706 25937938181730870 23862866237915138)) (.seq (.w4 134901613519774398 285208366367443526 163751729377383002 84516716898485114) (.w4 138837925620416586 375559918366962030 122520017540418978 83672910261064062))) (.seq (.seq (.w4 213582326621210382 269446295968356274 163618731489702342 232336211174697970) (.w4 54261390981017245 370921005844334290 395547184456470910 373597032725024618)) (.seq (.w4 372605917172533882 123789936159296698 122797330620690594 370352639862709562) (.seq (.w4 205981393937045430 63264874919307570 448321848385153458 452268141743517690) (.w4 57216816882102030 423598324705338470 0 0))))))))
def a10 : List (Nat × Nat) := [(2028,23097912532966521385236588111113478161),(202,27118642822681496296351410178984480613573013394910830314135609),(22,19001071339555488513702227913663078042953295585297),(3163,109962706788430),(3176,99152598094695215156453637652661344607266142101233794874129997870),(1642,4766861491210873894246943717703726),(1719,175118589916963365482760394745486202353106790480330769),(3009,523558781617117826502897942107863894093633215088347240761336010612386449278065458459881742353)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74236397432581 22173496877718554 2607515672972702 31327734244376942) (.w4 138841387403652074 94367017925816686 263253219675546134 213580440844831050)) (.seq (.w4 63264874919303090 432138832634522034 448321848534699030 423843026198794482) (.w4 37798021073115871 231024454753393310 146585436389317658 241999152903298586))) (.seq (.seq (.w4 12877559753939110 395543667069226626 445227281514967202 375559918366952438) (.w4 82968488399670690 231172626889247050 94370999459065850 373597032389087210)) (.seq (.w4 269454001193946134 222062254265676342 77638011528293 155029393836933914) (.w4 146588696473698934 407654409357167042 75648764496130282 222017195568864574)))) (.seq (.seq (.seq (.w4 263252003966228158 86907540171458890 63263440258140362 12884535018072350) (.w4 213582781664526410 250174073447458858 438059019764302714 269445243981860358)) (.seq (.w4 448321848631697942 452264576855378554 4411690943196146 4011171105931374) (.w4 221028519667367950 441004783197946118 2604036583267678 83672244426048750))) (.seq (.seq (.w4 98591607903686274 371065213759069558 99292791636437566 120829647473415938) (.w4 445227281426488262 108872518366081186 448321848631697942 163891959985408634)) (.seq (.w4 269454001185304994 372720284924850742 114638756765304790 370774852309290262) (.seq (.w4 103375325555009822 143344012081828402 126325263999905786 108871848432441266) (.w4 452268141913379058 352877712133795598 425251989852456626 7955355353679118)))))) (.seq (.seq (.seq (.seq (.w4 294222265856198239 9218591102673390 163760516705488238 100982680924267346) (.w4 83670376103610370 57355528082233866 81709435863502302 123784945465101062)) (.seq (.w4 120831356666718250 7955394262139770 352871226444939594 57361704210728626) (.w4 120824188209934134 80579755515805922 110551876332358430 265932128109103347))) (.seq (.seq (.w4 92539629916721534 332921291366272198 395837773257704314 122101842271482018) (.w4 119278618516589526 375559918366956266 94512239374044182 432145760260655434)) (.seq (.w4 452268141743511478 423842347458703814 265933154606291099 110272553449492862) (.w4 242291021661276742 80582694157490130 122799697128785694 242427339598407942)))) (.seq (.seq (.seq (.w4 425243322666125950 110551730280008982 370352631254027222 122090125701491122) (.w4 432139390843695522 31320608970706366 126325264299265898 448327491972180970)) (.seq (.w4 395837988018922006 447091645490866554 227084054496612905 126313989698431914) (.w4 289428076312103710 342914224181153258 152639175670303498 240171554008403438))) (.seq (.seq (.w4 403991956668384994 334469970497050934 40744793560779550 74842074317838) (.w4 124908276884767358 125901007392551354 31325492348524290 13026440529906710)) (.seq (.w4 432148045253385426 32874274905206542 448323124310257826 292673250687693218) (.seq (.w4 48497733789484074 347270918635586758 36671364928700422 134901691217413134) (.w4 452404468467965466 31317778639430230 259590694698033686 259627575470655202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 357122062125837477 79730340753116802 375569289941550862 126876737716038910) (.w4 269448439267930106 445227281426491770 452273287310289906 447064703183818246)) (.seq (.w4 95775015809625343 420740745438472035 163749981439725546 121248402166198886) (.w4 438059019764302714 447064703183818246 269444951933129266 452264577069811986))) (.seq (.seq (.w4 116157467150724082 113797742037894942 349948762107350314 130685656438353134) (.w4 81709435863511654 395549035479239430 361772231547891874 373591350471104434)) (.seq (.w4 448327492012936214 445227281813668210 395837120670798386 205132965083198006) (.w4 157565833927010850 108863031087016810 375559918406148630 63546014759717082)))) (.seq (.seq (.seq (.w4 269448434973092126 157566314966321371 334757007440553318 219906051446735778) (.w4 4714896995985334 229059666129387638 357121456179457262 63545529424744066)) (.seq (.w4 163895129875360030 432148100970786046 250169108465391538 438059019764302714) (.w4 307030902270266886 373599742855942386 504874895781646 294176830322715406))) (.seq (.seq (.w4 9647710252240378 22460018494210050 386539499977638250 447057620605668122) (.w4 373595885696257046 395837773257704314 126325698084286222 356668639198654918)) (.seq (.w4 227477852348287482 119981983975411054 31319088727534626 16970947356987242) (.seq (.w4 126325264252997874 373589692304526710 269445226550856050 19083611685204534) (.w4 404281536264635814 146588979728424090 143341134056851614 34423293563711194)))))) (.seq (.seq (.seq (.seq (.w4 445227281426493434 395547368930487282 100138423196790946 269453322508906950) (.w4 447936083305902646 121247714980735865 453153355931757435 9227284172570889)) (.seq (.w4 341372605694422242 143341374566368206 99303966920747898 120836321567378438) (.w4 445227281426491770 395547368930487282 100138423196790946 85088746426015210))) (.seq (.seq (.w4 404281536125579718 157532772241048034 356707335548380110 8383897744019194) (.w4 157557492991861870 444953515974529578 267756784606981486 92541193060028726)) (.seq (.w4 115483813164551678 204292801793822034 77628770285456750 126887823343030250) (.seq (.w4 120834174081764870 100138423094936442 68611503484897122 63265029436671970) (.w4 370352639889058226 213580453729995962 446598652894713778 311073111643592386))))) (.seq (.seq (.seq (.w4 78606003998753966 88745348107144558 273246826781415390 447338915041058674) (.w4 126602074613027126 11611888987217350 264661221572673762 271278898531864082)) (.seq (.w4 163892118868138994 117869852374404206 107737921103661838 63827433919286230) (.w4 370362015757305614 66501059656493490 213432178917051166 373595297394530230))) (.seq (.seq (.w4 122947783336723322 438057503653691874 161640834756972038 66545727610237494) (.w4 77477926588193377 380487517188466974 43844725211736866 327853131139712238)) (.seq (.w4 94645963167564850 231025588687145850 12878126948749290 66502451516604490) (.seq (.w4 213575652299575794 138838488240692714 16971802009481582 452273287283937522) (.w4 157526952945847814 26846494200237162 0 0))))))))
def a11 : List (Nat × Nat) := [(3021,296749321867591306661595580818890137264157),(1613,1819928053103585275661858405838654385797470086176799319495982279262237),(2520,5172611198599475949285292855402542),(1084,109962706141230),(2534,2687522945251589161688678856292540994138865680),(2782,42373970094175488253606898184504877195),(2872,21104029974469940420226579903468118045),(1517,900814489984286784),(190,3089702595623699294447688130394689165656237162509380296745)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 371058861449085689 361768769943579546 108582745547282354 46654621475965967) (.w4 357132266793926662 110552748210458242 36392102012716806 125893559599564538)) (.seq (.w4 32593092011173462 213572928899973718 373595297394536442 395837773257704314) (.w4 395547368930488078 448323124310257826 386547836298237879 213574127424178970))) (.seq (.seq (.w4 373601250097565938 423843026145975786 448323124310257826 397794526153842155) (.w4 294072805132142270 349673815481060850 31458069451183962 126325263937383402)) (.seq (.w4 423835947728449990 410296489967561714 96899922378070070 409909829947426846) (.w4 218074802001223094 78323008695110718 501925281040259 59752235766054914)))) (.seq (.seq (.seq (.w4 300581956970939262 266209076336330625 110277187414594090 124772955447166394) (.w4 288026994474822126 210203509993582622 83811439990085466 63263667927321442)) (.seq (.w4 319405115023886082 375701231600994310 63967144909285718 34554551757384030) (.w4 103804049168863794 432146976063032814 64248628480642126 143353662516432154))) (.seq (.seq (.w4 161649944344211026 423843026028531158 448323124310257826 413699722079154207) (.w4 17386077118083070 406239002814132318 34564279856595834 106196586470904370)) (.seq (.w4 143344299531504922 417218232382850854 407095716016883490 126325264287083498) (.seq (.w4 452264851716649414 124635984896274190 401602275684490730 60591232170394258) (.w4 19352124096185770 411727533303074794 98588098877524198 413841893857239498)))))) (.seq (.seq (.seq (.seq (.w4 438057503704681978 448321865576549894 168826697298940402 423984416386914142) (.w4 80198118535400918 14427055384765157 43700486930890770 31456695154057726)) (.seq (.w4 432701215589478178 143344012012100862 126325264287083498 121249175377359302) (.w4 199499193332081174 45250974615278270 65799708649004522 423844748428119914))) (.seq (.seq (.w4 105486141863472722 126324216319510442 134862139585661106 309980813566652326) (.w4 98730416938358798 105486296307959862 206116663905945670 110665891843485058)) (.seq (.w4 376973783191588062 361772236081670970 63264728790149470 353996490628597814) (.seq (.w4 23867826909152110 163612138573334226 284925912181190714 113225398974089926) (.w4 64952449058671430 109576017060103950 92676076515170286 125471248445017426))))) (.seq (.seq (.seq (.w4 126884215302720886 199642546333746438 210197862139500070 78324215801261566) (.w4 14461831404261874 499038733018009 306175739782037750 31456695125485806)) (.seq (.w4 138845501606527386 432147392657697770 45250974535331602 199501482350682254) (.w4 438051856018117310 210205120594653750 436892318687239658 495955264212442))) (.seq (.seq (.w4 41732326946703110 298443020327399106 31318465890955034 261142131626421930) (.w4 395546582977808614 121249201359237114 452264852017318258 124635984896274190)) (.seq (.w4 417221436228570474 411413310143272798 285322631064390386 85088733411612374) (.seq (.w4 312063118649789458 108724084528322266 110557021704464815 448323124283771894) (.w4 117597547125574647 107736478016015538 126325698084277694 432147100648803346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110517135565196758 77629577827256070 300690018566344190 420313464994600662) (.w4 423415298703830402 414271871639296546 163892445262589358 197812580940712166)) (.seq (.w4 395555650000196286 210476768976515066 85079640925081046 423844748210024902) (.w4 325043826503298034 61440914142330882 248194798085148098 300549903845494098))) (.seq (.seq (.w4 45248152674052446 210338590995975702 410192052063639390 114643107517105926) (.w4 248229548662654742 116751494127628809 92684425961086298 63274018777140754)) (.seq (.w4 72271692094310146 288056844822972182 448044633961210129 125471274258211882) (.w4 360925761439237386 337852549260971770 125611096856146366 126182675649338158)))) (.seq (.seq (.seq (.w4 107747107997157094 123781011426054702 71005664221138414 63122694207113474) (.w4 375700660106496770 352340109971893742 438053006833421630 395836257407405574)) (.seq (.w4 63827747459772982 106200116661661078 410191833064343334 288062677122232078) (.w4 138849942990163945 395550285350117370 123791809100327922 448323124310257826))) (.seq (.seq (.w4 97012104824163798 98450866140547582 337702611990413906 124626888172314922) (.w4 126881269033144818 63554393468011970 389359141481551630 406667494711304134)) (.seq (.w4 124626900744735306 126878597485497838 406701089897254226 146590736706507305) (.seq (.w4 424113059078670034 420324679040970406 163760478138740470 34411898871423326) (.w4 123791808823756038 121249149607548758 438057503527340402 199642215765708294)))))) (.seq (.seq (.seq (.seq (.w4 161649738074886846 210484993825649206 63265088765926890 113799868008046118) (.w4 207380329194392138 71437616775662594 207381686659125226 413841593202968706)) (.seq (.w4 432147392657697770 448323124310257826 65797166206356950 205830516234160203) (.w4 94654660723018462 71464392615856110 48766443806065497 210476691542583542))) (.seq (.seq (.w4 218494952836865959 110271629732291046 168817213707595906 361663964232619870) (.w4 68052823029525309 65797166068336534 146580819481630395 302374496094716614)) (.seq (.w4 123644130666291686 98447863886318278 63545984681838650 51732062992141406) (.seq (.w4 16961463770619814 210478065834595878 34269692381694130 146591307714570279) (.w4 337711433815490902 210478065664463346 204705637480105226 74101292009457582))))) (.seq (.seq (.seq (.w4 111395661302794170 85079666669456458 9894199194881342 432982999662526634) (.w4 231724830911835902 242142656485467262 157566654493296062 116886068317064718)) (.seq (.w4 103515650462786798 125471325670803206 168820709879120354 414262804982208350) (.w4 45391565994797130 78322591997558890 103552539906609714 65233937019767493))) (.seq (.seq (.w4 98588734523247342 436922910694639374 436957107199741446 298442543702155609) (.w4 168820705514430922 398508279828551518 30048718642020794 39476871926579210)) (.seq (.w4 203718710579364966 70950925833882 395543228754633190 438046478514984438) (.seq (.w4 302388175467393590 199642215464239210 202353546793783998 80856682903308549) (.w4 30896609683642378 230039898039326326 436923340369238458 193566482))))))))
def a12 : List (Nat × Nat) := [(1914,13423181902),(1549,71454564539609765038178089290089742382),(2135,2832367524427203727479275746514004811893399597),(3049,2274948268214855832080847752733525910332440600),(525,6021549692794816430366895004734076795122589836),(2570,23386847581880653539855712152972646644629636219004),(2667,7068247706566954394518230692428225274696352219472061375945465159179681822),(765,10953135087443124483502857375842476),(2964,7379472328340831469614),(1763,180357525268291674649334600594276026076577364575641645),(3183,11693407044962990272327885856005288285231928041476),(2046,60453412198642770384789551),(2889,7379472328342845005888),(1473,23295503717300131710659047314546404865672607932556),(530,42373909286558642603407490173220511791),(507,190835670069393912011637366407450096234599648315572254),(2025,2819557024316616906323228759506975),(1454,37638172456317776794150908989576226893206358466699),(735,6654085632992416342004100120874755568834369152234362253479753269459148845),(3104,23386713755629729175917840333611327174013296402496),(1476,5289090865258497748906549769682670932270944097314554340369493462163821581951451983268097260000433474962606831085050849910798)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 215543314047901773 45387953843145598 16961464057006062 199499244884798442) (.w4 119281444661958186 74672312218628550 288023099261260338 395837988027313746)) (.seq (.w4 34312985617575694 431573404604109353 42293064865877466 66369083937063310) (.w4 44825527843883650 337849212092616682 92680633649538438 65797054672077774))) (.seq (.seq (.w4 210345364173424818 85079511941975510 126325264252994018 417225074037167654) (.w4 163892445425506142 423844748210023718 216773308079877106 76633712256555534)) (.seq (.w4 205831976278100718 119278876404943934 89304581821008514 231868785276817790) (.w4 215548343452641654 362895331041675394 77619613255270402 125901771636674630)))) (.seq (.seq (.seq (.w4 20903891597460630 301117939049898338 420313464974814882 406665974165081482) (.w4 168820654043108902 395545307718950906 448323124297019386 161645228207052638)) (.seq (.w4 85123076073140790 82555278321724905 300545948059117418 119982559303242286) (.w4 432567341522948658 84515741913261302 210338591249084178 67345446233517566))) (.seq (.seq (.w4 122093067606625358 88315396171051110 346849474993654530 126325263999895838) (.w4 63827524111774150 85079799625100694 375702554549103602 407085145780325322)) (.seq (.w4 269445725044551050 411589613132876239 94648312797277782 354311628553260350) (.seq (.w4 122946340329563802 118011410020239822 435936309427504986 410181344753823230) (.w4 432146529379757462 448323124297010622 161640834590379478 452271998504603266)))))) (.seq (.seq (.seq (.seq (.w4 271697837328412430 314344810290286902 492600591852002 368671194488833394) (.w4 163761023499568842 210334528244624798 84518949910679022 415813283857892614)) (.seq (.w4 448323124297011762 168826761697104370 85079799783960678 395555645737872370) (.w4 157522786660978134 123640591580207150 94377025315178971 7107430251539871))) (.seq (.seq (.w4 324904369643651266 88747525637213946 60870421861957810 215579464631830) (.w4 22166173743644674 41589188420502970 298443879531749774 31314484301079726)) (.seq (.w4 77058012140220074 45259792260206570 126325264287076914 250162103370717014) (.w4 199642215532533238 168826761697102178 85079799783960678 448327491986861034)))) (.seq (.seq (.seq (.w4 395837120714576370 63545237494466703 254385997617764018 254427564124211918) (.w4 104079845945453121 332633730298351998 235395687996654534 414267005359038834)) (.seq (.w4 125898271129010178 279443575576920194 384428823909040222 432137286467915154) (.w4 210195293999795646 250162103291680602 108722289068152310 77056659362614590))) (.seq (.seq (.w4 168826761697104370 85079799783960678 395555645737872370 163572248097394134) (.w4 24563499984030178 198094055846778926 217239588842213686 205691071272398322)) (.seq (.w4 285347196877867762 97921094764399342 22173917683196493 88741633006438978) (.seq (.w4 306174420972935230 438045533590193022 94508210776247814 307021182442999102) (.w4 397948187064207714 130681181467513534 395556513268697458 423844628051332566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163615875176104031 110270161121773722 121812769386856626 22166156563654730) (.w4 41451032537796094 300695679195743382 12882477686661410 301120683285229218)) (.seq (.w4 108723349742358378 423974263084222606 197812580940721198 85079799993930430) (.w4 423843026145972722 126325698084286458 124629469258002886 67493350696656362))) (.seq (.seq (.w4 376971657212534814 352338554915463942 83811440313311146 108019404666768610) (.w4 346849500764244938 410191940438133022 126325698084277694 63264514179150278)) (.seq (.w4 121961968333031170 269445725044674066 22033682811887531 49330196951799342) (.w4 337558868001752102 210479332987437546 337595053095849418 270856608797754925)))) (.seq (.seq (.seq (.w4 24982409619375670 403014070774596210 157556445045532026 125615396073704838) (.w4 66650477519122010 210345364177625118 76211907965813610 407085145780325322)) (.seq (.w4 410603570120828546 32864095579352458 448323124297011762 269445725044675058) (.w4 452272853492503082 30056922263494687 10766750719344650 123778726243146842))) (.seq (.seq (.w4 30086364215973718 403151651659391481 199648426143973378 12456185018390054) (.w4 30757564525123414 403178722698528006 13581853035277877 119424586488709994)) (.seq (.w4 410183187582361514 124635576565173434 403155237881327610 161649939822743058) (.seq (.w4 448323124297014762 372649756167057974 124765233187204805 402167425671954434) (.w4 122934713641541574 30754970287024478 108019404981480426 124635576565173282)))))) (.seq (.seq (.seq (.seq (.w4 407085145780325322 32864095715001606 438057512496206386 161650687112065590) (.w4 43700281020033375 403010785242316802 306890357750044898 126177602957020150)) (.seq (.w4 395554082101076318 125473889893167098 120684322616446410 106197900761696022) (.w4 410191833064343334 62003086377553366 395837120446006182 448323124310257826))) (.seq (.seq (.w4 279305474186121714 51866762027933710 84948012947943538 269445724764440934) (.w4 163889808433021802 452273287284207374 306011802093948422 300555504412067258)) (.seq (.w4 76917412185834326 130688074831039890 45248994469948982 210338591249338930) (.w4 438050365304543070 395556392758620726 269445725044551050 212868962501045815)))) (.seq (.seq (.seq (.w4 108729457439738942 414273735828517378 110832977614680058 346849466403457782) (.w4 123791151635040542 375702580318908578 407085145780325322 269445725044551050)) (.seq (.w4 134864205821185322 13444903461531066 124207626224468998 32581370710393706) (.w4 212684910538171 32593297810202638 100418704070738518 118583959323872730))) (.seq (.seq (.w4 30754970364881906 126325698084278770 410192052416229830 108019095465046010) (.w4 269445725032220438 64248628480651022 309097216375205170 157555633459110398)) (.seq (.w4 248343317757895126 143351283087376738 118855873527623266 108730380701076954) (.seq (.w4 30754970364876630 63274689098623978 100701055301650178 410603570154245118) (.w4 64248628480649654 269445725033147786 448323124297010622 389131570))))))))
def a13 : List (Nat × Nat) := [(630,419261775417448523846189303998208188833797),(1547,3434592464219738307351309132156201932339765253),(695,5006865786261673032860573798526083953631281198),(1148,109962706296896),(2055,2832532233555644734543667301959451481425166366),(2864,345747988801365539517788612213589353537567),(3100,628944269496915496641072463937),(2957,9371846803938463531105),(2926,16070643371584769996927074768958950157421271212528379671994413),(583,626458112663411771610829504609),(2968,1563334039106837808020364213055414608209150537595840168001)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 452264916082699873 417819351719554034 411872032905695785 32590789636850694) (.w4 417792173146571350 395826692265281270 438050365304540618 395556392758620726)) (.seq (.w4 98735338973244926 106197900438079238 423843463924090662 101131247970225622) (.w4 432146881247512350 115065469250022966 100420572468546210 246784403857410102))) (.seq (.seq (.w4 395545294546734722 125481272863828978 63274689098617330 100701055266653954) (.w4 99162091172859162 106197900438341390 410191833064343334 82128547286298382)) (.seq (.w4 110457425992813866 288722963851583765 84939547690992658 16971148836146818) (.w4 413699764826222354 30757560402906410 126325698084278770 414273220535202246)))) (.seq (.seq (.seq (.w4 124636234030460298 82124080791887338 347269845143817283 130675975573809950) (.w4 163581495107065690 36248426729245830 423976156909216922 326027739850279278)) (.seq (.w4 123078303121082102 210479328737691934 438050365304540618 395556392758620726) (.w4 98735338973244926 106197900438079238 423843463924090662 101131247970225622))) (.seq (.seq (.w4 432146881247512350 48063323334150431 45388838787295058 76915414784085754) (.w4 352338219916659494 438057512469868014 125481152604746294 410192052198378954)) (.seq (.w4 108019095465046010 269445725032220438 64248628480651022 48099542872698162) (.seq (.w4 45394813246579753 76915414784085754 163612327523715878 109004811941521106) (.w4 125479550509059610 452273287066092394 410191481234722310 63827747450326094)))))) (.seq (.seq (.seq (.seq (.w4 423839169013034390 407085145780325322 100735363517591094 3730928934005937) (.w4 76925976295706602 124635980601297254 438050365304544746 395556392758620726)) (.seq (.w4 386924888248880530 2040837578884750 423982281876908566 432850427257491434) (.w4 413699764795018882 210479333032660266 452273287066092394 414272868397026822))) (.seq (.seq (.w4 63828052701687178 423839169013034390 407085137190128442 123077439793999414) (.w4 76922384696445742 416236119063733298 395826692206562730 269448344775634702)) (.seq (.w4 452273287066092394 82167580250541574 146586922542505677 302656640890117822) (.w4 403152480777479822 163890697153490482 30754931710302038 395556392758620322)))) (.seq (.seq (.seq (.w4 269445725031837182 63264514179140750 64109012226606850 13031405749077786) (.w4 452271998501850986 406356617412030222 157558936164964838 305478679516753682)) (.seq (.w4 413708599529639386 123782489002020138 448323124297007978 432146976063040490) (.w4 410603570144939086 64390641726328278 138837929926133538 423844748428118302))) (.seq (.seq (.w4 211323941579493874 2331426367543174 62699906481727118 13019156240078686) (.w4 30761438719683223 127017501328844151 124635564006649138 330669521776452015)) (.seq (.w4 124204636781742438 269452218762068842 395556392758620322 330710847978154994) (.seq (.w4 639527129524989 392317592442839262 163890186409289358 438046371152336726) (.w4 13030289095986694 452271998501850986 432142680860467630 406109298399751950))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126324834489145830 63827833637908934 423839169013034390 407085145780325322) (.w4 124765851738250486 403155233575085854 337422116491568310 138837929904247342)) (.seq (.w4 110834068566116638 410181370523617062 423843026156727702 30759364036603898) (.w4 126325698084278770 384673247602749894 414127504900164586 163612138540174290))) (.seq (.seq (.w4 234834030732840354 134905999026880894 146581901670821070 36522931234867098) (.w4 81726805705246 297035417871789222 163901687986324390 210338591283162098)) (.seq (.w4 438050365304540630 395556392758620726 168820709879123306 126737808629241694) (.w4 423833452581422926 375419743802658155 422259107470576290 49059931806564534)))) (.seq (.seq (.seq (.w4 304353926330264726 168820709721970522 47500192991614814 50924093641393574) (.w4 7250092039802617 414121491948966442 227505515149462622 17392154588548606)) (.seq (.w4 276905481594932730 19071044260404906 32721846522806274 118574652151235850) (.w4 432146537703083542 161637943942122990 448323124310257826 121251769498938346))) (.seq (.seq (.w4 423981053202861586 423833452546428374 85650725640637803 63274143615879494) (.w4 227368531415206890 414122892100045922 146588932571205942 78969436701686)) (.seq (.w4 163610648424950982 127017475232305714 395837124874276202 124626823764848398) (.seq (.w4 438050365304540654 395556392758620726 126742331174884030 266314200720017230) (.w4 280146523267770590 13863752896021206 122518432694741214 393159143787397966)))))) (.seq (.seq (.seq (.seq (.w4 15412049951916882 57491270435676174 330249117145957626 21041249108567170) (.w4 210335954139415010 161637943942122990 448323124310257826 168820709879131114)) (.seq (.w4 199679534515030302 111400351407081817 205834853917076826 125893529767716938) (.w4 143344750501104290 423140219082056034 120832503353519786 395828053803347730))) (.seq (.seq (.w4 30754944801648398 126325698084278770 82125476636996038 269691900615006046) (.w4 134907733959967346 13442120259011022 304775159543300098 403714773330232674)) (.seq (.w4 59332209625209874 65796800922846546 138841907081576462 306175773904799318) (.seq (.w4 337992784594412142 395827873381287670 210338591283162894 161637943943302614) (.w4 448323124310257826 82125476454411242 388336004185266014 310121147040891266))))) (.seq (.seq (.seq (.w4 126325698084285418 82125476419154374 163859714553485150 103944785625067230) (.w4 262829821836199710 146590976977734298 281835232145510782 134909189817434322)) (.seq (.w4 432146189770756074 307024871951633902 423974267279052178 120827121746253354) (.w4 30757564405715646 161650687112065186 452271998793752042 163581516503920398))) (.seq (.seq (.w4 7533572738850582 77346324527120562 118574651918974982 300695829519601146) (.w4 420325422075424550 210204626841702250 423974267279052178 120827121746253354)) (.seq (.w4 30757564405715646 161650687112065186 452271998793752042 384428823079005966) (.seq (.w4 163759774010511210 423974267279057430 168818304633345578 395547643821230366) (.w4 161685377839999986 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2397,195617498454286674416948715537),(2155,539803519724545343101336150081),(858,29319366003985367743733765),(1148,4888570806228875246429960485167110)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126325697826861217 269445724845846982 436219571462246899 412584555101753902) (.w4 258196604123818526 395829119190503974 110833978331694854 410603570146118654)) (.seq (.w4 375700660106496770 410181370524142538 372329248274984718 407085137190128442) (.w4 206260514470735866 441570434956733826 105062800764111706 124635576565172230))) (.seq (.seq (.w4 143344050466884443 402026696459235054 108721610393071378 119137572075548094) (.w4 163760628721717810 22457926706072410 123791933381352294 161641994221060970)) (.seq (.w4 126325698084285426 432147100599660998 118010404826842886 63546002179294998) (.w4 64390641825285898 423843464243382050 436334711849422294 448330846392887966)))) (.seq (.seq (.seq (.w4 161650807405747370 63827657548049394 98735338973244822 106197900438079238) (.w4 423843463924090662 101131247970225622 432146881247512350 206260514156425326)) (.seq (.w4 367830020905314634 163760795989649854 246793483144465242 395556023365734018) (.w4 258196604123820194 395829119190503974 66219254248451582 114633813216398250))) (.seq (.seq (.w4 124635576565173530 101131248114015722 432146881247512350 126182907346200919) (.w4 238624786059955738 412584555338475218 438048492742576310 163474472259751430)) (.seq (.w4 63273580761788982 109285956198532866 63546002179294998 64390641825285898) (.seq (.w4 423843464243382050 410225956770614742 347272108693721065 210483211381182314) (.w4 268291135549014890 330816404968374578 143345368953987726 130677130980437386)))))) (.seq (.seq (.seq (.seq (.w4 395554073472476534 210486595571364002 163474472093158870 395829119164035638) (.w4 423983441276873047 385562150148048734 126325264287083498 387101522081551038)) (.seq (.w4 163474815555676502 423843026198794738 413849254640464326 98589842656267354) (.w4 69033849073895206 298164689311958946 310126306288414482 119841607176884786))) (.seq (.seq (.w4 438057503870619162 210478065889119750 124634408635140898 452264851752033770) (.w4 385599215734565874 119847259318586417 74743320872290 138849285834613102)) (.seq (.w4 432146529359693646 100283339688325282 269445724996578042 395837988027306534) (.w4 15800844723367694 27514928779429406 452691088658599346 23996654468662094)))) (.seq (.seq (.seq (.w4 19493896631418894 16397036546884126 310122372081975698 16959861945739974) (.w4 330253455151267846 123077517068674178 30754931710168510 448323124297014442)) (.seq (.w4 198094055964617706 387102162031678142 163474815555676502 423843026198794738) (.w4 143354044838351551 168817677518833846 163474472188979962 438053655336915442))) (.seq (.seq (.w4 423844627918041654 59860689370819570 1486318556873522 361595445775794) (.w4 46091946241101186 314627668478334526 284083329734351778 92677180160023454)) (.seq (.w4 213012457272578330 63263620651223778 121108300509939458 14013544411106698) (.seq (.w4 71994407059882 296182050742544494 125895762976511514 17244137168250526) (.w4 102116169805276814 205272024500733938 121253706434029950 63826471815425002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168510038981805842 126739092719345398 157423202376396559 423834096772258614) (.w4 123920301463248502 322359868049401870 98030161119609970 120967472666316002)) (.seq (.w4 71994699484530 296182050705320046 125895762976511514 364445810240717290) (.w4 71568129151405222 373734664732618082 395546411392108390 63685661310125990))) (.seq (.seq (.w4 201056345559117106 278879908234729034 13725618411474354 116044559773278890) (.w4 63263620641392406 333061345974880002 47499484301951374 205273527697735682)) (.seq (.w4 278912996624371150 97326323376917321 113930864558152838 168008205026790230) (.w4 273672556611574793 1764344766203558 212170819679617034 34421171630446434)))) (.seq (.seq (.seq (.w4 92683227701252782 71577092841744610 116040324835514278 121108300509940558) (.w4 121951054554930794 71818605830486 296182050742544494 125895762976511514)) (.seq (.w4 347270278766075070 347836179585635874 68897398284421974 205278050018461462) (.w4 141347703718488446 86204346915817718 319554433889669150 121819551397910298))) (.seq (.seq (.w4 121667569422237738 291121608561722730 61720984586494154 92677180160020518) (.w4 347555653693153990 213012457330125810 63967144932349894 67346429447703266)) (.seq (.w4 63122694190729142 273949217015668350 199217636417801590 71994402350330) (.seq (.w4 17244137168250990 126745230267459214 408775151250771110 63685661312620358) (.w4 395554116499483954 259449579112147955 314627539544769906 50596349320043426)))))) (.seq (.seq (.seq (.seq (.w4 199365250397312542 12044495026683959 127015890438261446 168265383349257174) (.w4 1911194166430282 395827911891426334 205410231978756950 116041050792072914)) (.seq (.w4 63122694219171706 121111006464249198 66219090770599530 333067689445099286) (.w4 53280261345977998 37929082015907842 199082216037484214 125895763208113634))) (.seq (.seq (.w4 124347835412850334 90569711979965418 123927731626511054 267058689536887426) (.w4 66643906173141598 40048669647507998 347836544516818334 121111006196206306)) (.seq (.w4 66219090770599530 199226338019182358 364158253316515066 407228437896080362) (.w4 31455393657064854 145035112289732002 213857152899164386 347836544517871526)))) (.seq (.seq (.seq (.w4 63263977412431330 64248628456261378 63826553550867822 19080094091380498) (.w4 205273527697735682 199365250103184846 216008940217247862 31464516167598737)) (.seq (.w4 253262240748340642 395830776740380726 347836544516817386 121111006196205434) (.w4 66219090770599530 333067689445099286 19081051675633294 364158253316506262))) (.seq (.seq (.w4 395546505817431230 34422382901767155 127020198199362994 66644327011389566) (.w4 101827114116910542 66220688640642418 37939875115247246 199082216037484214)) (.seq (.w4 125895763208113634 209640963724093086 407085128599930790 395549211595052746) (.seq (.w4 361488852910449914 215969404806832838 121253706434677474 68897398284420954) (.w4 205278050018461462 216008931457306782 0 0))))))))
def a15 : List (Nat × Nat) := [(2810,1638572),(3011,691495977704281795078577910454122969563188),(1981,717041841035362900964304486771786932279597351106109993741920902977404833150140428),(1193,380174031844939869068246294334827951736199302454829120),(13,33616076563854709818474248820900271420005620482054),(1949,23020613487680047599356950574817652373811733282846),(2812,39880410003537454778241546716763873325),(1534,23111957340013229031744680876862424573287957225516)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 314590062857492473 62418611577494434 150801440892063942 209632180628040690) (.w4 407085128599930790 71994728719610 124347835412850798 122801487326325738)) (.seq (.w4 252553468092420334 351897416309722 291125096107808318 347836544434248610) (.w4 63827249488399842 333061346098218770 53280261345977998 40041359816982530))) (.seq (.seq (.w4 232680367781521542 159388356009597750 61718514839392794 66645314740493742) (.w4 98027476916307954 120967472666316002 63685661312620358 333058987894844722)) (.seq (.w4 373731516650294438 253268618897693707 365010383692042206 67345686673168294) (.w4 333067689445099286 357973277369605131 377113661719513702 252564660785580618)))) (.seq (.seq (.seq (.w4 205410231978756950 347836544516822738 67345686697283042 408774055823089258) (.w4 63685661312620358 205273527668780338 252600687189626318 122804146967354237)) (.seq (.w4 274372657864053278 91696974436442166 68897398284422510 333067689445099286) (.w4 395546505817431230 156262170794208242 120548915358270354 389634500441477230))) (.seq (.seq (.w4 17102390212365006 91843711797627494 50746552929426306 274378971487212002) (.w4 347836544516824074 91693465456283106 124349952653331814 120965892136443498)) (.seq (.w4 63826553550876002 333061530781812498 19081051675633294 395836257344094210) (.seq (.w4 232858998821788683 145597538076132726 123649774221463066 93663583877663438) (.w4 247771150847643774 149403983213046238 395831893457572030 125901088735303590)))))) (.seq (.seq (.seq (.seq (.w4 408774833190545054 63685661312620358 364449890327407922 395553824250594870) (.w4 34422382901767155 163330826803023362 349811649702469286 116049464551085990)) (.seq (.w4 245238949782953598 63685661351683742 53837064310074674 163334430192766258) (.w4 247488421637850342 124348071536955934 19070387396351518 127026696468629126))) (.seq (.seq (.w4 247528141789528554 333059971748532513 28078011804326923 126030474924988950) (.w4 126172646779715594 219488997484855686 212308928800170666 168393455267947846)) (.seq (.w4 63827833454271910 124349952969738002 19070387099215098 55944798787142982) (.w4 212951260135426 373732216591425762 126322510927828510 364445810240717290)))) (.seq (.seq (.seq (.w4 58196594416845199 31456175538642738 120267891131483554 122091805045759754) (.w4 110841387208742822 121257769470330646 14998706735484274 364158253321617950)) (.seq (.w4 199365250103184922 237776692255238262 267023888170689342 145316436945744358) (.w4 245520394874717054 213013741561646502 120967571418451406 333058962076407622))) (.seq (.seq (.w4 19081051675633294 10777531087127190 296182050742535222 199225320169084442) (.w4 245238949784784378 63685661351683742 56657083864296754 31459950691550162)) (.seq (.w4 162908760485201314 213006715127536506 120967571471539838 121952729543415622) (.seq (.w4 364445810240726266 364158253288587806 296182050742535222 199225320169084442) (.w4 245238949784784378 63685661351683742 124071087902010674 163330719404328618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 113935138191252178 125896183884883670 116040857668226530 347840186569006070) (.w4 407085128599931982 122383673749178027 213012727730739814 63122694190733254)) (.seq (.w4 333057226905422050 395553824250593822 20899983043505127 157427385849942082) (.w4 90989567328586110 152489590839774658 79166780732017198 80011188481755394))) (.seq (.seq (.w4 333060130303182630 91104407490729894 45530800397159878 347556091696064754) (.w4 308711462510960647 208089179186989710 122941688877621238 44131890976730086)) (.seq (.w4 213011168788809122 274652006756189982 273949217015664078 347271773363047798) (.w4 251853590164084258 63827833484283418 60448583431292690 199219990274048006)))) (.seq (.seq (.seq (.w4 125054525135069526 333065881321810302 395449229103148386 57915171037840945) (.w4 355724247658731406 212951231177046 355755265901797602 34694769521791341)) (.seq (.w4 280992774621171142 50737211255230762 161360459024499174 71567046822269154) (.w4 347836544434247590 91693465456283106 63826553550867822 121952729858377490))) (.seq (.seq (.w4 199365250397312542 49329071650580598 364158253321618998 154607550639411567) (.w4 44122592252206674 161360459024502750 120264975071517570 91696974464753418)) (.seq (.w4 63122694181291898 364158253321618758 245238949901700614 273946231956638798) (.seq (.w4 60458830905806198 199219990274048006 125054525135069526 333065881321810302) (.w4 63826553550876002 395548975611578130 247775905625975783 162911530719324638)))))) (.seq (.seq (.seq (.seq (.w4 125896183788547046 67345686697283042 121253706487766654 68897398284420954) (.w4 395831872153523914 63827833624274590 149076896810338066 34131660663097810)) (.seq (.w4 250030393846336966 63685661339747914 72162232446258 296182050742544494) (.w4 199225320169084442 44125770621062650 213016352806211782 250067403556724350))) (.seq (.seq (.w4 377113661568658809 150948586409634298 279583161840373962 251853611641540766) (.w4 213016353034541882 116040857668232862 121253706475177850 68897398284420954)) (.seq (.w4 205278050018461462 55950884004801514 76525767434322 417932760278705290) (.seq (.w4 21322779653116518 153338559588532706 124343604860621478 373732216729964026) (.w4 63827558486051554 269164142678050578 213011142956885270 299150301558576842))))) (.seq (.seq (.seq (.w4 124348097175956422 373732216729964026 166000921971991830 45570262479212542) (.w4 372886185351915761 45532715910376866 51306543413666502 126737585135094346)) (.seq (.w4 205553370446239690 64117331555456962 71004118108407578 63545117092415238) (.w4 121249141077509898 63685661312620358 162348907056409906 165684774946805670))) (.seq (.seq (.w4 224269038349132958 502577784096318 103233836263342082 288873906426154154) (.w4 166009409068935358 16971054336388722 125893477999513862 118019789388064414)) (.seq (.w4 121117031981975318 31459881723438358 395549211646825066 200058363355234787) (.seq (.w4 22314586594673202 106892633141481562 347836544516822730 107183668736232930) (.w4 76646166 0 0 0))))))))
def a16 : List (Nat × Nat) := [(1423,12706086169054281297047450351600094127418636435340062726668300),(1794,42208100543475087555519253624201265197),(426,4259956881899857404107617667322458413036208186),(2527,1267265601220793554661343423555866150433006385771098961835515988525062),(1776,23020613487680047842745870353216523825992432050220),(2812,53199082463660704006774848),(364,189335438170298194154907410117274046941029901867114541),(120,188590711931798434010079745660231281203635679444443148),(584,4564435453258849540365156809159327739698612328973620591678471942692979758825927867382542687633419)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81137578032563985 121117031981451014 418731723740611994 232709486541997746) (.w4 82264861034880206 118021151162695922 50458085454055190 166011208482489214)) (.seq (.w4 347836544629550714 213009983577460194 106198506161116874 418389791761041190) (.w4 278168206248317017 198088017239147038 106900720560969462 107184364287230442))) (.seq (.seq (.w4 63263977123677974 114068694284175106 418628725372947070 125055873532634390) (.w4 205272127315061118 64390641843771090 221850234263242530 228065986817885466)) (.seq (.w4 421721471062713126 52707330069830766 351845923489266 210904539003430538) (.w4 197390733546166118 122939262338412146 16963263481720442 165860669801827310)))) (.seq (.seq (.seq (.w4 125893478128879026 67354293580146334 64248628480642046 121253706484747630) (.w4 209640963751348058 407085128599930790 165582609605926370 395548975601096614)) (.seq (.w4 102115972398351795 205553370438897170 63685661596526238 395554219713703218) (.w4 375138462065534911 120545530785503710 97322951841884094 93667157393476130))) (.seq (.seq (.w4 247771151097207678 51303700356999646 373739015537891242 67346571197876962) (.w4 124349952700516470 408774055823089258 63685661312620358 213011143181675826)) (.seq (.w4 51346070074371058 429324104189022469 124348071586114582 247775905625970467) (.seq (.w4 208366737387497950 279583161882972778 162342258451094518 125055873613766114) (.w4 67346429463964030 273949315943042126 209640963699445110 407085128599930790)))))) (.seq (.seq (.seq (.seq (.w4 51346078841509578 280285810007675405 20058878135831962 245094986706262234) (.w4 71567046591844586 211576727342450 296051904603300058 113933420063690234)) (.seq (.w4 154852781372803926 123920301349604450 444383419139562950 325459318278656526) (.w4 368951243841804158 208366221875152138 249467298075713766 101827114223998674))) (.seq (.seq (.w4 63685661358360442 407085145780325322 47780431011843442 353602559869514) (.w4 294774671542527258 17244137118309566 125049100527675022 347836179364255582)) (.seq (.w4 280249883808435030 223843587293515162 167126418157410862 210342275999666454) (.w4 398044206292342622 153620051675775954 127019236214248070 121106642628448934)))) (.seq (.seq (.seq (.w4 17249372492464566 125049100527675022 155977448673318750 124062829981664110) (.w4 267333829191209614 259456017569484314 296327199148288246 63827442605040830)) (.seq (.w4 1760140254054162 334181176890819918 17249338132595750 347836544594159246) (.w4 268216891904822754 368806735093509537 259457353117139286 268180375879231734))) (.seq (.seq (.w4 92680762361324230 126737585135097634 213997851675793354 116041050653263646) (.w4 63263667889441614 63404177747150594 68897398016384638 121117031981975318)) (.seq (.w4 347836544594159246 10913578819194338 60589122991226930 205273527669817354) (.seq (.w4 326730898052582862 62418616198300542 125896183918435250 258898015231747742) (.w4 366942943747446474 205273776610017886 279722954479413439 33851104866148126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 21323299504849466 210479332855189778 288969861109187050 50466413365634118) (.w4 330955403013457646 63122694220484046 20627037853134130 334181176855168498)) (.seq (.w4 17249372492464566 347836544594159246 367014608730263010 166564512048154161) (.w4 407649904115524942 213156540411219330 70159564296883342 210338590939744014))) (.seq (.seq (.w4 205270718565784766 245062603866314342 127024123873789974 94654780704885902) (.w4 166854263318055798 153620056283743102 122091955201190078 118010709805566690)) (.seq (.w4 47784098998586742 54537286475121046 258895639998563898 208366977669338826) (.w4 19357828095869418 294774671818948618 125055873532633310 68897398016387454)))) (.seq (.seq (.seq (.w4 279904103218874134 50455349804871377 14715375334164206 90005405667102822) (.w4 275078849291946482 211608745972407726 167270918031482062 124347835479957262)) (.seq (.w4 407085128599931618 352434323390514 294774671542527258 125898718120968682) (.w4 210484319237514910 166565568521607943 127017479479959178 166854263629095938))) (.seq (.seq (.w4 328411889199421294 144331381739429070 167978733130423046 98030161088550690) (.w4 68897398016378746 121117031981975318 1765642003752590 334181176855168658)) (.seq (.w4 125054254212776998 258897224958552446 372855150913984202 205274292064820018) (.seq (.w4 63827249331771086 113930864820815634 243519705745139358 376129602962000526) (.w4 159254568040860222 67345686547602354 121117031981975318 347836544594159246)))))) (.seq (.seq (.seq (.seq (.w4 205273527554608610 283984472509713870 247630469255866301 407085128599931438) (.w4 71567841388596390 325285875807496574 208226021171201286 79403299183518)) (.seq (.w4 125901088735961274 92679430926706334 121253706740604806 68897398284420954) (.w4 205278050018461462 389918104732019690 247777906849026010 213014853924363294))) (.seq (.seq (.w4 273947576310893282 209640963699445110 407085128599930790 125898718120979442) (.w4 210484319237514910 395546505817431230 224408826772758407 107459659041935594)) (.seq (.w4 62418616139580522 205552069104964014 107174395631835046 112241748394051450) (.seq (.w4 273949216962840358 63826471815417206 296051904966362898 373732216729964026) (.w4 334181176887023454 395546505817431230 50457248263870487 267054291297699566))))) (.seq (.seq (.seq (.w4 122093565943028926 251993138273365563 98026463190652938 64248628461767214) (.w4 103233260872469674 373730584432151170 407085128599930998 62418615880817659)) (.seq (.w4 151931021404603830 330945417583598586 347836544594159246 53557037790858722) (.w4 205273527669817354 90568251710213582 251993442961002010 416376753499998822))) (.seq (.seq (.w4 120685387900585830 274661631777638166 66680743920209358 216529339644448825) (.w4 160796362194616954 45397939984084258 160656200351287022 216948872202623874)) (.seq (.w4 213014089412190086 274651263752669922 205272024500735438 68894700919393650) (.seq (.w4 407085128599930714 296051904783133682 373732216729964026 208398601593760746) (.w4 162623548658625585 151496938 0 0))))))))
def a17 : List (Nat × Nat) := [(2543,5132033994853328566482706407440442),(364,435806883542308487223566663725),(792,2256059446241684171225872490543058792276602980570836877323),(1905,856061002979035851881514585480601077286066539726793243130120900821004),(142,1698628041617044056306853880569994745708846265450812188465102323826699),(2607,23020892275581074060458905241103781432060213837836),(803,717069661699221413361335886919671607274356551169771199488280289625379025369399312),(1987,47136773258726796041432645246944042155727124529156),(1479,626455997449055815081628090426),(1541,23021327138751648936636237319625298171939074293805),(1790,347121415027719425022053669083357309829178),(1480,594264417939446192655586295853),(1155,2341879196530106985166652979159019668887376180401653760014)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119423913016365289 205276302170594718 63685661351677154 353692723522866) (.w4 295900575723889946 373732216729964026 126043289729207834 31466307251805806)) (.seq (.w4 205276873289704566 352434334010830 294774671542527258 63827833484283418) (.w4 347270279029393170 125055873532633310 398052281010825598 389076432705913810))) (.seq (.seq (.w4 255374630310707542 144619028783498198 166986080196303686 124347835213882382) (.w4 210203862110897942 20619848079442230 6273016631985850 37374833327276470)) (.seq (.w4 347270278924795906 125055873532633310 231696884692887934 153900294267667394) (.w4 270856789312472618 201474839356053602 326730899324999270 255373277345022846)))) (.seq (.seq (.seq (.w4 124348105953842890 294774671703611222 334181176855167562 212817827792254) (.w4 347270278767911130 373732216523268318 64390826504820574 347841234621237026)) (.seq (.w4 407085128599931982 324756828155910062 279578691013251706 205266153010964930) (.w4 296051904703045246 334181176892266334 125054254212776998 245238949784398206))) (.seq (.seq (.w4 63685661351683742 124071087991532850 398221583174403746 266776333980868010) (.w4 126744783511297886 373732216523265738 60589247634147886 127023269395890186)) (.seq (.w4 63827833579838266 9897485151045394 278312491370086570 154886405941963054) (.w4 90987767737289350 125188218753059358 126036771064719602 213012693582420806))))) (.seq (.seq (.seq (.seq (.w4 63272906625324974 91692425785837314 112240090495519822 63545117093463846) (.w4 124349952969737994 159255976765100562 58064183772813002 211042703793401834)) (.seq (.w4 122101649113940010 152360831662884290 267193980712849382 67346571310861662) (.w4 274661631777638166 121108300367072718 347276171541155210 294774671703744734))) (.seq (.seq (.w4 47782183332020534 60588079308275966 54537071981559818 347836544594018310) (.w4 368524989814476258 205270486872953362 350368878746832871 126887097261951518)) (.seq (.w4 159255156451381222 124348071586107922 63685661311175214 125898717993446706) (.w4 127026988642805406 389254679578054631 97604173413559613 98030169860808558)))) (.seq (.seq (.seq (.w4 63685661311174990 407085145780324578 222446323054976879 93945226343950626) (.w4 123920340040753006 85922888858798282 120271610619954982 245659212275977318)) (.seq (.w4 373735961767119882 245242759436503598 119426434113939102 121116688373061410) (.w4 408774055823089258 68897398016382666 395555134274864918 190353292186257831))) (.seq (.seq (.w4 188805072439149862 186834734715835626 184019899046761638 182753394793846586) (.w4 181205329665266962 180079472706655546 179235090725410142 178390687269328258)) (.seq (.w4 177546296698148246 176561164343514558 175857498375787986 181633026957579746) (.seq (.w4 185705330141367710 189227572672397970 202883038941227250 125192148486526610) (.w4 231449858771856182 180922944165579174 126036771125009594 122941688877620098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 213997851668584382 91692425785841606 124349952664341382 213153340824818866) (.w4 347276261735601566 352563145934482 294774671542527258 173886490638100094)) (.seq (.w4 171775363886027582 170227199973073754 168960519626625754 125049100527671090) (.w4 126318319301896574 120271610820496922 347840186685263846 121108253335293006))) (.seq (.seq (.w4 120965892136443498 408784114571351842 63685661312620358 63264909440653002) (.w4 154435637311244034 32162976503630294 345450135954197954 211040650738606102)) (.seq (.w4 398076031025742810 160656741509300710 122091955465690074 213007569806503290) (.w4 274651263752669922 296051904700812750 1768214413514590 19351677398484302)))) (.seq (.seq (.seq (.w4 15420953375082170 125049100527534086 143204064569403774 120967567171987158) (.w4 408784114571353078 66220688640644810 208369335554742086 63827833624274590)) (.seq (.w4 409592703699453714 213017697221420782 67345686697289374 34739398503892758) (.w4 34696681048576473 119426434144083722 51305173432998902 124349952693839518))) (.seq (.seq (.w4 205272024500735342 395546411392109938 63685661310125990 409582842444066098) (.w4 330948797626784670 98031801836310698 209640963700493538 68894700919393650)) (.seq (.w4 407085128599930714 124349952730271898 347836544594159246 149821479825903074) (.seq (.w4 205277706560144818 70724665144749034 150243876874422290 259321258589227450) (.w4 122796720695219958 52991407431158766 406530167482292094 371621656634140918)))))) (.seq (.seq (.seq (.seq (.w4 214276577883916926 98030191335904978 118011680473155918 106188361315846114) (.w4 120965831953942754 1763782202436962 334181176859100494 39767336269448230)) (.seq (.w4 114075875562555118 121109189620601014 66219090770599530 347282175768987414) (.w4 210476730031087838 149818851213643942 395825751706113958 23620785001146750))) (.seq (.seq (.w4 281124024222292401 13725618493525430 211460389375115306 71568163275348678) (.w4 17523387414023566 150519463341272442 150106630983583470 70159963732645802)) (.seq (.w4 121108300313200398 121951054554930794 63826553550876002 149960357624481554) (.w4 347276171461205630 59180167736533214 352279709942346 295900575723889946)))) (.seq (.seq (.seq (.w4 149824052163314726 125901088735958950 205273768016815774 14332119083461610) (.w4 108441101932105857 148974413171858246 381336954435342458 120264777407071818)) (.seq (.w4 245242759563513370 63685661351674262 274653784952352050 60589295046430158) (.w4 71509369225226 125051758976245946 150388621436594558 51310885702278558))) (.seq (.seq (.w4 330948796509826034 409624145936847018 266772464221094874 149962217241912974) (.w4 395825751654469786 209636849439804786 125896183958015350 68902405952054942)) (.seq (.w4 110832827283343918 274661631777638166 316988089185930702 138700576559532886) (.seq (.w4 362060251954488982 63272906492543466 70951091373826 130534714133915758) (.w4 347269827948909086 274654180289484322 395549211765837262 254139835833025971))))))))
def a18 : List (Nat × Nat) := [(2672,2810221960617318353048796307063241913240231948),(244,4259853442870314821695455142504424360726839310),(2765,386144446535493998553884433302232187053867532623642628),(2812,6494028621052332032064),(364,31904960869474148029642416429180870701),(1805,124528694459199235497894028)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138698145553392581 163186683412028470 373729944638521990 66223252710819902) (.w4 2475329298433814 162914764774778510 333059249890860670 427597240953280422)) (.seq (.w4 126176142762115674 213014613430443522 407085128599931982 211731460462114) (.w4 373732216591425762 266813708678534686 280986022651433497 449868341605107318))) (.seq (.seq (.w4 266772889239356646 14994622153294314 364158253321617950 364445810240716870) (.w4 213009983485186582 347840186569008378 407085128599931982 138697188159823263)) (.seq (.w4 110839020620419310 303653554378835734 70508670034262 296182050742544494) (.w4 199225320169084442 162904869308403194 333061766741696126 371484010462158238)))) (.seq (.seq (.seq (.w4 172199835431405502 12322194725742230 172619891897467258 173745744557839206) (.w4 74250533633594182 85922180173072942 172479068406613798 159389000421806614)) (.seq (.w4 175575353382475686 32299646575612799 176425018173886310 178249455858291618) (.w4 179938357259867094 182190217204667398 184302134231241806 186693958570284166))) (.seq (.seq (.w4 189931010999653590 192745850963825962 194575498444084594 196545887707534758) (.w4 108444237176580374 287884332982014898 289995661582733550 44129885278116530)) (.seq (.w4 350227071727764898 251853611868295602 187815744068721466 162909232792798326) (.seq (.w4 110837307071731626 205412138953940606 333060976543339918 47500085592135590) (.w4 20477496020893698 125051333910790150 347836544503982462 170930909026652950)))))) (.seq (.seq (.seq (.seq (.w4 347269827836973802 66223252849630054 169812202952918806 208929957729342162) (.w4 395553833219855906 118714955588873531 132233902056838963 133459480825105982)) (.seq (.w4 30899105109056254 22740153190131726 333061345917470110 364158253284655234) (.w4 142391679979301866 168252722069969501 213011344866611226 34596401989102570))) (.seq (.seq (.w4 252697035927398669 216532466388110542 121814616248093998 246932403818662742) (.w4 74242016750802858 63263667936627938 64248628486276866 63826472119901030)) (.seq (.w4 199365250466252562 296182050696276086 125895762976511514 124347835412852026) (.w4 373739015445351954 89863043701517290 237779691104308810 31314342634789006)))) (.seq (.seq (.seq (.w4 132226772334740714 333061796889040842 364158253284655370 231837042180685894) (.w4 94368697281612270 360784732578323018 22740153571410450 199220415391139230)) (.seq (.w4 70950716515578 17240417853843566 31314484412583623 141055104410387690) (.w4 137856151977663390 362051249703030582 31318384025993862 98030161311767102))) (.seq (.seq (.w4 63263667886032662 333067346167531266 364158253284655370 347270279029653574) (.w4 205273527698003490 132477002819374542 362092537329426486 236795598240419621)) (.seq (.w4 22729673788556142 199220415247097910 70950716515578 17240417853843566) (.seq (.w4 33997649129544267 158834751931486234 278178368195340810 18515554758757782) (.w4 31459529645824614 168112478408880626 214138597753952202 81137578016049906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64389842670257926 333064429884737314 364158253284655530 199082216037483238) (.w4 125895763208113634 347270278652569246 148032724722718242 290143395608072101)) (.seq (.w4 258894450629611630 71005857677252298 395836609251051270 199365250089428218) (.w4 256963901515966582 333059310323568313 80715692035452807 148136070000354282))) (.seq (.seq (.w4 214280082385477426 19070387271702470 168403518045095290 323250897584071930) (.w4 317023779114265089 323207423795202774 449449603683125882 124347839665214138)) (.seq (.w4 69456276297288418 70159564296882434 205273158050449166 10776582178932570) (.w4 296182050742535222 199225320169084442 199365250103181382 120264060125259894)))) (.seq (.seq (.seq (.w4 119982349206359434 213010030842682170 347836012005494270 110842843464801414) (.w4 449492776687044374 168541717257848437 449446515953959806 213009498161090046)) (.seq (.w4 14998706735484410 364158253321617950 199365250103181382 119278682959063158) (.w4 395553326262717786 407085128599931982 136423528019598470 237354180133723030))) (.seq (.seq (.w4 249892392318210082 252554069645403822 213019251806253542 63122694181293518) (.w4 19070069568777202 211731489423362 373732216591425762 17240417602704926)) (.seq (.w4 119989830826403470 395553326262717758 407085128599931982 320085950183189818) (.seq (.w4 31456557633439226 167693839279916450 140923180502816286 449446124824375698) (.w4 119278691728830342 256923769091460434 347836544516817386 407085128599931982)))))) (.seq (.seq (.seq (.seq (.w4 333067345904213630 58758483370377482 347269828017848322 407376731389498914) (.w4 161085181668531335 364625812233330394 132646966349867121 50596349320299754)) (.seq (.w4 213010223868743218 63828052407290414 364449890515355410 126745221491918314) (.w4 61759978625502374 138278763535736117 333065104229994318 44262333377323979))) (.seq (.seq (.w4 363318131120383226 363605139088674650 125896183813964422 63828052407290414) (.w4 53279303761725202 347269828017848322 113930864781104674 145004636422481566)) (.seq (.w4 81561250954947534 168264649010912326 140678207110447470 61714615157199330) (.seq (.w4 74242016750545018 63828052407290414 124349952969738002 71818299909370) (.w4 347836179364259950 119986192144247166 63685661351683742 445090206554107186))))) (.seq (.seq (.seq (.w4 445121286090591570 145319026837497497 91699328078516714 333067689445099286) (.w4 247781531795105907 124352688634794666 66223252710820398 333067689445099286)) (.seq (.w4 211731489423362 373732216591425762 362057803923002910 364445810240716870) (.w4 140924529180743590 50603981159998406 9196838169289978 32299646832023058))) (.seq (.seq (.w4 449449462039119082 205273527695779954 9369207131543462 2474019274163278) (.w4 395553833026135694 348828720680183923 91131438588693958 50737211255230046)) (.seq (.w4 247771151066930046 132508393416500962 125893478135828082 91701879065618078) (.seq (.w4 199226338019182358 49329071650579706 364158253321618998 364445810240716870) (.w4 335733064570149759 168684567905511902 91696974246779602 348865472512984854))))))))
def a19 : List (Nat × Nat) := [(364,3894648543636980960649709036765229),(1895,40047070612773097570279647036880298001),(2894,475422174168049682412886032429),(1484,9087150928327663274479813030838336),(1200,76775644910512727499841552),(1011,4549614747069117004207476553204718036093902859),(245,2501246756504903100395417121430553463185313711001396527115),(1679,37270968114980941964375600641877751288966498353163),(222,5760590594048623629026015622340619),(2572,5111761493604070738704787824574476),(1682,4549695057197217788354709199370500728145715211),(1051,2810220598158298145052849057230871374504239121),(3041,42208100543466020611872143905390960656),(2274,2329617735442882510367951681560123179934817355019225219084),(1825,435806883542276928490130858029),(2590,560827382389393870632530708281697325654074),(438,2821370972087136213759527958496154698629095440),(2289,2292179709580416540476252537061387),(2290,344399156092275153545381419097790829928465),(852,9335137979321101451402),(3162,2821317886708323760514570109011047258392051757),(3193,5111677298568682889530660008108043),(2588,343044506611110471887901349556894973771821),(1759,12756615667404922296384577488234162064263180783522662962274320),(2478,157164668737027043017694031170866165037522556459023258920767930374)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303652253254624953 199082216037484214 125895763208113634 412433521716340382) (.w4 317013436731692778 94372051671131586 247772709938989042 373734900951881642)) (.seq (.w4 76212148184746722 70159564296882102 58768065487505166 121952704048594946) (.w4 245238949778237114 110841387430779894 66223252710830442 395836609251575574))) (.seq (.seq (.w4 161262048668097670 347696605925019589 274655709325890022 431995067016348998) (.w4 296182050705319610 199225320169084442 127019223337474942 126315278320212794)) (.seq (.w4 205273158405924978 407085128599930714 364158253646290054 333067346112351738) (.w4 161262048628116942 161219721616757025 213013745945620470 364449890221624782)))) (.seq (.seq (.seq (.w4 211731489423362 373732216591425762 251853590262257182 245238743619800602) (.w4 445093424549799582 63826471942429542 256928356377364242 280954769577421810)) (.seq (.w4 50743430375085582 132649122232861590 333061345838173878 2464699212825002) (.w4 154181614580049595 391333568045981078 168393755596368846 347836497205072570))) (.seq (.seq (.w4 407085128599931214 2464355601949946 364158253591757942 213017310629275278) (.w4 93530972505026363 140812064147577734 205275202763296602 47509066545698726)) (.seq (.w4 40191666153391750 32312363183736038 50749048246439850 247638255875075898) (.seq (.w4 333059061052282790 211731489423362 373732216591425762 347269827795949086) (.w4 251853590484424226 245238743619800602 445093424549799582 63826471942429542)))))) (.seq (.seq (.seq (.seq (.w4 256928356377364242 18620091283090418 348396174294591358 205276254987944538) (.w4 373732216729964026 72076039619102 199365250089429102 213016352821946486)) (.seq (.w4 50747935673491070 357551154896995895 93524349919495410 348678834750823298) (.w4 258328777486045850 127019223337474942 364302843569314806 213018620647911786))) (.seq (.seq (.w4 373732216729964026 124349952693832238 66223252849630054 333067689445099286) (.w4 395553824250594950 365149789555174715 361495318035501258 277888999125483870)) (.seq (.w4 246785451517618558 63685661310129866 128987134476496178 124349952730934258) (.w4 407369227853959358 363079606788629754 127019236474818753 255231878359222982)))) (.seq (.seq (.seq (.w4 123920305675770838 12877731448693722 150811297768867050 63685661339749714) (.w4 5559270561885490 364158253311131914 274653806325338270 407368596384058830)) (.seq (.w4 347276253259967474 44309195804841506 62418611768206061 249705025280091386) (.w4 150948586398482798 127019223337472202 44122738190654266 110841387132719302))) (.seq (.seq (.w4 9371466227844886 149685432093836778 124349952730924150 395836617902325822) (.w4 199365250285511930 148514586796304502 141652950142101238 151233527297813430)) (.seq (.w4 363043438811090754 125901088737529170 118011925271881374 364452149348337430) (.seq (.w4 364158253316506950 395828122374312094 350229034631631034 407371160518725782) (.w4 133746878619919610 123923552791370646 350650224777308478 93662995709233694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119279636690964410 150807702987804186 363036961901053334 2182781975865058) (.w4 150664049102226550 9360492576714042 364169373260644354 347839203088868602)) (.seq (.w4 63827833341290878 63122694181291794 407085145780324746 395836257120755326) (.w4 418913614632627515 119983762241294334 269170640735637146 125893478135830218))) (.seq (.seq (.w4 74250430509557406 418952741713938198 154882548694064697 368387082486881550) (.w4 3037102408663686 210483511683252282 124345550579109730 247069309240841930)) (.seq (.w4 162488845818994090 354310855424940134 63827833325030862 79403587012370) (.w4 125901088735961274 19351552844441246 130406067242598410 270290994819471050)))) (.seq (.seq (.seq (.w4 349532236212929114 159252222766547310 39899170292439142 74245289660452474) (.w4 407085128599931982 347836544594159246 4861866819915234 219809556720320522)) (.seq (.w4 124060746720680153 118718447397310042 131663831287271082 133351521277750091) (.w4 368380751781371310 22739771170432034 63685661339752138 351991941770546))) (.seq (.seq (.w4 294774671542527258 347269814796616814 125055873532633310 166817293403105662) (.w4 399636787808900914 211464533986971654 389913303832140310 246932403818663302)) (.seq (.w4 63685661317597922 296051904705277234 373732216729964026 352472935241566) (.seq (.w4 119986609805403418 246962902486292582 117166924814690573 118721694390094710) (.w4 12318814584770354 2051377622624486 127720484031889494 213156845571084170)))))) (.seq (.seq (.seq (.seq (.w4 63828052390516654 63122694181291794 407085145780325494 210481948622523558) (.w4 373732216680546306 351992221208058 119986609805403418 325072208523499622)) (.seq (.w4 160374334770319321 373734900997234394 407085128599930942 415707151024331966) (.w4 132092061754270749 126738126326933590 294774671783431334 248725863007063522))) (.seq (.seq (.w4 136871423066704438 325325370896089454 210483511670015086 166566470575361843) (.w4 45247749201400078 12882572194291094 136872101671151702 246925140945469498)) (.seq (.w4 119986609717980710 71826890102886 296050302564771470 113939780989822234) (.seq (.w4 125893478128619026 98035066041607838 63828052407290414 448150055339755282) (.w4 124345443291836110 40462721586373910 395548975430832738 329823360627868542))))) (.seq (.seq (.seq (.w4 41730381405949238 497260968748746 303232583188155254 31463644484670062) (.w4 165860670120594914 418065105096213126 334051043740291682 395549211646823886)) (.seq (.w4 248057384839971967 144049082124407238 124346624380317294 373732216729964026) (.w4 63826471981091374 131529377352058642 395549211646825066 37656763849289323))) (.seq (.seq (.w4 70383776899202 59357828917954194 289005838982259213 56085699685718254) (.w4 121113789339729926 108446998856277850 397235956924754974 31466946950410154)) (.seq (.w4 125055873532628430 63827833333950846 165869324510758674 213012452989931014) (.seq (.w4 398967769571830807 350652131738321498 125893478288661378 91701879065618078) (.w4 160101316256401174 142841766 0 0))))))))
def a20 : List (Nat × Nat) := [(2478,47136260341607668603945773625015831515826430803979),(357,7464236253309369493875193312018438),(2894,6494028621051861770304),(2976,42040912566826718790007975366961397805),(2953,189339000859343420983540774556500172943465989542461485),(2311,155956116712241975272243204),(1754,3126671074473080591820371039031026581413642729596677210128),(1561,42040912566831554640869426657940209709),(287,343044506611110465237075077516978081341457),(2970,343044506611110471887901349567891029721133),(421,7728529028590919854655642479984712),(2821,1544941102841084067332210347871863611663460651615870361617),(2834,1373211048717465834908147146714870581739849772179568975889),(1089,1373268673901118927536303994809467472183201269354808582161)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 339780161893634309 197675185037710986 44402680046887042 139682942899661914) (.w4 166004925208924422 245242759414222170 162344706619289194 125896184017528086)) (.seq (.w4 110842177481942686 407371366751739518 63826471942429542 395554790997296914) (.w4 333343203326467555 249459102974804614 213012452957032978 373732216729964026))) (.seq (.seq (.w4 353478071754366 89863047989536026 409059830245821826 128572184968112654) (.w4 256084717163709050 129972030437403582 114070618728635266 396391166899981870)) (.seq (.w4 62418616198698998 214276844085773418 205553370446239434 64531147151316930) (.w4 63828052384614462 81137328912533266 112241387574986502 63545117093463846)))) (.seq (.seq (.seq (.w4 210483512046323466 125054254212784350 53561229448128894 378631066078740490) (.w4 12318681451668226 366981537477104274 205266320711689934 71004032209587662)) (.seq (.w4 82791995868934 352434283421882 2040785960117530 296047730202444266) (.w4 373732216729964026 248472441692268735 644874425410614 103232444828559050))) (.seq (.seq (.w4 144335178536395770 328423133531017862 366978088405631870 213012453165564394) (.w4 76211319278734798 63263667886032662 59186533061166850 37376001558512166)) (.seq (.w4 347269815068327938 347836544594155358 144583785462042082 160656123048303610) (.seq (.w4 335315884954064586 328412833942153842 349530505201254766 59183908478198974) (.w4 353602514519538 347269844895737114 347836544594155358 153579933765930466)))))) (.seq (.seq (.seq (.seq (.w4 45251374222220162 124347835228695118 407085128599931438 79403403912846) (.w4 125901088735961274 399628501657167518 139970993693987086 160372234299583598)) (.seq (.w4 394428010247557762 63827249331510194 124349952969738002 347836544594155622) (.w4 242814966036368866 154884502913486254 123922169666021618 236519023663322906))) (.seq (.seq (.w4 203301501815557606 126461453144497554 45250777145748538 63122694313545238) (.w4 91692739318318878 353302118075750 295900575749055770 377107317905883846)) (.seq (.w4 75336245907298 110838256178634938 376125797711285710 210483511788634170) (.w4 125055873532633310 246789892654836094 407085128599930714 205278058799770610)))) (.seq (.seq (.seq (.w4 224977693817154538 18938866909908454 42441305972346306 376125166173235678) (.w4 130398250092801114 219763514418597326 296047730202449754 373732216680546306)) (.seq (.w4 353602565115386 249464682208634138 205273158370794978 395553326402963290) (.w4 407085128599931982 17103391219551867 377110045060431974 63827249371089458))) (.seq (.seq (.w4 210483512046323474 353692723519710 295900575723889946 373732216729964026) (.w4 91872659854796514 357553212386904597 128145368058890854 44415753615776386)) (.seq (.w4 127720256379625214 397798477564807730 131945426282677510 63827249256142538) (.seq (.w4 63122694181291794 407085145780324746 59189148513150606 37376001558511886) (.w4 373732216680546306 155835607615999482 13309599118334718 166993850035934866))))))) (.seq (.seq (.seq (.seq (.seq (.w4 397804176790858902 63263668017890566 294774671886845698 353400664556878) (.w4 2040785960117530 296052119531628174 373732216729964026 153872073166753230)) (.seq (.w4 431859444897621054 389218343879385898 354311731532473414 214138614926606826) (.w4 63685661351677390 47789373105712434 126322094199079462 347269814796616814))) (.seq (.seq (.w4 347836544594155358 354353882660277730 415534995671027601 205270529626935570) (.w4 91701879273098702 140292514770388758 156852912196879033 142785601786155302)) (.seq (.w4 13300068717891302 124347835321232930 141899336087961758 377109920748088270) (.w4 205266389353700214 63685661333850174 407085111419537378 316738537448216210)))) (.seq (.seq (.seq (.w4 373732216729964026 319096737487072346 83250281291787638 108441088795946394) (.w4 138138120588963362 398361741096723242 213294164226671878 71004182519680462)) (.seq (.w4 64389842670257926 47789373105702690 3027073934098442 119278691553443898) (.w4 110838458152193562 347282175768987414 347836544594155358 224933754462735842))) (.seq (.seq (.w4 335314614680751590 231454990882639766 2049646590235282 119278691553453910) (.w4 245242759421431418 274652590881315762 246795617818578382 63685661310129866)) (.seq (.w4 59189148685774130 37376001558513254 125053472803192834 395553326151575934) (.seq (.w4 349099986570353587 923651295777034 278594000884273246 201617789004226582) (.w4 256079735029958742 71998136772266826 83250070699180950 282394037675830682)))))) (.seq (.seq (.seq (.seq (.w4 108445796154812914 258472281102159270 119278897744126990 166291983501695990) (.w4 37373416229251306 211108435132882 296050337198702602 205413071096718618)) (.seq (.w4 125896214029997778 98035066041607838 110833879574055246 63263667891407714) (.w4 80011884306433794 124349952650446630 395548975601097574 407085128599930714))) (.seq (.seq (.w4 325178494909787450 92679954866177290 246785451517615834 407085128599930714) (.w4 150528942196195638 149537242976953534 296047730202443862 373732216729964026)) (.seq (.w4 274653785181720142 205272127338778062 277933787008019434 148412219189827377) (.w4 350092634824845174 277890360822268270 407085128599931618 9508776273052782)))) (.seq (.seq (.seq (.w4 330948797646307338 3030419514134698 125898717993576078 128856575991424670) (.w4 124349952730278898 395548975430832290 149225403894795106 330948797593888854)) (.seq (.w4 126737585151742122 63828052407290414 149960357624481554 347269844974378622) (.w4 347836544594155358 213010760966540770 407376739735506510 318532602375247562))) (.seq (.seq (.w4 207101512902716790 376553812441507610 347839211691513550 83811440002148734) (.w4 63263620641392406 64248628456261378 94508975198121266 124349957133863551)) (.seq (.w4 315333897233073262 71004032209594750 315369950283892486 228769094443408337) (.seq (.w4 141512929679714550 150238486567002882 66224519584353590 149546004629751574) (.w4 10916151156610902 211297669808138 94550507558478042 0))))))))
def a21 : List (Nat × Nat) := [(2607,23021327151004638511859961148562422315325858357265),(2517,12756615667408576396170763792813548405503943392255812569505809),(728,6494028621051861663789),(1974,9334845229400188862528),(283,702382686241754482043818549480628615782404),(2240,77076437460841187148767370),(671,244469683696118584399594062974238688148106458244998002727321750977564894259629530900494073860)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 347269844946587817 347836544594155358 395828118389984738 149818851213643942) (.w4 102539331463616422 417361339321658682 21885214210598014 205409248463365786)) (.seq (.w4 352473072872754 150106631086744858 296047730202443862 373732216729964026) (.w4 274653785181720142 205272127338778062 94552839681027050 137290384122783525))) (.seq (.seq (.w4 274653784952867454 82448459697614 125051758976245946 150388621436594558) (.w4 102539331463618266 88458048078589242 123920309919615702 391754921520468106)) (.seq (.w4 289005813524792906 120272207700758702 245244967034621246 110833763612560902) (.w4 149546004629751574 296045101614829734 373732216680546306 60589045986561530)))) (.seq (.seq (.seq (.w4 213010760929705994 395548975491256498 307268006975441762 369790536025052926) (.w4 133632957548538174 97322737149084782 401456548244690954 150106631004688566)) (.seq (.w4 91693465306863530 85922180173073690 407085145780325494 124349952730271898) (.w4 3034851808712538 125898717993576078 149826461756368542 150390086023190438))) (.seq (.seq (.w4 94509778569600730 395555142996659042 350659076698046551 137296981531758714) (.w4 127019223365659214 149252198971022326 347278233069750910 149959726081188062)) (.seq (.w4 407367789067702426 213012453091388402 125055873532628430 110833570619402622) (.seq (.w4 274696816149726998 426509384633618713 125050393067728722 63685661312625022) (.w4 125903227644226866 213010223756289694 347269827694763878 19070868308174966)))))) (.seq (.seq (.seq (.seq (.w4 333067337537617922 291256255812774899 8522622007444326 123783047002784098) (.w4 431440650167092074 125055873532625822 19070387396356478 71818335028238)) (.seq (.w4 364450323943991406 42327738258893802 18508755710320317 50737211082748414) (.w4 32721846423195154 154044029465333182 395828058195035314 214276861206269298))) (.seq (.seq (.w4 63685661312620478 36530644735831346 296182050696267398 199225320169084442) (.w4 2463432443105182 30757225366234766 274662752903168542 70654683450874)) (.seq (.w4 443861018309109870 127020284197939661 145035116711325558 442703459842600798) (.w4 30759772355759478 125893478135824874 274660613927544478 70950716515578)))) (.seq (.seq (.seq (.w4 364450323930228846 360195962512157674 213010550300419810 407085128599931438) (.w4 154188606854836519 122806968618651874 269023495037722470 391189549433952978)) (.seq (.w4 22589910959071286 91692576165795750 303653554378835734 71994433536542) (.w4 296182050742544494 347836544503977498 199365774396555334 373732216803100386))) (.seq (.seq (.w4 434503750170520554 224410626323585746 213019200593530906 407085128599930790) (.w4 373732216688813306 364450324251872762 364158253284660770 244536163459116010)) (.seq (.w4 17108910009025414 287606882286897726 377115800480452646 40048669852115546) (.seq (.w4 161496957288646046 121108330683241134 205272024375176546 74241127609735078) (.w4 407085128599930714 296182050996428414 199225320169084442 53270589217902074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 347269828017848322 443821753718089846 442838261792549743 246794234757582450) (.w4 373732195129562826 63685661310126142 347269827988892978 442871775671691382)) (.seq (.w4 360781627302806077 122934718200880134 394144778899759086 62981570117048322) (.w4 53269721620742786 211731489423362 373732216591425762 2473521175139870))) (.seq (.seq (.w4 199366723600328334 126033699157413358 81560276092135422 213012461616699626) (.w4 107174395631830950 63828052399818618 64248628486276882 373731881516739890)) (.seq (.w4 357941753404532382 321379185083751218 364874439206963858 126881445119601118) (.w4 273957459325947250 213012453248014150 66219786506544798 407085128599930746)))) (.seq (.seq (.seq (.w4 364450324238114430 364158253284660770 228323329833118698 13591331725058730) (.w4 140674874331142491 198237413362700770 439031009618633470 443827607503045750)) (.seq (.w4 66219254064813770 274661631777638166 199365774396564730 125051333910790150) (.w4 347836544503982462 71818304356482 409594821107591278 276064832121931762))) (.seq (.seq (.w4 125055873613761366 110832827316513150 391227456507938582 391184554249097249) (.w4 426513744121105898 213019814440152914 60457873376611790 125051333910790150)) (.seq (.w4 126315737832696190 395553326262717978 407085128599931982 79457033904554858) (.seq (.w4 12463284413993386 126034859932588646 42296324911078214 125896184182677938) (.w4 63122694190729418 19070387396351518 2474019274163214 347840186569002502)))))) (.seq (.seq (.seq (.seq (.w4 407085128599931982 395553833163882986 446528562027370018 287316581068906173) (.w4 168431379654709282 145171717830024893 44122978842510842 199219990113882802)) (.seq (.w4 145985099827324154 122376385282125110 42292180300667494 274089885954543102) (.w4 121118234631671082 214279223629917538 125896218324965066 63263977126037414))) (.seq (.seq (.w4 64248628456261378 19070387396351518 72161943290894 127019437976135790) (.w4 110841387504835386 17252765575743254 199366723600328334 129374228137837418)) (.seq (.w4 132653331290206042 347836544516829062 110842843433471458 333067689445099286) (.seq (.w4 53833864588395370 126034460280037170 118579698498866870 17241280813281114) (.w4 333061345974884262 72161910784426 364450323930228846 443823153627338274))))) (.seq (.seq (.seq (.w4 63827833624274590 161462375606191890 125329029328873470 391187221312515450) (.w4 126737585297104386 67345686465025958 37938019843122426 199082216037484214)) (.seq (.w4 125895763208113634 347840186569006070 407085128599931982 94790463292090367) (.w4 58197732510998766 216103390515759126 213010550300420574 91701879065618078))) (.seq (.seq (.w4 85922180173073230 199085600531351334 58759548818495006 429574983169540098) (.w4 293372442272007054 207947535616520022 245524045418665754 110833939816585130)) (.seq (.w4 333067689445099286 125901088735961526 2474019274172062 125473555029370510) (.seq (.w4 241589060832764079 212951203783930 168715143877566690 239054368938856501) (.w4 384883622524947890 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1951,792728103155744832),(2812,345766765201677009682703672659682013847568),(879,214032532579390573839722055167036934794193606254370827),(3145,33400707472868076843891977753723355166),(3146,326699653891552405643208304204940172435472),(1536,39880328789708840449910999584566779918),(2592,347127894892477183882371032173360299065360),(1622,1287564030498322625420237053969),(3153,594264417939446188804544241709),(2779,626470505850293889526435799178),(3172,23204025972011874665519459351800808866635693121581),(1196,156341615562091900437216866446103033601726559903015611694028529701),(3030,2832522701661605761942235038925967475727507472),(300,3570129989978332688270291361964048),(2559,42208120912548656789263118147485540410),(2091,104502195504471246663548228752480970262555445808225184021746237485),(1198,2810174316598486450510148176899674638559690758),(2734,28984593572329240257287937457469269331680276254348352753807191615997100360749399787915692000395239436)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 32019125372398265 214138589165192610 63122694190729418 199075137991149794) (.w4 53973409062524446 395553824250594950 168682028779012166 120404780590246586)) (.seq (.w4 125049100450342910 347273542937815422 251853564560877686 110841387319889434) (.w4 408784458180265750 148100006488118986 371481374629501578 91134934791555642))) (.seq (.seq (.w4 213011113143642590 63685661333850446 407085145780324746 364158253284664570) (.w4 199365774396555334 347836003500625066 308683567801773034 273774374182913254)) (.seq (.w4 154188610833944002 156434642824801658 114071353077206526 273957996090297878) (.w4 125896183958017862 66219091005738466 347279916812666746 70950897920118)))) (.seq (.seq (.seq (.w4 245238949901707374 110842843409363270 42304038502991638 241589060809695407) (.w4 110837272630861314 333067689445099286 212951203784822 373732216591425762)) (.seq (.w4 431335832565913118 242846464164178237 94931200657141902 58198900933594122) (.w4 32019125372390922 431294076888745378 132658094497794046 91693031664586210))) (.seq (.seq (.w4 64390023087066470 199219990113879842 72161943290398 364450323930228846) (.w4 127023269201516066 63827833579838266 130122496389744402 426411476548527354)) (.seq (.w4 274090302401089885 294365468616756522 125049100450333874 127025747536587134) (.seq (.w4 395553326447663930 407085128599931982 137860124549088435 373739015537630722) (.w4 63685661351675966 108446173092752690 152071780483272990 315185301175738242)))))) (.seq (.seq (.seq (.seq (.w4 426658810861659922 121246572840157570 443823153627333810 347836497272182474) (.w4 66219546272271842 407085128599931982 364450324238114430 70654363768354)) (.seq (.w4 327122652931369070 145030985021464566 361074539919511018 209632365493953438) (.w4 282817091836783214 213012452851647338 63827657226390990 333063648200689426))) (.seq (.seq (.w4 60457864476557854 125051333910790150 347836544503982462 395553833163882566) (.w4 442667576865265186 124061124762994958 364449890334614854 199082216037484214)) (.seq (.w4 125054525020640798 442735569122699646 333060401166225445 61864775659455667) (.seq (.w4 224407216232533530 63826553703700390 439075943715768082 167840082776237917) (.w4 205278127650443926 63685661311178662 364450324238118194 296182050705315362))))) (.seq (.seq (.seq (.w4 199225320169084442 354626982426643962 333060375396421653 126174905769045855) (.w4 125893478337945446 19070387185985182 58759548557919610 347269828017848322)) (.seq (.w4 107454049650026614 63685661349053858 205269494575738162 33716074268568554) (.w4 206957773282021402 426656714804500214 224419323372439246 124348071725174182))) (.seq (.seq (.w4 364449890392017834 296182050742535222 199225320169084442 425674078034005498) (.w4 209640963699449450 407085128599930790 357941439871915722 273809901164239666)) (.seq (.w4 377109005917823918 426646385338558594 354595616112450734 213012453030833506) (.seq (.w4 373732216729964026 63827657247623078 333063648200689426 19076013832742542) (.w4 443827740873261058 108025442580016962 125192298786262710 102679390275050054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 382176564609887622 348678671781013218 425671354823937650 125893478135830218) (.w4 395554116424771230 407085128599931818 425709262392335998 50738997951140521)) (.seq (.w4 282812552089112602 213019320504353642 63827657510292962 19080094091380498) (.w4 347269828017848322 121251430407678070 373310548728840830 102109959246915674))) (.seq (.seq (.w4 125901088817880118 63685661317605022 145281189328792882 168116047633919366) (.w4 312483548902528934 430203017702748098 127020718180470809 167418905611677062)) (.seq (.w4 18658169194753986 161085194467607438 105071940458715046 19070069259707642) (.w4 364158253316506638 199365774396555334 205269327110406782 63685661310135274)))) (.seq (.seq (.seq (.w4 361313453088124210 373734900891454310 407085128599931818 317157984175564831) (.w4 19071473750449282 395553824250594794 50630996596031558 50600236022962757)) (.seq (.w4 105071940541294622 333067689445099286 199366723600328334 136977870597198510) (.w4 33707652859495838 232015200941968898 237920600389387442 167420262947953222))) (.seq (.seq (.w4 124348071512971986 407085128599931818 364450324210722042 60448355454228002) (.w4 125051333910790150 347836544503982462 430345190052670442 213011319011348389)) (.seq (.w4 283626355130444778 198664092512092522 32018348002973190 168264799347869090) (.seq (.w4 124348071791362686 4574005188959870 71994407059722 364450323930228846) (.w4 1244997388151786 273946043034967801 348682249266341546 119846396139216386)))))) (.seq (.seq (.seq (.seq (.w4 68894795351922378 364450324238108506 296182050705315362 199225320169084442) (.w4 395553326262717946 407085128599931982 32730251702873923 253261544963649830)) (.seq (.w4 361074540011523562 132509462995216830 124348101658089406 67346094432782246) (.w4 333057218315225914 296182050742544502 199225320169084442 245238949784784378))) (.seq (.seq (.w4 63827833624274590 1209259158734610 348229715544191302 213012453217475398) (.w4 407085128599938718 123638611541140999 79448775370805662 214277338019079938)) (.seq (.w4 79176908404889510 56657083708967170 8525481144320934 361065851096731686) (.seq (.w4 122379984311101886 17240907373419110 124348101658089406 101123091635177222) (.w4 333064429565183774 15411083545739690 212950956311270 373732216591425762))))) (.seq (.seq (.seq (.w4 443815744807704094 347832739205811738 407085128599931982 274659016113063330) (.w4 19076013832742542 281029651218235394 296607149484222781 72833426277730842)) (.seq (.w4 120412176367554022 53836853831896602 167550760932936250 126878472940757138) (.w4 205273510529935602 91692425785841574 85922180173073766 199085600531351334))) (.seq (.seq (.w4 125054525105837598 53983441913194878 127026696468629126 141378102373680639) (.w4 142499488210553402 124061124660891614 91693031514907558 60459174500828950)) (.seq (.w4 125051333910790150 32019326938851710 364450324227235830 364158253284660770) (.seq (.w4 125895763170233862 142966175126457354 91131692091385681 53836867532827234) (.w4 54625922 0 0 0))))))))
def a23 : List (Nat × Nat) := [(2577,190836675108188669383269853038228509652163161850593325),(1111,174245509740022733263303772603324167569453),(3029,2832522701661605761942235038925967475660398608),(3153,53199082463656852964614189),(3145,273616103071851791921236206757473040212026),(300,76775644910512726291882042),(3031,72543814246051163461492794),(767,340322247858284643963340130806996429971501),(1144,42041703642703099499900320263487201338),(2593,5111761492093393264205844473028666),(3056,18481455061697027489064307619169713656808171967506906492272646),(1195,39880328844187572275902445142082428945),(2567,4077160519207114412298797044056092),(359,4868204190404910568021247800778763),(3057,42041703570902576520173797597585448977),(1194,41875550071428252593646798030676041739),(8,72542043205498802344140845),(3024,42041723863219327263586107631553847312),(2324,3570129989979033849218516778328080),(2433,596747853324760687922396266542),(402,7748197419633002095505023913385990),(1996,1962703803709186979528350949382339102152957966),(383,58129158845864782042110701699280320284692800264050912198688810337459530858554),(1015,102856138157596802971727228031718248946143203440256841627392647184),(416,2027683496219940129425724980584765520144687320180878279413319450324829330992382269366048236936358538401538076)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 293371733379977909 120123271112757742 255520384209201174 208086722609219070) (.w4 121115060768545602 213012715023834730 91692739322910658 101121940623001434)) (.seq (.w4 333059056561096478 125901088735961526 127023269139383310 63827833579838266) (.w4 1209259158734610 32019327050133830 347278134450135982 70950897920118))) (.seq (.seq (.w4 321059189901568110 410746407888424390 375991219261737994 287880325904404062) (.w4 213856878070408110 105064329860159398 274651160647764794 199365774396564730)) (.seq (.w4 60457864476557854 125051333910790150 443819511562316158 347832739211972102) (.w4 63685661351685098 198799503340973362 50736841914781362 348681171231116630)))) (.seq (.seq (.seq (.w4 425670517562869646 213856877965280386 274651311027722150 71612173329658) (.w4 364450323930228846 127019438387172898 395553326035442490 407085128599931982)) (.seq (.w4 348267965343237255 270294101067371170 205270744476883706 63827833325033382) (.w4 333061350393186066 199082216037483078 125895763208113634 123929397307483806))) (.seq (.seq (.w4 410046822318936098 255516411619642194 213997851676454778 105062461409012094) (.w4 333057218315225914 443826782756471822 347832739205811738 246791567480654926)) (.seq (.w4 395548975270399350 407085128599930714 278594369387072906 242847301769304714) (.seq (.w4 258326969236924338 205278140477807794 125055873532630950 63827249218398590) (.w4 64248628461766418 70951022439730 364450323930228846 410715060064824298)))))) (.seq (.seq (.seq (.seq (.w4 348263412629048774 333061766817058838 251860848639804430 110841387319889434) (.w4 121257769470330646 224689219213369067 63827760623950067 142051846437537554)) (.seq (.w4 124072630991008306 375991218996582642 198375552423763690 321387847964237814) (.w4 213863663861302158 101123091775690662 333064429565183774 10777531087127070))) (.seq (.seq (.w4 199082216037484214 125895763208113634 199365774396555334 127023269202309446) (.w4 395553326035442490 407085128599931982 274650451939364214 283521805669925171)) (.seq (.w4 70950720963050 9394302878034030 270291468532786857 205270744460499706) (.w4 373732216521824166 347840186569008378 407085128599931982 161361837966135967)))) (.seq (.seq (.seq (.w4 167696515117427058 31884155841347850 213854339776577898 91701879148451750) (.w4 333059056588491690 36527462388803214 251863279930376194 347832739205811738)) (.seq (.w4 63685661351685098 274650451939372338 119842391959372082 245802323883954210) (.w4 200768149856653210 31881475677562646 373734931023730622 70508640799658))) (.seq (.seq (.w4 364450323930228846 1203753044874786 63827833624274590 22451329886127890) (.w4 31912554305356934 70757480209621 50736549967767662 452122078424499619)) (.seq (.w4 375990888298786958 140530602056555614 32027586579596706 22447957987364370) (.seq (.w4 245242759421428870 213850689131184162 125901088818796454 110833978358310558) (.w4 101121828915448414 124213256726054686 364450324238114430 364158253284660770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 17529059706645482 375146497736118314 133778432441396606 295059294995290934) (.w4 21753633750061258 213153774506152062 79167163019499438 80011188481755394)) (.seq (.w4 364450323987760934 71994433541666 296182050705320046 199225320169084442) (.w4 273949217226952186 63826471815417426 150802141149726482 395549211765838010))) (.seq (.seq (.w4 82409385438325370 371621781473134802 303786483578637802 141652662470910790) (.w4 150802140790856734 67346704373716690 63122694190729418 364441686808660938)) (.seq (.w4 150670594512324074 333059202785553018 63826471815419814 347836179625346834) (.w4 21791197676637014 360221426144457185 391183725209129162 21751426188516090)))) (.seq (.seq (.seq (.w4 60447908845522382 125051333910790150 347836544503982462 128994268587823290) (.w4 68903071753905402 407085128599930714 40076221774201911 266913089923655425)) (.seq (.w4 56647833630611898 63263977138094578 364450324307052290 212950940063266) (.w4 373732216591425762 62709166191220254 213010722320093370 346109294539516906))) (.seq (.seq (.w4 351363567548573634 205553640966268378 91702544868513702 81137578015262486) (.w4 64389842670257926 370922143102109474 358110621571287122 148839718759245746)) (.seq (.w4 33569565530726786 125051767625158166 120685194494674694 64390826218293014) (.seq (.w4 347273543204538146 47500017049610358 151083607496523778 373730584674767034) (.w4 333061766765029090 75752609183509482 233002360292182470 151225732016310930)))))) (.seq (.seq (.seq (.seq (.w4 149403532232819298 245659470053442118 373734909549022606 199358253656377902) (.w4 273949216916968990 150807904845104986 408773192562443378 209632180685444810)) (.seq (.w4 382599459920612946 364450839324067306 213016352683658702 63827833624274590) (.w4 91098849813792530 308710582309031362 273535268095856790 207949167704744022))) (.seq (.seq (.w4 122941688660430334 251856244670664634 44123116044619966 120976346009243846) (.w4 205269563299012202 66219786506538446 63685661351675770 47510024393534770)) (.seq (.w4 60457864476558826 125051333910790150 347836544503982462 395549211765838010) (.w4 295304280721533562 333055968478697598 237178555564360822 118857359574762418)))) (.seq (.seq (.seq (.w4 145597538383235282 237073585483350206 219204696412979326 295338965903279410) (.w4 108442111126477378 23015181631954434 13581234526031998 150661326085751926)) (.seq (.w4 53269936076696186 211245855081798 364448764854871694 199079257115011182) (.w4 124348071586108962 373732216729964026 63685661351685098 63122694190729418))) (.seq (.seq (.w4 259420460561673522 38210277803892222 321841271973281794 166009688297640389) (.w4 125893478327976290 334051834013492894 253261506308017522 131527543084622626)) (.seq (.w4 63685661310125990 205272127353466162 27805108637510634 411025950157898630) (.seq (.w4 165730154668297998 382182440118194798 214277888030478942 125049053206615978) (.w4 63263667924576638 63404177747150594 316452638578648342 358985058))))))))
def a24 : List (Nat × Nat) := [(1835,180353323071915867638723109612121536489246535583121453),(2918,40047760249366175469827320788880064650),(66,28581566155934763042192767560313970699),(1191,22016366369375229454856211017726672647735723933725),(1032,636374025574087437991549714462),(360,3488960726902117305867925465473035),(269,5131885436607304213722702515896336),(284,911161652015303891645708206086),(163,7464481365437480117124143306121222),(1416,792728103155744845),(2286,103275552960487322207897039140261569865067409761746956),(2979,21924487259681371808194233223762158329726710710284),(2738,123944405224042975951717295125835165975856555471831886271420447173034299990032)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63826553714579269 22592380907095826 205271710785802850 160065471729576938) (.w4 419480975542003842 316455971494765846 68895014452004730 407085128599930714)) (.seq (.w4 205272127353455234 405688713730436074 320819361935204374 53422678134957358) (.w4 386967055049622666 32019318615649218 165578344751238674 125055873532628430))) (.seq (.seq (.w4 334048810337905022 131525580602543470 63826553541302182 395548975611578130) (.w4 147284696026616419 276909437359820218 205272165884434786 334044219119441830)) (.seq (.w4 243838429688535395 286614706437687726 95070954459957566 165725369861876190) (.w4 12460333922979122 213857152760491658 125049100367763398 85923034890185086)))) (.seq (.seq (.seq (.w4 334044218979845926 122943853446499722 108445920850152966 32021792476436246) (.w4 110841387343221354 205278050018461462 52293955597211558 60175870019048946)) (.seq (.w4 396957909189199314 361067092406240190 419191658150562642 108443296514114446) (.w4 165581510034922306 316452638701850022 209636849439804810 213856878076825242))) (.seq (.seq (.w4 125893478136747942 395554116424771230 67346094432782246 101121828915448910) (.w4 274661631777900318 444527913930036770 272264120985397094 416794598041128674)) (.seq (.w4 134088331488461674 153759187185116901 122793980571881694 13444521327919146) (.seq (.w4 406530223177537402 22589580512271062 63826776809739978 210483512046323474) (.w4 36804487441621214 334181176855167230 125054254212776362 121952862947184122)))))) (.seq (.seq (.seq (.seq (.w4 211504665978277262 13445324496244501 14857419334422858 17108021145305618) (.w4 401599111073825366 205272475288539778 210483511736339918 125054254212784350)) (.seq (.w4 47790992425560446 334181176884658726 395551071289281930 63685661310125990) (.w4 69324591713987890 133361313786038290 114070850323294978 144752920157165442))) (.seq (.seq (.w4 39768268502412578 205272165875002670 213997624035317674 63122694181293518) (.w4 407085120009734090 125054254212784350 53561229448128894 211778564877254666)) (.seq (.w4 211044262937170381 296332396244043066 406803095229633158 253263572447727622) (.w4 124348071586111134 347275836593735546 347836544594155358 44685611042278882)))) (.seq (.seq (.seq (.w4 334181176890820010 120967592947426582 395551071289284422 63685661310125990) (.w4 15270632997498162 124064930175852330 117031543086186982 71568163330267958)) (.seq (.w4 118011491511245034 66219090912808306 166856715697456918 102115662919571146) (.w4 160342664736483710 158401054898989186 253261515130483030 296327864932047670))) (.seq (.seq (.w4 62844376313434758 275778984698906338 205272024375168366 66219090856056530) (.w4 63685661358360442 407085145780325322 210483511852867198 125054254212784350)) (.seq (.w4 30198806381144446 57633558425174602 395552905438756874 129274833027763147) (.seq (.w4 125328917759468306 406524145805102702 62992445239925814 246787203895853698) (.w4 205412628577979338 74240994441760206 63685661319432026 407085111419537334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79403393556094 373732216717123770 125479542198308346 39765717371488183) (.w4 68050593805829886 213856877965290850 407085128599930790 79403393556094)) (.seq (.w4 125901088735961274 334181176887027358 421692700303369494 32021646444004762) (.w4 51870278383011574 388224827893253571 244110168233152918 51866856516553590))) (.seq (.seq (.w4 257488849242885910 21040776651286106 205272475158253838 210338590996367478) (.w4 20619500381480590 126734565696013334 53557990983926670 294774671818948618)) (.seq (.w4 125055873532633310 273949217018816894 63826471815425002 401418960028370706) (.w4 203023798098002410 45388220356960662 209632180443615238 63685661312620234)))) (.seq (.seq (.seq (.w4 347276171541163314 125468061471283038 241718549688028690 353478200068022) (.w4 296050302564508954 373732216729964026 124349952776283414 69461327232314346)) (.seq (.w4 274653003320204570 294774671783433762 347836544666504674 334050627011544562) (.w4 244964521707940842 284224247669393982 166286026201573990 205278140362459122))) (.seq (.seq (.w4 63685661333850022 296047730202455346 373732216729964026 395552909422821962) (.w4 368955996998697602 59720595955199554 125329548958305734 144196270748933214)) (.seq (.w4 51170792492838422 213997877438254614 63827657247624654 36803186444011282) (.seq (.w4 334181176893572710 125898713502777522 351116254476576414 144714322085487257) (.w4 373734664671667102 407085128599931818 354177539671756803 124062988801354046)))))) (.seq (.seq (.seq (.seq (.w4 81564807054171250 160804243667618366 74249640310280826 63685661346302510) (.w4 407085145780324746 373731516439924170 246231370729556823 296327181956614998)) (.seq (.w4 347272958901036794 347836544594155358 36803774823468514 121114807129933414) (.w4 334042062894341150 67349388866819618 66219091026058858 92301031241221910))) (.seq (.seq (.w4 267050945762897429 92258498255463326 10910361656432330 334181176893572118) (.w4 125898713502777522 121116014131881630 66219091026058858 51451975246087958)) (.seq (.w4 274655292657698290 32732600894523967 348967645564965498 253259925764769502) (.w4 67349388802196918 210483511852867198 125055873532633310 353602538121598)))) (.seq (.seq (.seq (.w4 273947155629810970 63826471815425002 160336754872223506 371483534977204902) (.w4 286341142518763926 31743598992101474 69315431510649106 122946056757128610)) (.seq (.w4 166852021373309566 101974101073268038 166145692766251630 209636849171760566) (.w4 205412869173745610 68897531246089938 105062555947436590 71004006407407482))) (.seq (.seq (.w4 63264909147834570 64248628461766402 407085120009734090 19352527968476798) (.w4 15420953375081898 334049458780308198 373732216729964026 416621559084035050)) (.seq (.w4 132086043510243426 131948909760289846 111682728357734070 74242819909424842) (.seq (.w4 63685661346301786 347275836593745202 36803186340599646 6273016631985850) (.w4 125899877714296838 395554116424771230 102671907255059954 368552942))))))))
def a25 : List (Nat × Nat) := [(2978,2687513412692510240783350706652232679499866128),(2373,53199082463656851689283600),(1502,12053267588574066531059646049605577658214176966391708642295820),(1504,1471346139904532647805601294007370595415045834189589454893),(368,747754170038020773978799685646),(380,594264417939446188804543979536),(2960,19184784711670007862540024621933783829826404733765969711857678),(2494,852691008741567719041448854830570191881170079214478179422306278965262),(232,94905178138068789737283595),(1024,4077155566842088532601860761681950),(725,16070937647394860657647534559491295276804629469950269653884959),(44,4868214111759943264277762490605584),(2811,212534584934618108240514170816859689480225658534756363)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 131945293384456773 6275293027706550 213856877965288722 105062637559551910) (.seq (.w4 274661631777638166 296047730202449442 373732216729964026 334181176878760206) (.w4 9536599439516950 126736017423931821 123508481835238286 91130296467655226))) (.seq (.w4 106893972921058974 381469990981142798 121114399263104030 125893478135832170) (.seq (.w4 68902405952054942 120685602519452206 63685661311175654 407085145780324746) (.w4 410043076930512526 637337007888074 126036616583644530 125333045027609010)))) (.seq (.seq (.w4 101975329170332790 333904761687841886 124347835285314954 407085128599931818) (.seq (.w4 210479332859778594 57633365188747486 54545975137863354 71509333573638) (.w4 373732216717123770 53562685648735738 274649498465537554 2332392744846835))) (.seq (.w4 127719960082974106 53563089115090590 214273116049310606 68894795352708810) (.seq (.w4 274661631777638166 347276171541157410 347836544594155358 352434626956770) (.w4 9547036152767770 237779721429651505 30751667387433486 395549246006564810))))) (.seq (.seq (.seq (.w4 80011188481755394 383686143550490406 18514352171582394 210483512046327498) (.seq (.w4 125055873532633310 57632592058722686 395552909422823098 160793222847432379) (.w4 75236052429508886 242995211888561666 205269103794003622 347271807744022438))) (.seq (.w4 373732216681731934 63827833490440778 126324151867213586 125899881734014378) (.seq (.w4 113965877383472798 30754622602940885 51862333790817730 245661978195591654) (.w4 407085128599934666 125054293063444110 401595013599144318 334181176884661766)))) (.seq (.seq (.w4 245704541625847290 371479282802165725 83249005480184186 377109001585232406) (.seq (.w4 118860267276407434 267055730261820322 245517933574430950 144620184002563082) (.w4 121108085734579230 214279223629909358 124348101658089162 66219786520430502))) (.seq (.seq (.w4 63122694181291898 274651169237961098 125054293063444110 44685610722339198) (.w4 245238949901698662 407085128599931982 51017629556747414 125899877749948426)) (.seq (.w4 121955117849454238 21040364354963047 129271233615564398 270294771191061558) (.w4 74245289547075238 63685661351675738 347275836593745202 347836544594155358)))))) (.seq (.seq (.seq (.seq (.w4 352473281662434 9511851780678938 166423104594544703 276063998812950018) (.seq (.w4 213856877994647042 63827833353738178 210483512046323474 125055873532633310) (.w4 334181176856357246 357262842336549707 158553264300693818 286334927954315474))) (.seq (.w4 69317969720842890 122946056757259682 253261523623023242 166288839707397462) (.seq (.w4 57635693118692170 214275091811475050 213012715027109578 105062555903530946) (.w4 81137578022078330 64390023058884358 63404177747150626 274651160647764794)))) (.seq (.seq (.w4 26107274406855702 373732216681594886 63827833490447162 126324151867213586) (.seq (.w4 334181176884658446 395553326151574806 259875716126184994 68050602270596610) (.w4 214285081734491490 110832874665481930 274661631777638166 296047730202449442))) (.seq (.seq (.w4 373732216729964026 334181176884658726 9503635565520150 125192590947288491) (.w4 126036771146771754 205272475320261818 68894795351922602 353649851304782)) (.seq (.w4 110838256178636058 126746531516188438 397798382866203534 125898718072078338) (.w4 395554116424771230 409768126213163911 151930570740411702 203305251236938354))))) (.seq (.seq (.seq (.w4 205272166246722358 395546505825687250 79166780732017198 80011188481755394) (.seq (.w4 126744706155611942 358117101911245710 145885129445420414 17944581810102054) (.w4 211035896002445798 289014046830690686 71572669000652426 269585826864500110))) (.seq (.w4 45259242343435786 205553366152318486 91694268466534310 81137578018671974) (.seq (.w4 64389842670257926 210338590996367138 79403403912846 8938288653607098) (.w4 1347204539548198 212615928807862 373732216523268314 245238949901700614)))) (.seq (.seq (.w4 121952901381170846 68903071810653554 407085128599930714 32589401280581102) (.seq (.w4 245524496416181762 17252220172967534 205269455843175570 63122694230972350) (.w4 210483511863086538 125054254212784350 19352033978820990 245238949978374154))) (.seq (.seq (.w4 63827833624274590 32021646598014738 166422602078520207 409620310678251014) (.w4 126038785499663418 121105586082617774 205272024375168366 124348105953056702)) (.seq (.w4 199356707458844582 79403403912846 125901088735961274 353207392208530) (.w4 127019438284940570 395553326043175738 103255118 0)))))))
def a26 : List (Nat × Nat) := [(2372,85742913353295626807349060063556116484),(67,72542043205498802343878672),(1745,188590803041490220348005210513068279797403305826697228),(1746,344405802394562879205545057317313237753901),(362,53199082463656854776291344),(737,1477457416217352257896457489123475223925252234035383869456),(227,180353688469623221310205964580047558474431409015619596),(787,410085304009243097225759838828739831551982122039476240)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 42).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 52 then (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc2c3c57f0af2151e2a385468a8c150c2a145420a8014fc29f453a8a7414c42944526099c132c25b03e707970d621a9c34186300af014f829e853c0a7614e029b84eb06260ac40fd01ec0324018800c0014 else (if page < 2 then 0x287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb else 0x28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b)) else (if page < 4 then 0x297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c else (if page < 5 then 0x29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d629aa5350a6994d229a25340a6794ce299a5330a6594ca298e5318a6294c429865308a6094c0297e52f8a5e94bc else 0x2a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a505498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8215032a045404a8014ff))) else (if page < 9 then (if page < 7 then 0x2b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa11541 else (if page < 8 then 0x2b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac21582 else 0x2c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c4)) else (if page < 11 then (if page < 10 then 0x2c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c52589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c0e5818b029604 else 0x2d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b239646) else (if page < 12 then 0x2d925b20b6396c62d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a02d3e5a78b4e969c2d365a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b441687 else 0x2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b else (if page < 15 then 0x2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c else 0x2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d)) else (if page < 17 then 0x301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd else (if page < 18 then 0x30a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc149828304e6098c12982430466088c109820303e6078c0e181b30346064c0c1816302a6050c09981230226040c07980e else 0x31266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46180c2f985e30b8616cc2d185930b0615cc2b185530a8614cc291851))) else (if page < 22 then (if page < 20 then 0x31aa6350c6998d231a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a9894 else (if page < 21 then 0x322e6458c8a991432266448c889910321e6438c86990b32146424c841907320c6414c82190332046404c8018ff31fc63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d6 else 0x32b66568cac995832ae6558caa995332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9d993a327264e0c9b9935326864ccc991931325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918)) else (if page < 24 then (if page < 23 then 0x33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c else 0x33ba6770ced99da33b2675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a533466688cd099a0333e6678cce999c) else (if page < 25 then 0x34426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb19f533e867cccf919f133e067bccf719ed33d867accf519e733cc6794cf219e233c26780cef99de else 0x34cc6994d321a6334c46984d301a5f34bc6974d2d9a5a34b26960d2b9a5634aa694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a22))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then 0x354e6a98d529aa435466a88d509aa0353e6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a67 else (if page < 28 then 0x35d06b9cd731ae535c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8 else 0x36506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae9)) else (if page < 30 then 0x36d66da8db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a else (if page < 31 then 0x37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c else 0x37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad))) else (if page < 35 then (if page < 33 then 0x385a70b0e151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed else (if page < 34 then 0x38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e else 0x396672c8e589cb0395e72b8e569cac395472a4e541ca7394c7294e519ca239427280e4f9c9e393a7270e4d9c9a3930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c6f)) else (if page < 37 then (if page < 36 then 0x39ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc63988730ce611cc1398072fce5f1cbd397872ece5c9cb8396e72d8e5a9cb4 else 0x3a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf6) else (if page < 38 then 0x3af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d38 else 0x3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d79)))) else (if page < 45 then (if page < 42 then (if page < 40 then 0x3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba else (if page < 41 then 0x3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa else 0x3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a)) else (if page < 43 then 0x3d7a7af0f5d9eba3d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e803cfe79f8f3e9e7c else (if page < 44 then 0x3e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7a9ef33de47bc4f781eef3ddc7bb4f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe else 0x3e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c1f373e6c7cd4f999f323e627cc0f979f2e3e5a7cb0f951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f183e2c7c54f8a1f133e247c44f881f0f3e1c7c34f859f0a3e127c20f839f063e0a7c10f819f02))) else (if page < 48 then (if page < 46 then 0x3f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f49 else (if page < 47 then 0x3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807ef8fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5a7eb0fd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f89 else 0x401c8035006200b401480250042007400c80150022003400480050001ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb1fd53fa87f4cfe91fd13fa07f3cfe71fcd)) else (if page < 50 then (if page < 49 then 0x40a0813d027204d40988129024a048408e8119022a04440868109020a040407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f else 0x41248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207a40f281e103ba07640ea81cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d0292051) else (if page < 51 then 0x41aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a831106120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904a2093 else 0x422e845908aa11442268449088a110421c8435086210b421484250842107420c8415081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d6)))))) else (if page < 78 then (if page < 65 then (if page < 58 then (if page < 55 then (if page < 53 then 0x42b685690aca15842ae85590aaa15342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213e427a84f109da13a427284dd09b2135426884cd0992131426084bd097212c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118 else (if page < 54 then 0x433a86710cda19a433286610cba196432a86510c9a1924322863d0c7218d4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0aea15c else 0x43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e)) else (if page < 56 then 0x4448888d11122214440887d10f221d4438886d10d22194430885d10b221544288849108220e441a882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f843ee87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df else (if page < 57 then 0x44d689a9134a26844ce8999132a26344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242246448a8911121a2424482890111fa23e447a88ed11d2239447088dd11b2235446888cd118a230445e88ad11522294450889d1132225 else 0x45628ac1157a2ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545208a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c))) else (if page < 61 then (if page < 59 then 0x45ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b7d16f22dd45b88b6d16d22d945b08b5516a22d345a28b41167a2ce459a8b31165a2ca45928b21163a2c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b2 else (if page < 60 then 0x46748ce519c2337466c8cd5199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a30045fe8bf917da2fa45f28be117ba2f6 else 0x46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b)) else (if page < 63 then (if page < 62 then 0x47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ea91d4a3a8474e8e991d2a3a447468e891d0a3a0473e8e791cea39c47368e691cca398472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c else 0x47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be) else (if page < 64 then 0x488090fd21f243d487890ed21d2439487090dd21aa434486690c9218a430485e90b9216a42c485690a9214a428484e9099212a42348449085210241f483c907520e241b4834906520c2417482a9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe else 0x490a9211241a4824902920123fa47e48fa91f123ca47848ee91d923aa47448e691c9238a47048de91b9235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122b245548a8914d229245148a0913d227244d4898912d22524494890911d22324454888910d2212441)))) else (if page < 71 then (if page < 68 then (if page < 66 then 0x498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486 else (if page < 67 then 0x4a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e927ca4f849ee93d927aa4f449e693c9278a4f049de93b9276a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d849ae935926aa4d449a69349268a4d0499e9339266a4cb4994932526424c7 else 0x4a9695292a4a5484a8e95192a2a5444a8695092a0a53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a269449288a5104a1e9439286a50c4a169429284a508)) else (if page < 69 then 0x4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a925514aa0953d2a6a54c else (if page < 70 then 0x4b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c04b7e96f92dea5bc4b7696e92dca5b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f else 0x4c20983d307260d4c18982d30526094c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d0))) else (if page < 74 then (if page < 72 then 0x4ca0993d327264d4c98992d32526494c90991d32326454c88990d32126414c8098fd31f263d4c7898ed31d26394c7098dd31b26354c6898cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d3092611 else (if page < 73 then 0x4d229a41347a68e4d1a9a31345a68a4d129a2134326854d089a0d34126814d0099fd33f267d4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d3292651 else 0x4da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba6964d2a9a51349a692)) else (if page < 76 then (if page < 75 then 0x4e249c45388270f4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d64daa9b51369a6d2 else 0x4ea49d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d053a0273f4e7c9cf539e273b4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5c9cb5396272b4e549ca539427274e4c9c9539227234e449c85390271f4e3c9c7538e271b4e349c6538c27174e2c9c5538a2713) else (if page < 77 then 0x4f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ece9d993b2a7644ec69d893b0a7604ebe9d793aea75c4eb69d693aca7584eac9d553aa2753 else 0x4faa9f513e9a7d24fa29f413e7a7ce4f9a9f2d3e527c94f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a94f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb2795))))) else (if page < 91 then (if page < 84 then (if page < 81 then (if page < 79 then 0x5032a06140ba8165028a045408280f501ca035406280b5014a0254042807500ca01540228035004a00540027ff4ffa9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29fa13f3a7e64fca9f913f1a7e24fc29f813efa7de4fba9f713eda7da4fb29f613eba7d6 else (if page < 80 then 0x50bea17942ea85c50b6a16942c285750aca155429a85150a0a139426a84c5096a129424a848508ea119422a8445086a109420283f507ca0f141da83a5072a0e141ba836506aa0d1419a8325062a0c1417a82e505aa0b1415a82a5052a0a1413a826504aa091411a8225042a08140fa81e503aa07140da81a else 0x513ea27944ea89c5136a26944ca898512ea25944aa8945126a249448a890511ea239446a88c5116a229444a888510ea219442a8845106a209440a88050fea1f943ea87c50f6a1e943ca87850eea1d943aa87450e6a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a860)) else (if page < 82 then 0x51c2a37d46f28dd51b8a36d46d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5196a329464a8c8518ea319462a8c45186a309460a8c0517ea2f945ea8bc5176a2e945ca8b8516ea2d945aa8b45166a2c9458a8b0515ea2b9456a8ac5156a2a9454a8a8514ea299452a8a45146a289450a8a0 else (if page < 83 then 0x5246a489490a920523ea47948ea91c5236a46948ca918522ea45948aa9145226a449488a910521ea439486a90c5216a429484a908520ea419482a9045206a409480a90051fea3f947ea8fc51f6a3e947ca8f851eea3d947aa8f451e6a3c9478a8f051dea3b9476a8ec51d6a3a9474a8e851caa391471a8e2 else 0x52c8a58d4b1296152c0a57d4af295d52b8a56d4ad295952b0a5594aaa95452a6a5494a8a950529ea5394a6a94c5296a5294a4a948528ea5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928524ea499492a924))) else (if page < 87 then (if page < 85 then 0x534aa6914d1a9a25342a6814cfa99e533aa6714cda99a5332a6614cba996532aa6514c9a9925322a6414c7298d5318a62d4c529895310a61d4c329855308a60d4c129815300a5fd4bf297d52f8a5ed4bd297952f0a5dd4bb297552e8a5cd4b9297152e0a5bd4b7296d52d8a5ad4b5296952d0a59d4b32965 else (if page < 86 then 0x53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794ee29db53b4a7654ec29d753aca7514e929d153a0a73d4e729cd5398a7294e4a9c8538ea7154e229c35384a7054e029bf537ca6f54de29bb5374a6e54dc29b7536ca6d54da29b35364a6c54d829af535ca6b54d629ab5352a6a14d3a9a6 else 0x546ca8d551a2a335464a8c55182a2f545ca8b55162a2b5454a8a55142a265446a889510aa1e543aa87150daa1a5432a86150baa16542aa84d5092a10541ea8395062a0b5414a8255042a07540ca811501aa025402a8014ffa9fd53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f6a9ec)) else (if page < 89 then (if page < 88 then 0x54fea9f953eaa7c54f6a9e553c2a7754eca9d553a2a7354e4a9c1537aa6e54daa9b15352a6954d0a99d532aa6354c4a9855302a5f54bca97552e2a5b54b4a96552baa5654aaa951529aa5254a2a941527aa4e5498a92d5252a48548ea919522aa445486a9055202a3f547ca8f551e2a3b5474a8e551c2a37 else 0x5590ab1d562aac35584ab0155faabe557aaaf155daaba5572aae155baab6556aaacd5592ab15560aabd5572aad5558aaad5552aa95550aa99552aaa45546aa89550aaa0553eaa7954eaa9c5536aa6954c2a97552aaa515492a915520aa3d5472a8d5518aa2d544aa88550eaa19542aa845506aa09540aa80) else (if page < 90 then 0x5610ac1d5832b055608ac0d5812b015600abfd57f2afd55f8abed57d2af955f0abdd57b2af555e8abcd5792af155e0abbd5772aed55d8abad5752ae955d0ab9d5732ae555c8ab8d5712ae155c0ab7d56f2add55b8ab6d56d2ad955b0ab5d56b2ad555a8ab4d5692ad155a0ab3d5672acd5598ab2d5652ac9 else 0x5692ad215a3ab46568aad115a1ab425682ad0159fab3e567aaced59d2b395670acdd59b2b355668accd5992b315660acbd5972b2d5658acad5952b295650ac9d5932b255648ac8d5912b215640ac7d58f2b1d5638ac6d58d2b195630ac5d58b2b155628ac4d5892b115620ac3d5872b0d5618ac2d5852b09)))) else (if page < 98 then (if page < 94 then (if page < 92 then 0x5718ae2d5c52b895710ae1d5c32b855708ae0d5c12b815700adfd5bf2b7d56f8aded5bd2b7956f0addd5bb2b7556e8adcd5b92b7156e0adbd5b72b6d56d8adad5b52b6956d0ad995b2ab6456c6ad895afab5e56baad715adab5a56b2ad615abab5656aaad515a9ab5256a2ad415a7ab4e569aad315a5ab4a else (if page < 93 then 0x57aaaf515e9abd257a2af415e7abce579aaf315e5abca5792af215e3abc6578aaf115e12bc15780aefd5df2bbc5776aee95dbabb6576aaed15d9abb25762aebd5d72bad5758aea55d42ba7574cae955d22ba35740ae7d5cf2b9d5738ae6d5cd2b995730ae5d5cb2b955728ae4d5c92b915720ae3d5c72b8d else 0x5832b06160bac16582ab051609ac125822b041607ac0e581ab031605ac0a5812b021603ac06580ab011601ac025802b0015ffabfe57faaff15fdabfa57f2afe15fbabf657eaafd15f9abf057deafb95f62beb57d4afa55f42be757ccaf915f1abe257c2af815efabde57baaf715edabda57b2af615ebabd6)) else (if page < 96 then (if page < 95 then 0x58bcb17562e2c5b58b4b16562c2c5758acb155629ac5258a2b141627ac4e589ab131625ac4a5892b121623ac46588ab109620ac40587eb0f961eac3c5876b0e561c2c37586cb0d561a2c335864b0c56182c2f585cb0b56162c2b5854b0a56142c27584cb0956122c235844b0856102c1f583cb07560dac1a else 0x5942b28164fac9e593ab27164dac9a5932b26164bac96592ab251649ac925922b241647ac8e591ab231645ac8a5912b221643ac86590ab211641ac825902b20163fac7e58fab1f163dac7a58f2b1e163bac7658eab1d1639ac7258e2b1bd6372c6d58d8b1ad634ac6858ceb1996322c6358c4b1856302c5f) else (if page < 97 then 0x59dcb3b56762ceb59d4b3a56742ce759ccb3956722ce359c4b3856702cdf59bcb37566dacda59b2b36166bacd659aab351669acd2599ab3256642cc7598cb3156622cc35982b30165facbe5978b2ed65d2cb9596eb2d965aacb35964b2c56582caf595cb2b1655acaa5952b2a1653aca6594ab291651aca2 else 0x5a74b4e569c2d375a6ab4cd6992d305a5eb4b9696ad2c5a56b4a56942d275a4cb4956922d225a42b47d68f2d1d5a38b46d68d2d195a30b45d68b2d155a28b44d6892d115a1eb439686ad0c5a16b4256842d075a0cb411681ad025a02b40167f2cfc59f6b3e967cacf859eeb3d967aacf459e4b3c56782cef))) else (if page < 101 then (if page < 99 then 0x5b16b6296c4ad885b0eb6196c2ad835b04b6056c02d7f5afcb5f56be2d7b5af4b5dd6baad745ae6b5c96b8ad6d5ad8b5ad6b42d675accb5956b22d635ac4b5856b02d5f5abcb5756ae2d5b5ab4b5656ac2d575aacb5556aa2d535aa2b5416a72d4d5a98b52d6a52d485a8cb5156a1ad415a7eb4f569e2d3b else (if page < 100 then 0x5bd0b79d6f32de55bc8b7856efadde5bbab7716edadd85bacb7516e9add15ba0b73d6e72dcd5b98b72d6e52dc95b90b71d6e2adc45b86b7056e02dbf5b7ab6e96dcadb65b6ab6d16d9adb25b60b6bd6d6adaa5b52b6a16d3ada45b44b6856d02d9d5b34b6656cbad965b2ab6516c9ad915b1eb6396c6ad8c else 0x5c5cb8b57162e2b5c54b8a57142e265c4ab891711ae225c42b88170fae1e5c3ab87170dae1a5c32b86170bae165c2ab851709ae125c22b841707ae0e5c1ab831705ae095c10b819702ae035c04b8057002dff5bfcb7f16fdadfa5bf2b7e16fbadf65beab7d16f9adf15be0b7bd6f72ded5bd8b7ad6f52de9)) else (if page < 103 then (if page < 102 then 0x5d0eba19742ae845d04ba057402e7e5cf6b9e973cae785ceeb9d973aae745ce0b9bd7372e6d5cd8b9ad734ae685cccb98d730ae605cbeb97572e2e585caeb95972aae545ca6b9497282e4f5c9cb9357262e4a5c92b921723ae465c8ab90d7212e415c80b8f571e2e3b5c74b8e571c2e375c6cb8d1719ae31 else 0x740ec99dbbc31c46a30c60dd96b4bb6decc421a67391775ecd469d22b9eb71e6e395aad3ada5e46bf5db7cb55f71feed958a6310a75bcc0fd8ecbae772c2cd3595932a26efcc419c98390d720ed4f5b7a383972eec7d18dd3996712ee671b9f30365d42ba7574cae965d22ba39746ae8c5d16ba29744ae88) else (if page < 104 then 0x76aceb899b2391e6776eb8d9dcbb7173d0d58dc96b50d76aec9f1d04b6ac6f9ac0a1c71393c743ee8498593aa76058d79dc0a3a96755ac1c9c5db929770cc985bffb7fe6186e4adbf7baee6650d67dc8cafeb6b38c00998033bd69b2d9d183cb61a6002e5f5a8934d46460be6d912b8fc6938bc69b653ad0 else 0x6440bfc18f730776bbed7797a8385163c4cc357fab8cb753ac1f5a76b4eb70a4eabdd5837fb692abec1814b01a60eacc559da2f4f74e6d8e1982309f711cceddd7f30747228cee1d7eb92e670ac831d723039)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12045 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12045)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 44, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6700) : wantedMask i=outRhs i := by
  by_cases he0_52 : i<3328
  · by_cases he0_26 : i<1664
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
      · by_cases he13_19 : i<1216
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
        · by_cases he19_22 : i<1408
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
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
    · by_cases he26_39 : i<2496
      · by_cases he26_32 : i<2048
        · by_cases he26_29 : i<1856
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
        · by_cases he32_35 : i<2240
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
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
      · by_cases he39_45 : i<2880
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
        · by_cases he45_48 : i<3072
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
              · have h := outPg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
  · by_cases he52_78 : i<4992
    · by_cases he52_65 : i<4160
      · by_cases he52_58 : i<3712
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
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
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
      · by_cases he65_71 : i<4544
        · by_cases he65_68 : i<4352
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
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases he69_70 : i<4480
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
        · by_cases he71_74 : i<4736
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
          · by_cases he74_76 : i<4864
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
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
    · by_cases he78_91 : i<5824
      · by_cases he78_84 : i<5376
        · by_cases he78_81 : i<5184
          · by_cases he78_79 : i<5056
            · have h := outPg78 ⟨i-4992,by omega⟩
              rw [show 4992+(i-4992)=i by omega] at h
              exact h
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
            · by_cases he82_83 : i<5312
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
        · by_cases he84_87 : i<5568
          · by_cases he84_85 : i<5440
            · have h := outPg84 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases he85_86 : i<5504
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
          · by_cases he87_89 : i<5696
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
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
      · by_cases he91_98 : i<6272
        · by_cases he91_94 : i<6016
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
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
        · by_cases he98_101 : i<6464
          · by_cases he98_99 : i<6336
            · have h := outPg98 ⟨i-6272,by omega⟩
              rw [show 6272+(i-6272)=i by omega] at h
              exact h
            · by_cases he99_100 : i<6400
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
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
