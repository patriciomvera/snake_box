import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 36).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4981250490120047410d042c109042010103f80f403ac0e803980dc03680d903600d703580d503500d203440d0033c0ce032c0bb02b80a7028409a02540930248091024008b0228087020407301c406c01ac06a019c0600174059015c054013402b0094024006c01a00640180058014 else 0x8e423808d423308c823008bc2190860211084020f082c208080c202080420007e41f807dc1f607d41f407bc1ed07b01eb07a81e807941e407881e006901a30660197064018e063418b061416b059015e0514144050c141050013e04ec13a04e013504c413004bc12e04b412c04a8127) else (if page < 3 then 0xbe42ef0b5c2d60b542d40b4c2d20b442cf0b382cd0b302cb0b202c70b182c50b102b50ac82af0ab82ac0aa42a80a982a50a8c2a20a7c29e0a7429b0a602960a542940a4c28a0a1c28309c427009bc26e09b426c09a826909a0267099826509902630988261098025f0978258094c24e else (if page < 4 then 0x102c40a10244080ff03fb0fe83f90fe03f70fd83f50fcc3f00f983e40f743d80f583d50f403cb0f203c70f043c00efc3b80ec83b10ea839e0e7439a0e643950e503890e203870e183790dd43740db833e0cf43270c943240c583140c4c3060c143040c0c3010c002fe0bf42fc0bec2fa else 0x13f04fa13b84ed13ac4ea13a44e8139c4e613884d713584d4134c4cb13244c113004be12f44bb12e84b912e04b712d84b412cc4b212c04af12b04a8125048e1224488120c47e11f447c11ec47a11e447811d046d119c4601164458113c44c11284481118443110843210b042b1070416))) else (if page < 8 then (if page < 6 then 0x16b45ac16a85a816785901614584160c582160458015fc57e15f057815d456d15b056a159c565158c5621584560157c55e1574550153854d1518541150053f14f853d14f053b14e853914e0537148c522148051f147451b14645171454512143c50e143450c142c50a142450714144ff else (if page < 7 then 0x195c65619506531948651193864c19286481918643190464018fc63e18f063b18e063718c863118c062f18b862a1894614184c612183460c182060118005ff17f85fc17e85f917e05f417cc5f217b85eb17a85e917785d717545d117405cd17205c417085bb16d85b516d05b316c85b1 else 0x1c1c6fd1bc86f11bc06ef1bb86ed1ba86e91ba06e61b946e41b886de1b6c6d81b5c6d51b506d31b486d11b306bc1aec6ba1ae46b81adc6b11ab06a61a906a31a8869a1a646981a586951a506921a386891a206861a106831a0067c19d066d19b06671990662198465e197065b1964658)) else (if page < 9 then 0x1f5c7d61f4c7d11f407cd1f287c71f187c51f0c7be1ef47bb1ee879e1e587951e507931e4078e1e247881e0877f1df87791dcc76e1da87681d8c7621d8475f1d647551d5074f1d3874b1d287431cfc7381c987251c907231c887211c687191c607151c507131c487111c3070b1c28709 else (if page < 10 then 0x225c892223c88c22248882214883220888121d087321c887021bc858215c8562150853214484f2120847211884520d883420ac82a20a4828209c8262094824208c81f20508102024807201880220047fd1ff07fb1fe87f91fe07f51fcc7f21fc47f01fbc7ed1fb07eb1f987dc1f687d9 else 0x25ec97a25d497325c897125c096f25b896d25b096b25a8964257495c256c95925609562548950253c94e253493e24f493824bc92e24b492c24ac92a24748fb23e88f123c08ef23b88e523908e2236c8d723588d523408cf23388cc232c8bc22ec8ad22b08ab22a88a922a089a2264898)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x28bca2e28b0a2b28a4a28289ca1f2878a152844a10283ca0e2834a0c281ca0628009fa27cc9f127bc9ee27b49ec27ac9e4278c9e227849df27789dd27709db27649d727549d427409c126e49b626c09ae26b49ab26a89a9269499f267899d267099b266899826589952650993264897c else (if page < 13 then 0x2a28a892a1ca862a14a842a0ca822a04a8029fca7e29f4a7c29eca7a29e4a7629d0a7329c8a7129c0a6d29b0a6b29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a582944a50293ca4e2930a4b2928a46290ca4128fca3d28eca3928e0a3628d4a3428cca3228c4a30 else 0x3bc8ef13bb0ee73b68dce3734dcc372cdc83718dc53700dbb36d8db136acda13598d653590d633580d5e3574d573548d4d351cd4234e0d1333dccf633d4cf133bccee33a4ce43364cab328cb232c88b212c80b1d2c6cb1a2c4cb0e2c24b032bf4af12b30ac32aeca8f2a38a8d2a30a8b)) else (if page < 15 then 0x417905d4169058415d056413d04e4135044410d04240fd03d40f103b40e10364069019406101740510124044ff73fd8ff53fd0ff13fbcfee3fa4fd13f40fcf3f2cfc93f20fc33ef8fa53e90fa33e7cf9d3e70f963e40f713dc0f6f3db8f6b3da4f683d84f5b3d58f513be8ef93be0ef4 else (if page < 16 then 0x4da93644d593484ce932e4c893204c6130a4bf52ef4ba52d84b212b94ad52a54a6d28b49ed26a49a12584955246490d23a488d214482120147d91ee47811d8473d1c346d51a5465d18945f117545ad15c4535131449111744290fe43c90e743890cd430d0bb42e10b142ad0a8428505f else 0x51214465115444510d442510544050f943d50f143b50e143750d943550d143150c142f50b942d50b142b50a942950a142750994255091421508141c50654165055414504d412504540f50194055011403500940150013fe4ff53fc4fed3fa4fbd3ee4fb53ec4fad3ea4fa53e84f9d3e6))) else (if page < 20 then (if page < 18 then 0x52f54bc52e54b752d94b552cd4b252bd4ad52914a352894a1528149e527549c526d49a5261497525949552514935249491524148f523948d523148b522948952214875219484520d482520547251c5470519d4665195464517d45a5165458515d4565155453514544f513944d513144a else (if page < 19 then 0x558155e5575559555d55655515505525548551554154fd53d54f153b54e553854dd53354c552f54b552b54a95285489521548151f547551a54615165455513543950d54255085415504540950153f14fa53e54f853cd4f053b54ec53a54e853954d753514d253454d053314c753054be else 0x57e55f857dd5f457b15ea57995e2577d5de57755db57595d557515d357315cb57295c9570d5c257015bf56f15b856d15b356c95b156a55a856995a556915a356895a1565d594564558e563158b56295885619582560558055f557a55e557855dd57655d557455c156d55ad56a55a5564)) else (if page < 21 then 0x5a616965a516935a4168f5a316865a1567c59cd66c59a9669599165f597165b5965658595d655594d64c592d64a59216475919645591164358f563c58d963458cd63258c562e58b162b58a962558916235889621587d61e587561c58696165855614584960f583960d582160758015ff else (if page < 22 then 0x5c617175c517115c3d70e5c257075c197045c0d7025c056ff5bd16ef5bb16eb5b9d6e65b956e45b896dd5b716db5b5d6d65b496d15b3d6ce5b356cc5b2d6ca5b256c85b196c55b096c05af96bd5aed6b95ae16b65acd6b25ac56b05abd6ae5ab56ac5aa56a55a916a25a7d69d5a71699 else 0x5ebd7aa5ea17a75e997a55e8d7a25e7579c5e697925e4578f5e3578b5e297885e157825e0577f5df577a5ddd7765dd17735dc976e5da17665d957645d8575f5d757595d617565d557545d4d74d5d3174b5d297495d197445d0d7425d0173f5ced7375cd17325cc17275c857205c7971a))))) else (if page < 35 then (if page < 29 then (if page < 26 then (if page < 24 then 0x619d86661958636189860617d85c6169859615984d613184b6129845611184160fd83860d983360bd82c60a98266085820607d81b60658186055812603d80c602980860118015ffd7fe5fe97f55fc17ee5fb17eb5f957e15f7d7d95f5d7d55f517d25f397ca5f197c25ef17bb5ee17b4 else (if page < 25 then 0x645d914644d9126445910641d9066415904640990163f98fb63e98f963e18f763d58f063898e163758d8635d8d463498cf63398cb63218bc62ed8ba62e58b862dd8b562c58af62b589f627989d62658976259895624d8916229883620187f61f187661d187161c186f61b186a61a5868 else 0x67599d567519d267459d0673d9c967219c767199c566f19ba66e59b566b99ad66b19a8668999f666d997665999566519936649991663998b65d197165ad96a65a1967658195f657195b6555954654594f6535941650193b64e193564d193164b992d64b192b6499921648191f6471918)) else (if page < 27 then 0x69fda7e69f5a7869d9a7369c9a7169c1a6f69a9a686989a5e696da5a695da566951a51693da4e6931a476911a436909a3c68e1a3768d5a3468cda3268c1a2f68ada1e6855a116841a0d6831a08681da066815a0468099ff67f59fc67e59f667c59f067bd9eb67999e367819de67699d7 else (if page < 28 then 0x6c71b196c4db126c41b0f6c39b096c15b036c09b006bfdaf36bc9aee6bb5aec6ba1ae26b85ad76b51ad26b41ac96b15ac16b01abc6aedab96addab66ad5ab16ac1aaf6ab9aad6ab1aab6a99aa46a81a9f6a79a9d6a65a966a51a936a41a8f6a39a8d6a31a8b6a29a896a1da866a05a80 else 0x6f59bd56f51bd26f39bcc6f25bc66f11bc36f09bc16f01bbf6ef9bbd6eedbba6ee5bb66ed5bb36ec9bb16ec1baf6eadbaa6ea1ba66e91ba36e89ba06e71b966e1db7c6de9b796dd1b6f6db5b6c6da9b686d95b646d8db616d75b5c6d69b596d5db4f6d39b4c6d25b476d01b2e6ca9b29))) else (if page < 32 then (if page < 30 then 0x70f5c3a70e5c3870d9c3570c9c3170c1c2f70b9c2d70b1c2b70a9c2970a1c267089c217081c1f7079c1d706dc1a7065c18705dc15704dc117039c0d7031c0b7021c077005c006ffdbfc6fe5bf86fd9bf56fcdbf26fc5bf06fbdbee6fa5be66f91be36f89be06f7dbde6f75bd96f61bd7 else (if page < 31 then 0x73a1ce67391ce27385ce07379cdd7371cdb7369cd97361cd77359cd57351cd37349cd1733dccc730dcb772d9cb472c1cad72b1caa7295c977251c937249c917241c8b7229c897221c877201c7f71f9c7d71f1c7971e1c7571c1c677199c657191c637189c5d7171c547141c437109c40 else 0x77b5dec77a9de97799de47789de17781dd67755dd37741dcb7729dbd76e9db9768dda2767dd9e7671d957649d8f761dd8175f9d7d75edd7a75e1d7075bdd627579d5d7559d53753dd4e74e1d3774d1d2b74a5d237489d1f7479d1c7465d187431d0a7415cf073bdced73b1ceb73a9ce9)) else (if page < 33 then 0x79bde6e79b5e6c79ade6a79a5e68799de647981e5d7955e54794de527941e4f7939e4d7929e497921e477919e457911e4378fde3b78e5e3678cde277895e247889e217881e1f7875e1c786de1a7861e177859e157835e0c782de067815e027805dff77f9dfd77e1df477c9df077bddee else (if page < 34 then 0x7bfdefb7be5ef87bddef67bd5ef47bcdef27bc5eef7ba9ee97ba1ee77b99ee37b89ee17b81edf7b79edb7b65ed87b15ec47b0dec27b05ebe7af5ebb7ae9eb57ad1eb27abdead7aa9ea77a8de9f7a79e997a51e927a45e8f7a35e8b7a25e877a15e8279f5e7c79ede7879d9e7579cde72 else 0x7e1df857e11f837e09f817e01f7e7df5f7c7de9f797dc9f717dbdf6e7db1f6b7da5f687d99f637d89f617d75f5a7d65f587d55f547d4df527d3df4b7d29f497d21f477d05f377ccdf2d7cb1f2b7ca9f297ca1f267c8df227c75f167c4df117c41f0e7c35f0c7c2df0a7c25f087c1df01)))) else (if page < 41 then (if page < 38 then (if page < 36 then 0x8026008800e0017ff9ffb7fe5ff87fddff67fd1ff17fc1fec7fa1fe77f99fe57f91fe37f89fe07f7dfde7f75fdc7f65fd77f59fd57f4dfd27f41fcf7f35fcc7f29fc97f21fc77f19fc47f0dfbf7ef5fb97ee1fb77ed1fb07eb5fa87e89fa17e81f9b7e69f957e51f8f7e39f8d7e25f88 else (if page < 37 then 0x822a08982220878216084820e07e81f607c81ee07a81e607681d607281c606f81ba06a81a6068819e066818a061818205f817205b816a059815e052814204f813a04d812e04a8126048811e046811604480fa03d80f203a80e603880de03580ce03280be02e80b6019804a00f802e00a else 0x844e10e843610c840e102840610083fe0fe83f60fb83da0f283c20ee83b60eb83aa0e8839e0e6838e0e283860de83760dc83660d7835a0d583520d3834a0d083320c8831e0c4830e0c182fe0be82f60bc82ee0b982e20b382ca0ad82b20ab829e0a0826e098825e091824208e823208b)) else (if page < 39 then 0x87f21f287be1eb877a1d687561d486e21b1869e1a18672197865619385fe17d85da16b85a6168859e160857e15e857615c85621558552153854a151853a14d8526148851e1468512142850213c84ea13884de13684d612e84b212a84a6127849a125849211f847a11d846e1188456114 else (if page < 40 then 0x8afe2ba8ade2b68ac22ac8aae2aa8a962a08a7a2988a4a2918a4228f8a2a2848a0a28089fe27d89ee27889d627489ce27089be26d89ae26489862608976252894624f893a24d8932245891223b88d223288ae22a88a6227889a225888e2228886220887e21b886a20e8836203880a1ff else 0x8e2e38a8e1a3718dbe36c8dae3678d8235f8d723588d4a3518d363488d163448d0a3418d0233e8cf233b8cea3368cca3318cbe3298c9a3248c8231f8c7a31c8c6e31a8c663188c5e3168c4e3118c2e3088c163028b8e2e18b7e2d88b5e2d68b4e2d28b3e2ce8b362cb8b222c58b0a2c1))) else (if page < 44 then (if page < 42 then 0x903e40a901e405900e4028ffe3fb8fe63f58fce3f28fc23ee8fb63eb8fa63e88f9a3e58f923e28f7e3de8f663d48f4e3d28f463d08f3e3ce8f163bf8ef63bb8eea3b88ede3b68ed63b48ece3b18ec23ae8eae3aa8ea63a88e9e3a68e8e3a28e7639c8e6e39a8e5e3958e4e3928e46390 else (if page < 43 then 0x928249f926e4999262497925a494924e491923e48a921e484920e48191fe47c91de47591d247291c646f91ba46d91b246b91aa46991a2467919a464918e462918645f917645b916a458915e4569156445910e43f90ee43790ca42e90b642b9096424908a421908241f907a41d906e410 else 0x95d6561957e55d954a54c952e5499522547950e54094fe53e94f253894d653294be52b94a6528948251d945a514944a511943e50c942a5099422506941650493fe4fd93f24fb93de4f293c64ef93ba4ed93ae4ea93924e193524c092fa4bd92e64b892de4b692be4ae92aa4a5928e4a1)) else (if page < 45 then 0x97ce5f297c65ef97ba5ec97ae5ea97a65e8979a5e597925e3978a5e197825de97765dc976e5d9975a5d597465d097365cc97265c897125c297025bf96f25bb96e25b796da5b596d25a996a25a7968e5a0967e59e967659b965a5959652593964a591963a58c962e58a960657e95ee576 else (if page < 46 then 0x998a661998265f997a65d997265b9966658995e6569956654994e6529946650993e64d992e64a9926648991e6469916643990a641990263f98fa63c98ee63a98de63498ca62698766199862617985a615984e611983a60d981e6059812603980a60198025fc97ee5fa97e65f897da5f5 else 0x9bba6e59b7e6899a1668499fa67d99f267a99e667899de67599d267399ca67199c266f99b666c99ae66a99a6668999a6659992663))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2974 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 30, refAt (2944+i.val)<9967 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2974) : refAt i<9967 := by
  by_cases he0_23 : i<1472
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
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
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
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
      · by_cases he17_20 : i<1280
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
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases he21_22 : i<1408
            · have h := inPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := inPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
  · by_cases he23_35 : i<2240
    · by_cases he23_29 : i<1856
      · by_cases he23_26 : i<1664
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
      · by_cases he29_32 : i<2048
        · by_cases he29_30 : i<1920
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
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
    · by_cases he35_41 : i<2624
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
      · by_cases he41_44 : i<2816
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4913, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2974) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4913, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 413279115772898933 243837642883572038 416797703544837310 233425259911384222) (.w4 23726879069637954 418345734316171590 112381373453240298 157283525640127886)) (.seq (.w4 117308199139216478 202596465966916886 112523154637397202 96620870780520910) (.w4 68471564826773934 48627995641195998 416376440185489942 397102937731174786))) (.seq (.seq (.w4 113652469079649763 134056359853632550 337006110356606282 104646244848046502) (.w4 48908504226269782 326021164261246310 157841892963328326 87191459053503966)) (.seq (.w4 418345132695039598 115760018383384122 413322933264125098 134193918858961321) (.w4 92119285471186254 50596628200360622 249039969954366882 299713093731550834)))) (.seq (.seq (.seq (.w4 87188486900093302 416384626153295082 409479255085231582 95608552580262934) (.w4 259600491564962214 96056030981196702 157706305078494566 68472337956540586)) (.seq (.w4 118407548952447674 170654987257059458 299701205197985706 409487836471561342) (.w4 294359193674486515 170647857625370162 775531513972758 115336143667276054))) (.seq (.seq (.w4 7811804670536742 413279223387848706 52850326623161514 418204107526578722) (.w4 416384626153295082 396953618621607390 227057366704270710 10914278594776222)) (.seq (.w4 118856685246025366 48908504458792594 299703253938799974 396962582162772342) (.seq (.w4 220753349821764339 72844030556703290 50596602430817646 93525045666317730) (.w4 162908850722768498 52850326490915142 157283525733060778 418344274027284910)))))) (.seq (.seq (.seq (.seq (.w4 115760018383384122 162950945763306978 397656550138127749 150241849548809266) (.w4 397093484273279522 126182980378465011 113647504079528578 155588778808379342)) (.seq (.w4 353327303650124698 203867398123356470 409477141886469078 171459032237419538) (.w4 88879338469657326 87188646054790494 111398521945523678 384753227411294106))) (.seq (.seq (.w4 131241609960821513 71008340328256594 48062073471828326 249044299282055170) (.w4 170647724410610202 418354796459396366 115760134026496698 52850326448841030)) (.seq (.w4 416374520177959458 397102937739308510 271701544819142115 35540968336202582) (.w4 288441484809143134 299701922646401450 409476055259745406 161640902238252054)))) (.seq (.seq (.seq (.w4 45391707649935606 61857998151686214 74383436999496350 321655690815805666) (.w4 246220242341004558 201753720200167426 288445900035529914 128004304078701866)) (.seq (.w4 163048274035938634 32159239801347626 291399578915243762 127863622491375506) (.w4 94656421630248294 326303386531596898 112528768457843814 307445628239024518))) (.seq (.seq (.w4 418206246658584122 413322937559100434 219061781150508741 74270766990854) (.w4 58061814224202006 116321624016620750 111397156138716378 157283525732926942)) (.seq (.w4 397103319706044846 779752657759250 193310540202312878 349249936719806466) (.seq (.w4 219061781138310466 127863884429460130 58057102631306598 327857937320578254) (.w4 418214058923466842 111398538943865158 87191673948410030 397103319986679354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103100493835250706 56765005571492582 130256249954043990 314340657035412042) (.w4 126462539977133314 70299124926841262 132369404069486934 61433779886558130)) (.seq (.w4 417503572735888302 116744471950068434 96055511311782278 56929828109224398) (.w4 77618741399455062 50455916521129334 111403104473908582 413279291825784286))) (.seq (.seq (.w4 97040587807327598 397095623160433070 145982317041232914 174729450985827074) (.w4 64954824220803982 249035228337209694 358318576698170 3882162956861446)) (.seq (.w4 192183987462144106 134194103546752574 299704138627483794 71287087832304766) (.w4 48626342019140730 111398521945524758 90988279107749342 150239929641928602)))) (.seq (.seq (.seq (.w4 77241815354912118 70302505149731777 113649067459548006 99999876131654578) (.w4 313073753427351906 89304574324184358 307445860222831862 116322495586832758)) (.seq (.w4 397091194916505498 322188727658687506 174729721549105922 29772161510083794) (.w4 113647504153316542 299706956308483210 97047880766917758 397102937359976346))) (.seq (.seq (.w4 131953277748022795 10916722552933898 68481400402813254 25970651560348358) (.w4 27796025472122982 396953636083924994 118994978927973315 285067311086906950)) (.seq (.w4 116754487788643010 87191673948414278 48627497403483502 397102937731172886) (.seq (.w4 324475482990872143 415108853491502238 56791220866057522 34552176561165250) (.w4 25978756082500438 117454580271089810 71286301708193002 112381948993145514)))))) (.seq (.seq (.seq (.seq (.w4 90847532691555726 52850326490522146 68471564826783202 397095408353348294) (.w4 73686577494731794 396954885818494554 15980651129973782 177966649488682358)) (.seq (.w4 128004403022728882 71288337757048026 48918889459549542 87189835479845402) (.w4 261534331909509294 105345890602519710 190497744696579010 307450189552883750))) (.seq (.seq (.w4 68471749546021238 96055511288186222 27798426396854734 415808911525479254) (.w4 397094373256929370 310785293135064082 206817632631850290 157283525872261250)) (.seq (.w4 409477949376759706 325845686141266962 46801036958045142 127895525510677326) (.seq (.w4 291541639442665069 181765934523030066 131942101898960138 10910370249641514) (.w4 71286499336724806 50455916540921882 150106480707306854 157283525656908162))))) (.seq (.seq (.seq (.w4 7813591385181278 415808911525479190 105389313025969386 155726264970716205) (.w4 181770538727970166 213581858235679378 7812663721135398 291409659120648234)) (.seq (.w4 116322968231151762 50455916540921834 150106480707306854 157283525656908162) (.w4 409478383151287390 34236751275437078 20618993411494450 415679220953448450))) (.seq (.seq (.w4 46936723430116610 130539816720859566 313074071269608366 217512762906842406) (.w4 157840625909828074 68481400378690794 87196256706955974 396959232185536686)) (.seq (.w4 416486306588863862 131387338231448882 118855770359803362 157283525907915078) (.seq (.w4 396962204296350126 130543003495604315 291400846046598082 77198521825558838) (.w4 88315838716915170 2356929694378 0 0))))))))
def a0 : List (Nat × Nat) := [(2825,42208100615290725539382631280252518539),(1212,42208100615290725539382631278440579211),(1930,41873501431678923133481750216822726673),(2971,76169964303893826061451293),(2936,11155956707901720289410543620014250),(898,104043771961531845939736564477014729763533649004038548362559235649389595934737),(1264,596758131592529354821823881355),(1617,72540677880690331179556881),(908,7139947987027869755918483760324625),(548,560253034971474983327729568423185819053430625996417616269901217117735830250035492640793362461)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48626269003647121 326021164260854298 150101344120933594 87191673948410030) (.w4 396962582177319622 158969170405993494 52848698637495038 387286497600801198)) (.seq (.w4 157283289759157909 193303173647281762 112519959116583782 325851364088032630) (.w4 7675881819418066 174731083088865402 364627766588148862 113655424052829181))) (.seq (.seq (.w4 46806341095986738 38641333406204970 1477982030595094 299701274261389314) (.w4 87191673948408926 90847532695227498 113509597009224754 179942771585297430)) (.seq (.w4 71423192925258 46795680892396538 364584460173116458 116328680364256870) (.w4 90988279037636194 112383469475799586 90847532691560994 68473600735519794)))) (.seq (.seq (.seq (.w4 417967270368315822 396956156898648229 1477982269776039 127018983094550530) (.w4 417928946124525086 235388485228104914 89028751748438182 71285197903825358)) (.seq (.w4 417780718138754414 90567350557149678 387249148573321750 157705501943334810) (.w4 307445628329592286 97042082452410742 77241815354912118 237214727065111929))) (.seq (.seq (.w4 16677806955760782 145037212343665250 276061335926280214 255794884098858050) (.w4 32581808743711386 276620080978133810 11892745143524262 774071338601722)) (.seq (.w4 351354560620593158 3729670146693314 134477142081470566 117728358923310422) (.seq (.w4 10919673364545974 299704490916253414 115337956047260798 134521968832218738) (.w4 33288915265986549 35537605619162022 33320393068708666 7390408539835761)))))) (.seq (.seq (.seq (.seq (.w4 22876428398693998 178670328367349782 23441001750793266 81001118375023782) (.w4 126175184845476762 113645974980329538 115756917211210446 203863051655520582)) (.seq (.w4 397102937374000606 118572049252384835 45389062024140994 211129875891494) (.w4 118712477315301790 135325922048807238 326171831801941126 179237375655742774))) (.seq (.seq (.w4 119416903521873430 34552176561160258 33284418146861846 117454580273185506) (.w4 55945760880266446 134478250067298702 287600207894613182 87189569278904886)) (.seq (.w4 94647444929185522 68191898132751418 58064674657864854 307452195281898050) (.w4 416374820751090790 157286751162805870 2369471561542674 130956565818191421)))) (.seq (.seq (.seq (.w4 299704585296093686 342769007235501322 52857361563978902 103235889126771662) (.w4 114773193513443310 94647444912409030 97043083245593658 92396821983994402)) (.seq (.w4 416384467247637606 409487840989752942 352009285832431 178667931569163614) (.w4 30335515302235670 299704357768462974 45107607339372874 55383876269310830))) (.seq (.seq (.w4 774754319142422 147989976740732026 38633688500868054 127719341549487062) (.w4 185985306224167986 81001118381051410 353043458109672942 46804700595949086)) (.seq (.w4 128004639057191086 114775525705322010 161921166964099958 88314683108040686) (.seq (.w4 68189488588720694 341923211950623894 92397049559328270 365428408294378082) (.w4 97040854315902010 150246651256581742 115769192097984058 157841892963328326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 413182200059080054 279015861354696165 374154420596967914 87049656379190662) (.w4 89020260423115910 10918418944427366 299705281463389470 349780551050931218)) (.seq (.w4 124912314472275970 190497160630701154 48065372106858666 32161580630607186) (.w4 87051481776590086 46517530232163002 96055412620594662 273527893802158646))) (.seq (.seq (.w4 48485548704343158 150106570921814266 299705281195085266 410997630442220918) (.w4 124764692044785458 216246971274698922 328413005809524318 118149454722043326)) (.seq (.w4 115338956890770558 91975747678577798 48485548704336554 413139696809486586) (.w4 416419540248371526 257901449693176049 11055334167619270 328458232080834886)))) (.seq (.seq (.seq (.w4 124352770471300581 216950431156216950 116744020866705714 100419146544909518) (.w4 198936217297292394 86626619527598310 416376671854986590 48627518933509242)) (.seq (.w4 328976535811589474 125045982221635754 396959232423825782 14994294818844022) (.w4 208224895930011066 234679953065053638 22456685433132122 360358341197627790))) (.seq (.seq (.w4 96619835653824206 51442964446250986 87052207599325422 124765224410614954) (.w4 111678192866107562 152210310306404010 96057156377316502 328563230907107894)) (.seq (.w4 48485548731863214 369085534283172254 124486889339294082 74243825012518366) (.seq (.w4 409487840989752890 383017081039657487 246087321767057654 247211151626407366) (.w4 14988969887335410 183985437511716286 18648246733210626 219624636707570138)))))) (.seq (.seq (.seq (.seq (.w4 184018077909977934 147846043857653846 114493763045496706 396951333610786046) (.w4 80716730406776182 77902011739084426 14149870803946318 185569901264306182)) (.seq (.w4 40890466058047538 14994896914022746 10770088249593274 74244933053516934) (.w4 85501574073748662 51440533494760970 87052207599325422 294215526939296418))) (.seq (.seq (.w4 204143135007378914 113368691960252910 91974880071981058 328564373579174130) (.w4 48485548731863214 369085534283172254 124486889339294082 396954885811285470)) (.seq (.w4 15278595828591990 112528768083231418 281170813613179794 124348732929420685) (.w4 294215526939303734 123782437195287758 88324338284172822 157697826773469598)))) (.seq (.seq (.seq (.w4 89021046568332858 87057400144659814 413138696105436294 396962582260031814) (.w4 124343836747798039 68334649930360718 51444210071178698 125057965168601618)) (.seq (.w4 150106570924429698 124486893633866426 71288337757056478 48627497408203318) (.w4 48204065163642210 409487840989751546 298433846586682939 411455614382310166))) (.seq (.seq (.w4 410183217617510694 113366166535081234 93389547782475238 273526106937692594) (.w4 87049656378264746 91975193577983210 49190649190353578 92404230765479282)) (.seq (.w4 374998643655380414 48204065163652666 150106570956940410 48485548731862482) (.seq (.w4 299705281463396602 69501631452621842 334325711186242953 118151241156338982) (.w4 330243336421051838 96056030975176250 115335855663418318 387810650))))))))
def a1 : List (Nat × Nat) := [(2751,76473229046742070395658379),(2089,76771030302314740267733116457667747985),(236,699662752197885060513040136235712508190749),(2935,7637668172188054962205),(2333,174245343505388667253714433810812520079376),(1307,113643749955258445749461033),(1997,37783101264002722010882077),(2958,27470969673017259034219551912118856328130430234232378188087325)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 328983906019509601 124486893467674874 396954885811285470 74386382601956726) (.w4 48068176728492830 417649837665224002 417360541540092510 112523154659412458)) (.seq (.w4 125057965145661986 125188991747689146 396959232423825782 414654150849801590) (.w4 227646664954284330 125192320347614598 413139696809487930 207274685775946054))) (.seq (.seq (.w4 79622471359673 96622610138607146 32171222865874154 413139696809476770) (.w4 409487840630219078 47367275723992082 409761018108911074 341363423326178750)) (.seq (.w4 48628609808796354 326303386565680682 157837426243478630 124495015397363886) (.w4 413139696809476770 397103319971602758 216388546584024835 52145900271641034)))) (.seq (.seq (.seq (.w4 396962582203533806 173743859254206923 46522207627971718 349243872240799206) (.w4 70620026438882 115343745705246742 115760134026505834 23715248269102206)) (.seq (.w4 118151850974580194 396954885811277266 303190240461008246 124341573301374086) (.w4 123782428883627518 23716927882469114 118151851313792458 89018121694940366))) (.seq (.seq (.w4 157847051160323430 299713089445105838 396962204537786742 186689148035836723) (.w4 397103319736718710 175997308102934579 42010194229791878 54406912803013930)) (.seq (.w4 326303386565674342 52145969085883494 115757308067253534 124486893474876542) (.seq (.w4 157277959703301214 409487836604214750 47358901615630083 410047784425430678) (.w4 236228095402902550 79868548264037822 48915651201533410 342494983794135818)))))) (.seq (.seq (.seq (.seq (.w4 157840643070954214 32162315068969134 409484868649160162 245486598924872726) (.w4 41028759690613798 396252009872950390 114349971790561286 293798073380053910)) (.seq (.w4 47358901432558558 108310010896654630 52989148392261850 104078222437716410) (.w4 326310297187321466 157837426210186342 125049057588613294 416378183754254226))) (.seq (.seq (.w4 299713089475644902 171535932552981878 118159449055506025 112523154667279114) (.w4 124202914501167534 157283289754703618 171536310510104122 113647697539304909)) (.seq (.w4 124770713402022214 115766533852695062 87196256531976578 299705281188662738) (.w4 417404324721404946 64813421158665657 335592335702303154 320673852606055090)))) (.seq (.seq (.seq (.w4 7249035256339894 307167168280854530 116322483009424590 32161915671743614) (.w4 416378183754254226 10910971585692970 299705281463389470 303477947435134326)) (.seq (.w4 320717665608468710 298575043278348445 123791134511932314 118161858518124002) (.w4 124202914501173794 171490049435440898 299713089475644898 417404324709739894))) (.seq (.seq (.w4 124343037767917029 115336152302952930 52153566774505066 171492218394840170) (.w4 125051582858725266 307445623999630554 413138696353417646 397102937496297798)) (.seq (.w4 227651998307167606 329117436281166098 338686258312979506 68471783920578018) (.seq (.w4 87191459053506946 157283289485871814 201576502569675794 227646132378340382) (.w4 103233836190336358 327857937345743426 307445628336804618 396954885811277266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 332603104228486166 87188963821168242 346331888508929482 289851745729055181) (.w4 89449241922184250 150242085784849694 157283289485871534 416482647276596598)) (.seq (.w4 340799605592360242 118152920659203658 90847532710961478 396952862648109702) (.w4 27773207758711830 123791310781349890 97469642383756746 417366133764984282))) (.seq (.seq (.w4 326021164221794986 150101343949628754 125189794871845410 10919862201291530) (.w4 299705281463389470 417404324721396970 410183204737453501 329118424051030342)) (.seq (.w4 125189795179334862 118161828328051466 396959232185544158 213572915317943670) (.w4 227645063197691342 94649768452752690 327857937345744078 150242085735181910)))) (.seq (.seq (.seq (.w4 171492450050318882 413139697080801026 409487840989749574 38637931971128919) (.w4 15270019666215958 115484220978963450 46797390593071270 124765267383747626)) (.seq (.w4 364020286117187006 115766843005283062 87196256531976578 207241185137462538) (.w4 124495045259101642 116324334030761438 396962204544206746 222017181723503990))) (.seq (.seq (.w4 49191529670585878 124766487224584942 329123462365128934 87196256455959890) (.w4 52146651980171974 124495045259111994 396954885811285470 88287849543839094)) (.seq (.w4 326308712325122922 417359751482516582 150249975561262850 157278960427666898) (.seq (.w4 413182195775775046 214002215164249049 23716206303579502 111679189458947334) (.w4 98311705094722942 133502021119970854 331932959128096462 112523154627701134)))))) (.seq (.seq (.seq (.seq (.w4 48485548750473242 372041047309224586 10908136957612206 115057778306256190) (.w4 48345970945370370 413138979777217882 374338648989704518 321937754098704541)) (.seq (.w4 299710847653711494 48485548750473242 225533313341131290 48204065163651406) (.w4 396962582157666554 278740433652983883 15973707335794762 133361283631619702))) (.seq (.seq (.w4 374295372561983562 116328680369622746 413139581072903366 369085534283172254) (.w4 45676785341803894 14847833047372722 194429645761741134 362334064813084158)) (.seq (.w4 32731260738145866 47922581569343554 183735739651260726 153485503300309438) (.seq (.w4 318982988428675486 72982135440345154 197107463152673094 225533304750933994) (.w4 362375966762806646 85501385263750621 48063838740874598 396952355903046994))))) (.seq (.seq (.seq (.w4 278168996539704031 258046671128434470 30336473127000918 40716194784414846) (.w4 147989976733254906 174731280509243446 28641133332858082 30899753516597470)) (.seq (.w4 111545517207391954 68330496763959254 372887405183176046 328276885353203470) (.w4 112523154848164110 53270932559300586 49611444306773746 48909053944464726))) (.seq (.seq (.w4 225536410106791274 116323174120620946 115057778131937582 48345970945370370) (.w4 374301085168108890 409484868887449302 246186949177191442 410887583374966970)) (.seq (.w4 303223980473647106 409476703791940778 45670368466545686 41880473260596458) (.seq (.w4 29773561661424546 211212118539177178 15836895247928829 178108744152187570) (.w4 30337984908431370 10908137026686170 294604184224334670 190665166960399318))))))))
def a2 : List (Nat × Nat) := [(2162,77077691956549384982896779),(12,5111484170553711196988387933397002),(2278,8892263001363764961419),(2460,77078356111393632564682891),(1218,631425892231298257173300756510),(2935,932298454414376989),(2659,319898658830836473976914432303719334002717),(2231,958240854931512913796581859487),(441,2810221966266699636507828574879690549534900253),(1178,4237484613616898810960440836817118925378813981),(1500,41873278330128670490075330184363614225),(1265,3150964997791570510137858863952339463534914476426332872716),(1354,14246485190541942973972607200878566377633938757590285119653268069176934404)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70478292522281 111540904448824262 130817941608794070 248474112376377962) (.w4 133361283631615526 48626977735509734 119275354271057250 115059779505556714)) (.seq (.w4 48345970945370370 374301085168108890 409484868887449302 293756220241161238) (.w4 319413554574197454 62139623619890894 115768006747300714 369085542873368602))) (.seq (.seq (.w4 299704121561913610 374338648989707742 353046928093158449 133490416322816098) (.w4 117308289386221262 82693142446810330 116041578985750838 48767032301003966)) (.seq (.w4 197388319612539050 326304761120886490 94934318720690574 48628107249780086) (.w4 48345971148916066 413138975482250586 182432866963759430 28641421358597294)))) (.seq (.seq (.seq (.w4 323073876402176002 62139623572833602 330950227681018530 48628107308895962) (.w4 48767032300995938 48204065163651406 119275354380898006 160379514367577294)) (.seq (.w4 150248691588730082 49190649520396554 62183282032051570 64818677929938429) (.w4 24277240483479670 248476478996683898 10916889920867546 173646990492765502))) (.seq (.seq (.w4 128704886280359421 45534738785047126 253960799923536942 113373154510053098) (.w4 334746257159955390 133502051278850278 114774782797096754 74391709247018122)) (.seq (.w4 71287070586768066 225533304750934822 160374007975838610 413138975435590882) (.seq (.w4 397103319971602758 213440944664652663 29773587440412466 48627029531897222) (.w4 160655482952549730 413138975435592142 303054944696082758 296752508364334002)))))) (.seq (.seq (.seq (.seq (.w4 144467957430819294 172056340485705254 96898613310856378 323070796646252550) (.w4 131808098898092206 62139189851138934 326310121093663970 119275354589699650)) (.seq (.w4 48485548717575386 369085560053762698 133631226803458222 396962582392679902) (.w4 370922722953767958 48348011001878202 48485548716000602 62182904100890874))) (.seq (.seq (.w4 252701841891208033 32161950194671618 45670656310226294 116461051362352934) (.w4 126040052407271850 10770109737800962 363744291538017294 296607836706767522)) (.seq (.w4 184299282502979206 272548104275299534 109427466802104038 321948496106949906) (.w4 381189430752250158 62559276055071870 48628107296442270 49048515871311202)))) (.seq (.seq (.seq (.w4 48204065163651406 374292920231464662 90995932479169726 150107794928108910) (.w4 409487836709853450 88036025956209783 71286275963037110 48628107280058830)) (.seq (.w4 48767032300995938 409478670912792826 83672324922387474 130823830072139434) (.w4 62559606827589958 90996885882471782 225536405717452142 86636532130326830))) (.seq (.seq (.w4 409486985966454110 63413193169085879 367542026183846170 24989470616259750) (.w4 83115311937028530 133359136226485982 370919257882036494 93101282481213706)) (.seq (.w4 94928915557190662 49048515855189850 48204065163651406 133781082645924970) (.seq (.w4 369085551463565850 47358502196547754 133635869575807662 81605055360478686) (.w4 133353247958833933 174031763678102446 336014273323404514 35538704997098554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 254383012377985974 11055333910839982 133781082468978338 94928915557190438) (.w4 48909053945513334 150241849745671530 413138975168469258 409487144939495750)) (.seq (.w4 363143530032081938 6556819515579234 42022662387598242 204706188070421154) (.w4 116322482964736302 48626977735512330 48204065163642210 318985106012580090))) (.seq (.seq (.w4 396962582392671958 313785265515244566 318985105824624014 78886739370945910) (.w4 246646440707036806 241579418649693902 321949531138762062 114501579755292734)) (.seq (.w4 100419588897836250 94928915557190402 51450815591286134 133639979846277386) (.w4 410508565737447750 218542997570417 130820007631727202 6411293379073986)))) (.seq (.seq (.seq (.w4 247349625484411066 112388696561752918 183737668132217766 62562497344121090) (.w4 49190120899806566 48345971148916082 30332517215700314 111823697651770270)) (.seq (.w4 243840306749178542 397103319881023802 248904060183159711 326303386585602902) (.w4 30330013518601794 243828435399409666 318994043752218938 374294762804153614))) (.seq (.seq (.w4 299707364262219950 49048515871321566 374339031230261498 121530938292768269) (.w4 344467082516437498 29769889446430758 49331116148859782 47922581579303942)) (.seq (.w4 330945185375920010 149816544605964826 134758668703959942 48485548743136810) (.seq (.w4 409480290344839418 12749311212891154 297733706682532018 344567697633250510) (.w4 308152975000409598 78836282232190 230601782830635514 63685979195381738)))))) (.seq (.seq (.seq (.seq (.w4 131531262575317466 54398473385740590 108299123020203458 56929995564582246) (.w4 49190868223591766 158264131198977394 90996885944737674 149826319951398254)) (.seq (.w4 297734724439313286 396962204537791746 134897516394621939 293793370366608058) (.w4 128144951402629914 299988985233083086 48627867020766198 158404868883416418))) (.seq (.seq (.w4 149678444446556430 299700818908480174 396962582423997646 280843009144166803) (.w4 71294586002262 243828435377003582 330956283586478394 48909054178955010)) (.seq (.w4 413139018352756074 93101282512803810 115767847769146726 115343457818841250) (.w4 409487840968647938 249327234929699827 119982821264261966 410324058017440078)))) (.seq (.seq (.seq (.w4 54404185692245658 158552044229166438 149678440151585166 115343457818848734) (.w4 395827774793131266 293766845990251894 299985867011195598 115343041238084598)) (.seq (.w4 280888956721767682 321375830651506329 71294538949558 243828435424058430) (.w4 117598693621432634 284082741373774834 299711904057599234 374338653284675038))) (.seq (.seq (.w4 330947534691707341 369085551463565850 111540585587380394 156007976337346086) (.w4 36944782796466938 211121268785978 34976815647490050 327433942161097690)) (.seq (.w4 146581613878257734 46798799094746330 340799897561661750 48626299068680842) (.seq (.w4 299707364481500514 267941112088046610 390481695549751441 20480884651131758) (.w4 133493469834182778 268045754409755862 276901491640308642 164728174))))))))
def a3 : List (Nat × Nat) := [(441,175868157636128025620401658464511223781582985657139230),(1662,10425656229883570055297820310749196),(1636,34231697997501454331233972367447531537),(1995,34231697997501756562688876024741208081),(2659,76168193321887157769715741),(2812,631425892194616471749915828362),(1903,344399987001840993906787303926938590224401),(1256,128084077199873663905377580617397057505594998473100131392970520922537077403641325318882097902398942097680971114703875276022261636458381011402250783272581674791738638340)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 315042806965146529 112523614366540034 117447343200209278 97043083238385998) (.w4 353040322474740918 116322048897385294 111540066946844558 127439971293663438)) (.seq (.w4 46798855112437130 340799897902583514 48626299068680842 225543247834056034) (.w4 153485503300309442 48204065163652574 397102937731180794 79307870657221539))) (.seq (.seq (.w4 176840135524684666 68052702456385742 117448678954567658 80997386068365482) (.w4 410183298981234726 133772410869456318 94937836283177970 48485548695291254)) (.seq (.w4 299707364486359290 409487840989752798 120966266020074403 5418876694236670) (.w4 156015019887500534 37237768207270878 45541086712497334 46797824097846110)))) (.seq (.seq (.seq (.w4 340799897561661750 48626299068680842 133779158495724898 73403746520214514) (.w4 5465696293694838 155174873078901137 187955399147982334 3589860644164566)) (.seq (.w4 111678656611155970 116043022328860294 326310121357251030 73397115045355074) (.w4 267906327095348774 115760224167199566 72974996949763422 46799799805348058))) (.seq (.seq (.w4 340799897902583514 48626299068680842 225543247898674530 396962582498320710) (.w4 42585684310076438 345584452591226502 225535344951501914 409487836604206810)) (.seq (.w4 70560213411423 4296017625030102 10770345915777690 126034383284406066) (.seq (.w4 412439638512568606 130823829959279330 154886328595584102 153477781191202490) (.w4 62560508720647294 117446905103845790 70161050436571306 113366518714271806)))))) (.seq (.seq (.seq (.seq (.w4 381197311983035998 176838223995410598 340799897658524978 48626299068680842) (.w4 395833332475954530 409488330594916618 331761874742357014 175572514524301402)) (.seq (.w4 92397642511484534 70166067072278766 51446327659792446 71292684060267426) (.w4 48626896122349786 150100115824903522 413141779842535598 409487840989751694))) (.seq (.seq (.w4 351495427187446691 279156328138089562 359515372172811574 345449990030033326) (.w4 299704564127311222 48485548750474366 90988283063634570 86635277874169198)) (.seq (.w4 150107794927584606 327473447248402698 151366392169178325 106329347918989270) (.w4 150100115526321510 396962204246806702 237498920528808027 29063681040782758)))) (.seq (.seq (.seq (.w4 46936289800552818 195039471065563854 34558391563131677 194991792289678198) (.w4 272962654394191358 130817954358700022 146438333769264554 48626595449867390)) (.seq (.w4 46936289731478882 299704014397837006 369369049669766378 48204065163645194) (.w4 396950856866932986 145605482853412214 144472560876498350 117587475319821670))) (.seq (.seq (.w4 128709353110279527 240450727207576074 192739992475996954 359944456627882042) (.w4 411309301965588374 159807879759992230 319415002309534654 48065286242634986)) (.seq (.w4 106329605619385682 117446913694041734 48204065163651406 46942835141978362) (.seq (.w4 115766576748236494 195039471065440582 298442900007890305 27800105821077506) (.w4 280959768831929774 293654651689046138 236087984972177554 109716981957594730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 359937902754342102 25274935618504946 48485548723863982 150241849511323898) (.w4 46939540821969606 115766576748236494 195000107406527694 396962582323601734)) (.seq (.w4 113932883197207999 282812818493082990 282851189480555202 775127946697849) (.w4 282812844017385490 130818843460177618 73688232322737402 160656737389448742))) (.seq (.seq (.w4 272548104394706126 46946915394721190 100418631148315738 77619621828560230) (.w4 86635277874431350 150248532415939934 299704503699839242 318393376728362002)) (.seq (.w4 493507032456146 23152165116641282 112528768095823826 397103319616127290) (.w4 12033070298340307 24988109001655070 306603943482429034 112950868993183230)))) (.seq (.seq (.seq (.w4 214837921411958838 130817954358700530 369375646501247954 372041537032628642) (.w4 51439889239183534 15276900450766142 331273359793531922 187392474931732161)) (.seq (.w4 39900347291474738 18367129174213426 156429720454627350 28363382199750998) (.w4 250583688600552218 130819569323681746 197387649682049350 272548825736612838))) (.seq (.seq (.w4 321941074138834118 330954582970279514 47922581795442394 108300192455657450) (.w4 49190649180783974 48767032300995954 48345971148918026 225536406015771994)) (.seq (.w4 229054189288926582 126041074653007570 225533394990340538 409487840989743174) (.seq (.w4 278031317363631479 23158964147922294 46945098610442554 331272981847933646) (.w4 176276717224924545 73961619887948842 359938271961745478 331229671091406742)))))) (.seq (.seq (.seq (.seq (.w4 106329347961201598 99152625094954070 48063838740874598 51442513513743698) (.w4 46939541021723966 115056446800072354 48345970945370370 397102937693554010)) (.seq (.w4 278027742851870070 120967833620775446 24842101655014986 328279806080912558) (.w4 68052560778567250 331231028274726954 153485675335847110 88314567158205566))) (.seq (.seq (.w4 86625403744225010 48909053944726878 97043079147357546 225535465122103610) (.w4 374301342839145782 413144043364617890 175335844738575734 324059012662362901)) (.seq (.w4 46939541090804670 126001222942130882 358391942060250010 11050854350397550) (.seq (.w4 23158199630628278 397102937628937834 211996618894710 128677915163562322) (.w4 231724839482626970 131807540620236942 29250709782998034 228495994785697353))))) (.seq (.seq (.seq (.w4 261982841122783742 156149134561979866 129838667656269886 52286221195872574) (.w4 24840873399487642 51439889239182602 131802090426404158 397102937457893702)) (.seq (.w4 176283828628204918 162626160041732086 92399055382580942 272548104394706126) (.w4 340095729099543414 176840676660284734 225536405811956422 48074460428963034))) (.seq (.seq (.w4 106329399459382610 48485548743134294 369085560053762698 409487836673674506) (.w4 128154000941421475 109144445827225098 333340261159864702 374298392005380350)) (.seq (.w4 369085542873369382 409481119135641054 200765936947276818 112523034451979658) (.seq (.w4 48626384988614110 396962582457288034 200485201744014731 98731211748218726) (.w4 369272571508883882 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2455,2832475066117900520644191827253756593963393053),(534,958242064189270336211716014250),(1369,85405495192084362837893622678644310074),(2923,22931759033497033900024457490826764305),(1780,2292152471575043228235810298109968),(2397,24910163557855852615081573269208423242480155034472222093180960),(2353,2821364167270707358363806445591461603525763088),(1393,34231150345206869966222494660265730077),(1940,2623821701857558924259939407925498613869538716974548385799),(2017,16949482576071269497053500850441527302),(207,21494758125592198430324803413475549590424382590234296242855968),(1256,60452157666896978498535453),(2398,631407756573026511575996153885),(2914,23112615255558211574488466255491799125956631961617),(2623,5610965778994152678622257833378580702780625111346752207310241879793219159126106323801308350017303174793843696826253309077737189570633758)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160799618093747769 135190875359217726 80998438320940410 413144043509979550) (.w4 100417823676106250 67625842816256770 49189773006931286 158544365126223218)) (.seq (.w4 158404851507073182 103515942519381898 374296747184694530 216781219373460498) (.w4 22448933191621566 24559522820063234 80581404426994322 297740329342148994))) (.seq (.seq (.w4 15271320215989266 249888625546533823 395968585227898522 54399164844936950) (.w4 369085542873368602 297733706670738698 132504682751921358 301999962215485598)) (.seq (.w4 229054125901811289 254101554579184058 116605126088921662 230605437846096994) (.w4 134759806629254746 54398949999717806 48485548743132650 66218450752309122)))) (.seq (.seq (.seq (.w4 117456697629934966 284087706395807902 117586508986256590 409487836348220050) (.w4 126602869217203803 221176034720154146 409480290190958474 129269863562125967)) (.seq (.w4 7958980520381650 70375462994430 311241803779878362 275354830953844094) (.w4 119980304471758826 201334131940600822 112523154572247746 111113829851006474))) (.seq (.seq (.w4 48063916050285926 158123406791607634 115337316015611786 11056979149654910) (.w4 301955869850930870 222547728364416018 64810461761569186 192743969896726530)) (.seq (.w4 79168747874093362 58207108413461950 215402739855853810 337562909542261126) (.seq (.w4 116322478433176446 149683405179658122 74954135124120482 49048498648844506) (.w4 112528768416679266 397102937731182046 267051323444603279 260722435738111698)))))) (.seq (.seq (.seq (.seq (.w4 100145458294102578 48344794061539302 107315635653774354 68471758400721346) (.w4 6555681655427338 374300732776844494 23717747935871890 109571017459961558)) (.seq (.w4 74388909113413338 351820655147822098 93672135209593001 109574870344339906) (.w4 374291683522842318 82687352690249898 114076880829615834 173040814694182262))) (.seq (.seq (.w4 128705900020304738 192042915124414186 326311203435382682 116038516671843530) (.w4 256365148539913162 39337487384773650 7670212442922402 150100064178216990)) (.seq (.w4 52009384918716590 115338844984772370 42296681164768242 112519821792445090) (.w4 397099969651868562 201860498692189202 25543865104794862 245950011588025906)))) (.seq (.seq (.seq (.w4 301534142591732886 120975637677018622 16818815142396210 42296681166340098) (.w4 111397155995975866 114071228297842862 82695062070952610 53974821884856302)) (.seq (.w4 86916753091790910 133353849156078782 389633229063660582 119276608430870698) (.w4 396962582392674570 42158476870003734 277472760828067890 23717666359288134))) (.seq (.seq (.w4 162032502440668534 225957965408176374 414260799132740694 133489965152667546) (.w4 385562562206310778 254110002763599214 166432016527593166 48908456950171458)) (.seq (.w4 63685979438918370 150098449144939974 374298233252417710 133773506081656534) (.seq (.w4 397102937628945886 634677039574390 147423638118800090 42302350906953422) (.w4 374294749884125250 23718349231295670 62848435068276438 365717544692591990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 271697791140432938 374294882901763854 23718349231298826 62843177711898326) (.w4 409487836709855558 389634809921054479 374293268311510334 133777865506754730)) (.seq (.w4 62886969409220062 63690514702078585 133361283714975174 48064019134747334) (.w4 57915922741929374 307450189804668818 82694697259047178 386160980252109842))) (.seq (.seq (.w4 48064908385395465 371481481844165626 366273997170346702 96907143228500334) (.w4 416621443439864850 153476320643713926 108441509004684306 347844017607086542)) (.seq (.w4 87330470213265902 96900030723330262 47078130940710606 386117291533470994) (.w4 150248691409422638 299713089453627658 320928442520120338 299704954797490362)))) (.seq (.seq (.seq (.w4 347377224791032482 249040687322172538 201751941938748246 288445900035529914) (.w4 111397155869755130 23724001361207842 319124327291880618 225540971346463426)) (.seq (.w4 347880001167371638 386540590611498497 347836342514289142 52713072353283790) (.w4 396959824821291046 62847579235265910 400577352239743286 74296604426462))) (.seq (.seq (.w4 315616507337450086 116322482686854658 63695509931230550 347835977493839922) (.w4 67907446665054502 112529360800515242 32165399060614238 396959232163521386)) (.seq (.w4 260409278122896406 248473090265251842 88034848863627334 115335370528859262) (.seq (.w4 32163096776608986 260482402791132430 114776861489307369 73055249564898) (.w4 116322714780900562 117308109035474138 74665198847896950 16818690471570318)))))) (.seq (.seq (.seq (.seq (.w4 155449303974876778 171211284454641362 214421146602900538 259601445162912958) (.w4 79449720342387946 100278305951520374 94367503472469378 48344819797002454)) (.seq (.w4 71144980126172502 96900030780344290 111816267740155598 32163101071576282) (.w4 68191391476681998 321939502210942574 386123038263026574 374294749957661218))) (.seq (.seq (.w4 396962582392679902 150942594014489622 305190710280265190 119276608430868542) (.w4 68189080561853290 299712264992657030 413141780038488234 409487840989751694)) (.seq (.w4 24559153700580063 72665468656878914 97890823810647382 67907446674622510) (.seq (.w4 257341454839909926 24143362224360574 114076880569306786 97930226154810386) (.w4 129832551570023549 368669751361865046 127442784373508138 269727899962776530))))) (.seq (.seq (.seq (.w4 116464783504118970 266909778390220822 7670212450255082 13019104585263046) (.w4 73888475972786 119285679600895430 111397155965831902 243828680185684514)) (.seq (.w4 131801394475761978 409487836604206806 97329732528352278 133464085089553090) (.w4 128714494080655430 299704014357207602 225534782314320042 102530350580959202))) (.seq (.seq (.w4 241690324588243986 126031028679936234 48627235596470330 319835973488018774) (.w4 225541207724599662 396952622138328978 259979777098329110 390765318104883734)) (.seq (.w4 155866774809150518 135328202830319942 80294256919651294 293798073277288042) (.seq (.w4 243835552305185198 131801394475761978 130825268924190422 307452826679577310) (.w4 413146319636338954 25028585132335430 367542026122759533 185436318))))))))
def a5 : List (Nat × Nat) := [(303,2141045784568659556954491565125194215208517661),(2140,9408978998811065311370),(1775,2141045784568659574290488740763207911050838045),(1430,344399987022076361788946129893291977039901),(2211,38733361788926763323003650429633389434802423463961),(2659,5866686165519763226653),(1971,343027723789190677681380358174101555355664),(766,191585238100813924859779468571367835940610622373322878),(2960,2854842513473959722937092473633341092997980286),(446,2596462903819903242032984908627997),(1850,27019564084849969566664767519854498386974218255894015300050961),(1844,107663158025437082349045864923339944020229033977208724683979028350831417237518),(2743,623982233211971728132081434653),(2267,37782510824073875889037329),(695,347129889119896069984902861117215597879325),(2272,42374031008256386023660654082466996363),(2065,404099268181821773001294417686125446075721214255964217),(177,5111662444195385445024798297268241),(1414,3408609828491216037686041914996390995400186097767107010617)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48907778375489049 199111838511467038 326021911864744789 215068525274302) (.w4 15279795278125354 156011575457685270 160373909274694482 29063216955593162)) (.seq (.w4 388515451240916294 388365101596090850 24984544493110726 57916012934669246) (.w4 133773969953326994 307445628329593950 243828680324225290 131801394475761978))) (.seq (.seq (.w4 299713089453632222 97930226143145334 288441574957460897 62848254595768014) (.w4 112528768180748994 24137924519723922 147852656808537462 119279091118967286)) (.seq (.w4 221877901151895554 25274476176671650 320257971200140194 117586263984506478) (.w4 243829143854582494 133642028558909754 307444442883629382 409487145220118794)))) (.seq (.seq (.seq (.w4 148972514053172246 71006948593176722 90988253261276210 366130068763641590) (.w4 307445624186406978 366175878948391214 159949622445286525 127444313671665634)) (.seq (.w4 133355700534316190 82686605365946534 396953498536840922 385837537904536950) (.w4 396953047395535734 212164016681682679 48345498416786530 183463090947820546))) (.seq (.seq (.w4 153476320649095486 258434812925774878 32017978585977438 409475831891566918) (.w4 120971411192447163 353749052269993638 249035863998529694 240873098259136698)) (.seq (.w4 70375187349518 4151878462278882 192188376918720618 117305166992051414) (.seq (.w4 207802185358972306 102530286172182454 71004663563094846 328702379160175974) (.w4 47499815124800606 115759996533938078 307445628329593950 366132645785438918)))))) (.seq (.seq (.seq (.seq (.w4 80997755372635894 374298233325686490 396962582498320710 302943500665990166) (.w4 389215465342348306 385694241615588054 3736035406316870 133358015244861750)) (.seq (.w4 109144445571246246 374294882998225150 133777865726429894 409487836604214750) (.w4 305616337539858539 150101215056562614 396961474102366382 415293816184152559))) (.seq (.seq (.w4 176701279174728925 114783007535212366 37788138276197718 633715995116346) (.w4 28077990067896334 24559153599546134 225535224942759066 23154879613963994)) (.seq (.w4 42686712894925846 305621280808698286 116321623708740390 133774567041998170) (.seq (.w4 264422670584188578 48634129071937301 103374118354365142 97040957461432634) (.w4 94481815154789402 371486558691986378 48065084376158378 409482605339550846))))) (.seq (.seq (.seq (.w4 314337788099339095 240880167841107454 102536973484626382 24559153512123166) (.w4 305621487246443862 116744708078512494 257350272232393754 299701935423428874)) (.seq (.w4 197492963628755986 86908712945527118 92254916163865222 103233806094764602) (.w4 115336143462533698 130816202194619190 225536410206677718 299704503699836634))) (.seq (.seq (.w4 115480144217222518 171916526554522458 228497966073843410 48062601857796566) (.w4 115054831659059978 342635064351206938 304778436369129106 89722423296337158)) (.seq (.w4 111397155968322586 225534786755694766 299704121485885754 397102937731170962) (.seq (.w4 67908507815553407 352199693508520978 128708395231027310 315606044797118398) (.w4 326864283481868258 67908082613822590 373732470195686950 97047880716986734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52006524194461962 396953567256317246 133324992573812086 284785046028496406) (.w4 48908968047616046 91693276215444822 87330431266654822 111405127426311794)) (.seq (.w4 299704121560209674 326839039062257014 388507320665451290 83117338910337518) (.w4 52007086878829646 305621169418840863 299701939718265098 202462461986450806))) (.seq (.seq (.w4 151646415458208322 133351508591848986 388369091636692302 131808726051915206) (.w4 374300496538435690 396961869533747466 154188996291177846 114492908344776302)) (.seq (.w4 396952355898853630 154187537227753551 363036953474435850 269023271756958986) (.w4 80997918573661238 213575015506357266 48068004880126142 100286539627439310)))) (.seq (.seq (.seq (.w4 399766311083510526 104782309526933898 48908890775817030 150106085588142146) (.w4 397102937440199202 19777141510933411 120967945206563694 268037289017675370)) (.seq (.w4 328695108115179994 72834255205508482 48344794027198290 341079469906792842) (.w4 67907446673451542 113649368108832694 227080846129442366 299704014160858830))) (.seq (.seq (.w4 111822817273782818 409487836400520374 296332747483098134 71144791146301538) (.w4 370779456548177246 269030496128797566 48908890785647570 150106085588142146)) (.seq (.w4 97042082657538222 396954713808899254 106198045414239254 67907446673450462) (.seq (.w4 85642831533641254 97047880856176242 396952557764024586 328667629978594678) (.w4 71004500313970522 81003978860725614 169143395250931602 321942165403930317)))))) (.seq (.seq (.seq (.seq (.w4 299710890658964366 111822817469729886 104754286005267830 46799284439421638) (.w4 225541207724598750 341124983978396942 177544269521161937 48064023472577074)) (.seq (.w4 97603670887695710 127441264009225078 27805221233433018 116321624014520322) (.w4 46942835141976610 257342030177837230 341081325289144978 409487836604203318))) (.seq (.seq (.w4 71216218483734 46939541199196954 278027742786978450 128708395480318478) (.w4 315611018256657722 67907446881978414 71004290059406886 328702379160175974)) (.seq (.w4 307441749857477326 257339930039356102 299700814630293154 306362446397386102) (.seq (.w4 306597252039904977 71005295002979838 409487836535130822 30758689838109159) (.w4 7529470794994226 411734826010214950 111678755511276606 338977581907253974))))) (.seq (.seq (.seq (.w4 48064212431997338 103664496888713702 150101215101127094 373173303825992390) (.w4 3590573407143826 25263205973164918 27800904569917002 46936414462607362)) (.seq (.w4 306319135875736510 131804057521431074 397099969537582558 129798313334221842) (.w4 126032854128466646 345872352763774310 114772149870594946 3589654388085530))) (.seq (.seq (.w4 321937466708918274 68189772030878606 150240668571209350 46939364928070178) (.w4 10917564323536018 397103319971602758 337280528385090051 127439868096092982)) (.seq (.w4 150246836102572330 131808511402517026 151653789845890526 397103319971602946) (.seq (.w4 80016638857224911 88598095108708534 214134775154542650 192182291053609638) (.w4 415668174008288022 214177046402630062 0 0))))))))
def a6 : List (Nat × Nat) := [(21,5111511405839149178226082136416285),(2743,76169706049476794127728669),(2601,2843689418615393888678276763643829869217824798),(445,5192928284427501864854511569846460),(1303,190836766541327022725200439934035733076415439669657739),(2152,5192836662356525608579843402899595),(2171,5172640919437505943919681523482763),(2741,5172640919436435974213311470493835),(2261,190836766452115872329216096202636020581148566579798063),(2761,5172640917623047244791366903128203),(2759,5172640908858298136572011931115659),(26,60452157612853782970089501),(744,345768926515640695447693958069765690089611),(608,5132046383019097776358359330709643),(1201,5132046382716829373916209982046347),(2423,344399987001841000254090713872798142693393),(1858,2819569400996889786015163009441809),(2176,344401980965546466410360087450920658640913),(2227,344399987001756814286347352964754642804753),(1521,74195458897696286289751849532063512675294713251352064781858191987874423275680370119534166185719259479454013443940362)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130817576412977093 58056879059837646 131802090456031746 299703893814355422) (.w4 225534786755693662 341124606032817170 365181211737656225 150100222914404481)) (.seq (.w4 292852025213786378 95216107165786901 20059165986982958 27377287901026666) (.w4 160088895177562554 116330871079113150 307445623999631626 225534563179498182))) (.seq (.seq (.w4 11058301800220742 131801415928055094 397103319971602758 358391525491513903) (.w4 333483150476519742 23152075115799322 97043083238378590 74527382852799734)) (.seq (.w4 46936289839091006 397103319881027234 108018188269628434 68189080644035042) (.w4 185855167547681810 58057033813141022 168396397208867030 116744484701808778)))) (.seq (.seq (.seq (.w4 225534786755694766 341080943062355214 413144043559518314 397102937731180942) (.w4 268180754089552011 53701176652137514 34552176561171178 48343329442301446)) (.seq (.w4 68480988326731238 117450014758079722 63686185278048966 52004767699373702) (.w4 225541207763127614 396962582483378502 38637910582008367 371476602769441750))) (.seq (.seq (.w4 114777132300305450 213570777248244670 71003714540996338 328702379160175974) (.w4 117589133040622126 81005567965332786 74244164157638418 3739952405743046)) (.seq (.w4 374298233252424414 396962582392679902 14999246861741078 114359034133286398) (.seq (.w4 38644236731230926 71835526045954 415817127914702174 116321623973244002) (.w4 97043078908416266 365147483062996238 168396397048563966 341080943062353982)))))) (.seq (.seq (.seq (.seq (.w4 225541207805067370 235805990417017230 396962582498320710 38638609477250070) (.w4 359795846394482386 114775268113591858 385560174364139742 102533777945069046)) (.seq (.w4 71003714350811798 120972944665937238 150248657144709426 133350198402812614) (.w4 130817438974421130 119276608440701618 307452826558473694 299713089677760778))) (.seq (.seq (.w4 235852964731366774 369377738142058909 46800684906619139 97047799164606391) (.w4 213543256402242934 37506542826357834 206146664254615090 111395794431714961)) (.seq (.w4 202216705014440482 150104749851484641 269348486959931938 359795846569856721) (.w4 385559427038514686 54115550790485962 225534786609285090 397102937418959102)))) (.seq (.seq (.seq (.w4 223007584048098678 71144791179724746 391751008746538334 40043889315875006) (.w4 62279218528980586 262828644989601110 14284878690714918 269304643576463774)) (.seq (.w4 135322623513923910 179236873105249002 34552232472417502 37512830626365746) (.w4 202179227147633378 160514646953626814 92403234366624202 235810289674028658))) (.seq (.seq (.w4 63685979232865926 150240801536542974 117593054296351266 386123708267169222) (.w4 365147483063003534 396950200107606342 177230879884258326 18510671364041762)) (.seq (.w4 21861627645723194 305200584464338182 128711242837722454 237357332512975906) (.seq (.w4 307168938005561366 111397254895574470 87470438562865698 36803907802044682) (.w4 27802725731206218 46798765055868930 130816253498294930 409487840989749574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71005359330339875 128708395416104250 114780357451907618 221176034731437090) (.w4 196130379504091926 130816201971543574 117454816493376178 119276608581601990)) (.seq (.w4 131800995043288542 396952175516131654 324447227609820534 78063212364874) (.w4 25272268356918490 73537594970803710 159812303922990238 150101215101135166))) (.seq (.seq (.w4 119278609935702282 131804727369868766 396962582483378502 273111844435176483) (.w4 235953896212991594 24852834883405706 117454816545410694 119276608581601990)) (.seq (.w4 131800995043288542 397103319971602758 296048683482652243 57914324779735222) (.w4 130815497637267698 321942989767123962 273104564408092726 72974820903555990)))) (.seq (.seq (.seq (.w4 48063336250672954 150249400260568138 225534786578752034 46805623842475278) (.w4 299704503699836622 397560716808760342 369376831903959453 396953485515753370)) (.seq (.w4 337280528385089107 415111207004216118 225541207602302598 341080943062355210) (.w4 409487840989749574 88175539270359863 34552232404522934 37510532818871714))) (.seq (.seq (.w4 73545162586006522 273112411352931126 397517663740955058 46802411218600250) (.w4 119276608711626446 117445547958674910 225536410253339358 409487145220120902)) (.seq (.w4 233389724751571986 410042140628682202 100422290478143798 374303958436612122) (.seq (.w4 111827718005657758 233460805386436918 33148903588174833 23715291177491330) (.w4 155874540397854730 7253819987398406 774294588818658 115341971937886210)))))) (.seq (.seq (.seq (.seq (.w4 48627574936380466 299704014171609578 149819860623756414 135182478616371082) (.w4 10918938729721310 271706465729097078 79734996378387106 115337230096074086)) (.seq (.w4 374298473635587250 413139022508924810 396962582473150622 389634809611590123) (.w4 374298473596000910 149686926868287650 233460805386447582 389679417303174901))) (.seq (.seq (.w4 280704783867121401 113647783248995182 194154398345399866 24136816672448838) (.w4 413139022473792178 319169553554411678 48344794302065097 97329712129444638)) (.seq (.w4 149686926868286130 91665029584858130 83110814981099662 62559787198129662) (.seq (.w4 417639980728126006 115336143468432002 116751485580420274 112523154654833474) (.w4 135046289607960974 233417168159313666 409487505752010206 280701549855286127))))) (.seq (.seq (.seq (.w4 113647778965430070 170223927174041146 54260415804938418 52002504409679198) (.w4 319125916630582698 233417168159310510 158123406796464454 386117867126333322)) (.seq (.w4 397102937731182046 74786358991339 23716184878030854 397091804899385670) (.w4 14857383930867062 271423028926549766 7811985024946982 24277218889502298))) (.seq (.seq (.w4 288449082614942934 326021795644118902 90849959491737570 154321634607565394) (.w4 79739261203187046 80152497335896278 62843302516950638 115760146937350210)) (.seq (.w4 149819860379967814 386117867126333322 116319867203038686 396962582462138266) (.seq (.w4 44970851342068758 38640938298316726 135319097346294742 211184184370731942) (.w4 116321451954078542 32167185829268698 413146680449240830 62874805886851562))))))))
def a7 : List (Nat × Nat) := [(2080,161649390894233526693276195637494810628160959686049808),(1196,626459624226532673366655074443),(2112,5132019146827076200952177513037963),(1517,500954132715581781878359441520131865575453),(2165,42041581965590239883599414157796007952),(1464,189218099794639725525174561171024589881373),(1436,4746593940515504278047090285953163),(1913,39216384264858120164789201605684740235),(1940,4766896157462089787949039433646219),(2743,7379413755156121239581),(2768,594273486063590321107327524881),(1658,76168193267843962241269789),(446,41875448711374621683525690477682860049)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121493555980732153 224131143969998378 218620420096150 213997507926495562) (.w4 297872966474860838 288445393086778466 299701205193796990 135046289572170878)) (.seq (.w4 115334704784551390 374295918130038386 94647444888421786 409487505671136434) (.w4 241720614845393938 24282609193134990 37652653669291122 249041262977683550))) (.seq (.seq (.w4 18367129169364238 111402868172587486 233417245723011470 149686926864884098) (.w4 16865428567173854 285920304531968053 34552395817751298 16818132013220654)) (.seq (.w4 230179523125513978 112528768178659614 135038601741536350 115334704784542990) (.w4 99152625156818546 131525356992792806 79732355235786110 62849375369495910)))) (.seq (.seq (.seq (.w4 409477992608639710 76924325911833618 196964329213200142 74388865898317274) (.w4 55945060802171258 80152424215939470 152913778902632050 413147401986840182)) (.seq (.w4 330524879813282010 149676236720122254 79493610885294814 410042140859764281) (.w4 79450424819258262 409761211274561814 95069657375378178 10909073358260866))) (.seq (.seq (.w4 284090042989874282 413146680449240830 396962582330936590 326027563800233723) (.w4 48346877125012998 74240680936678174 119986008435787538 157426303294703354)) (.seq (.w4 386117867126329506 409487836542479838 172057504541083387 409484391900719938) (.seq (.w4 410605532086643730 339251377382037682 48629314140572454 116322306767789154) (.w4 32726424891891122 320963939106884814 3029869700522934 132504682668556974)))))) (.seq (.seq (.seq (.seq (.w4 135044743389710074 111406330014540102 284083445780392334 233460423146023646) (.w4 95071491554485469 98316618291415586 227092648522878522 299702571269558006)) (.seq (.w4 284083428600648058 149678444258987114 191449652573842806 52718350706873510) (.w4 107457184984015278 99152865575770506 86063583415437042 93663686954517862))) (.seq (.seq (.w4 82694757155153074 149678444501601310 409479216590295418 75515628250967058) (.w4 269029658610180326 65516069030267846 100278086870698378 109988617317586438)) (.seq (.w4 149960365981898310 96478020127886602 131490122415287318 72802230409050) (.w4 127862780604384614 376266247257269478 200625402190037302 396962582252947354)))) (.seq (.seq (.seq (.w4 111538018251347803 4152935071552486 774058459471594 87899935475967794) (.w4 82408218368083570 416516065093027290 200625402293191502 413144043308255130)) (.seq (.w4 284083188291538014 10910567916448478 376091877176847734 416516065093027722) (.w4 230744496025573686 48627428692790018 200631376469363342 111816267708697870))) (.seq (.seq (.w4 149685741716185414 396957209469067146 106198633755159926 239184918454666758) (.w4 374303958167653714 233424907826827422 105870109930368018 109711991155395582)) (.seq (.w4 20762758945249586 129277916579567798 172058917488233638 343050086788825878) (.seq (.w4 261569987407052802 117454103447536046 135181907445875002 132516235967276438) (.w4 397103319971598494 376405571858376215 100136198330845714 128147408145812258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 96761595383588374 396954653727337282 83540078827908470 13447600689843834) (.w4 12878328440619406 23152620474929754 113647783255802554 230460688875458202)) (.seq (.w4 109013577946573902 158404868644474626 149678362686988170 115337324605934698) (.w4 406145321358001778 134900745931004593 73716740195094 241588584098108642))) (.seq (.seq (.w4 113505555319299338 149686209572970378 94647444922501926 396962582223070386) (.w4 130395823812156683 42439944303742166 45541267202052190 111824603994587998)) (.seq (.w4 52709777888316622 134899131219512562 116744699539819566 128153640174944962) (.w4 79730851990674698 94506698840016230 389642205645841586 10911723168661818)))) (.seq (.seq (.seq (.w4 413146319892191722 248800809376746714 179796005076405881 248753512841419194) (.w4 131523299615769282 52711401702886446 406106004965361546 48345554264853286)) (.seq (.w4 330524879856010598 116744699700253194 284090042818571074 10911199069542890) (.w4 409487505752010206 154330408405412882 57925654915393982 149960361662810354))) (.seq (.seq (.w4 396960559273805722 108024845568945526 83670681039209986 343201033479854258) (.w4 52004059188236022 396952175547190610 25269368464977270 128145428100878074)) (.seq (.w4 301530071055147086 340517430737312306 86063145296012682 54678187160831350) (.seq (.w4 149686621869114886 51022147884355982 324165924431670646 36804032475631946) (.w4 324048532977025026 134760270535656142 178491993951513622 90715260590819778)))))) (.seq (.seq (.seq (.seq (.w4 222437256100513174 343192491046012438 299704031306910390 284083192384523358) (.w4 119980295823625482 343236046303596702 147422521335425205 324051556634010582)) (.seq (.w4 399071643110016534 131519812361849074 73961259221454350 134758080102337694) (.w4 169660685244502758 94647444880820442 162491517144335986 119980265797002778))) (.seq (.seq (.w4 10911199069546006 158127237776084234 374303133671428254 396962582498320710) (.w4 125331301194181007 409484868887456142 114492216854490591 154606235367877650)) (.seq (.w4 397238383616533566 286893711574769398 47218335743155494 82689409893215462) (.seq (.w4 157699888400108262 90285815426388358 49190868231982086 224550298419660146) (.w4 72979124486997994 189365694485041378 48064483083620722 157277886376379730))))) (.seq (.seq (.seq (.w4 48485548705390918 278918631884794106 181352294686721161 82124282285327474) (.w4 116180843308978878 199788334554355554 95633277411336926 96055945061536134)) (.seq (.w4 42013690139838214 153338289110453890 59885263776319890 157285406833968486) (.w4 409477992350812850 165413204343335954 268886519937568778 299701407315074702))) (.seq (.seq (.w4 275248135311525162 128567653462255749 182046322819403114 396962582156878150) (.w4 14851307834482139 157277779044144686 165484598510817542 85079172773121729)) (.seq (.w4 80857181295155082 268926270211557442 30892482174190717 191899252710117058) (.seq (.w4 296473533284166046 268881477673094758 85502841128553618 102108176748447106) (.w4 63262997857634138 48626629801744622 250447202 0))))))))
def a8 : List (Nat × Nat) := [(389,345766765810228536836244336071649411006529),(2935,53331548684317),(1428,135409100721789685124563103),(1981,42373909244469890193465618213966192668),(2670,1532675899944036096259397028128399928829231240845711753288),(1955,85407320608948993387618266663145037850),(1175,49328713489336225637246393335178333506794697261068),(1910,36913627727036837741025907592315511702474360098122452486254717174991882608373182363582659858159730760)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47922581596610009 299704546682540250 396962582182826358 128564415275769307) (.w4 120829956617211494 268882813505175870 74391232411535282 119136214683551314)) (.seq (.w4 151790021969778926 46516207536508002 71616435520226 232291212531670670) (.w4 151507413159970470 48064483083620722 72979124486997330 299711745049560422))) (.seq (.seq (.w4 415398811217367414 334048827419984970 112382872588586698 151507413262342602) (.w4 116326270928227874 63264694391869702 59885976905256250 86205454726792550)) (.seq (.w4 133078558836327766 396962582260031814 256361119892806091 14004464678147342) (.w4 111538898370369262 260865385274089726 15411663404474694 213963952755518482)))) (.seq (.seq (.seq (.w4 128564415234639082 19636459602519242 132926916567700858 187677282690868286) (.w4 11192317723219414 15418767522995282 111680069694325582 82695216920465086)) (.seq (.w4 85502841128554186 49048515877997574 119136751410419762 86203539192617198) (.w4 115338995284116822 115902018261027426 48626711525396002 299713089443399010))) (.seq (.seq (.w4 391367885080695158 224548932897680509 86206511299364842 333202087547045206) (.w4 369085542873368306 41736174310501394 14004464829273358 297171637056503810)) (.seq (.w4 260865690286104298 29767398383362374 129658851451142582 130682869324120814) (.seq (.w4 117594725331968290 127298202840532266 280326388785553734 245235079941923537) (.w4 256354453911444478 71547952632378 145452535777664798 29766449121008934)))))) (.seq (.seq (.seq (.seq (.w4 391322006195211966 57638085410623010 232297393171533006 224550298419007174) (.w4 48485548705384426 48064483325578654 157283289713673554 232334523239181334)) (.seq (.w4 412021673756263497 132789808154739754 117730265644733966 116325502188327282) (.w4 119136214548549894 48626629801744622 47922581596603746 157840677619961546))) (.seq (.seq (.w4 157283289445241218 188348007581298038 74210716222538 37519114232204338) (.w4 127303021807206838 132794601445600370 401605042514235666 133214095384978554)) (.seq (.w4 119141372845695306 157841905776662766 71296146007592350 62560620434097830) (.w4 86208362419651942 157285406833444182 169771685615578486 263962267149736554)))) (.seq (.seq (.seq (.w4 14004533331166234 27796506501251078 47358626563428938 37835696572662422) (.w4 37791900489952481 116753980894809402 299704546747551430 280467126497120630)) (.seq (.w4 278740433638985249 404417133647441130 11471014021366214 47360920160898154) (.w4 133211582641409734 409480522274901694 16683678071696619 125890265312862318))) (.seq (.seq (.w4 372748557346868342 27241729977428894 62559473623434582 23303317919696230) (.w4 131660386383236410 392916379340439686 289576283622678781 120835136159950626)) (.seq (.w4 18366927643541826 369085542873368306 131660631260857666 63122329091774922) (.seq (.w4 299705281192856890 392915997452611038 132930399870717289 185286094055997762) (.w4 15282006887826198 47922581569340090 232291242494068034 128565622113504378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119135849584724226 369085542873368230 299705281463389598 404240070632615286) (.w4 119141102271924266 130683315783937258 413138640255134938 48627235393701386)) (.seq (.w4 133074384206103906 157278822750298438 369085525692975506 35372641287875602) (.w4 286901343622988586 15129630082141402 190067015504141571 915422890237774))) (.seq (.seq (.w4 114778055399771642 293374843159649538 117587616885179230 25272208298148166) (.w4 119138301848784582 409487840899173738 19214624142502930 27104614494711298)) (.seq (.w4 120831107359900438 189369074586814206 322081730053211746 48065595351433934) (.w4 48485548705383762 114916220177819898 299704499505529158 404663438443883894)))) (.seq (.seq (.seq (.w4 97468684411415890 122656254085630642 48485548717573642 299704499518506306) (.w4 157278822750294226 369085525692975506 261326445840370958 120826975670182501)) (.seq (.w4 174163107854226446 396959232161678658 11333054348504438 369647578242024202) (.w4 73545978675924582 408212969864234894 81135920218317478 232433741019024558))) (.seq (.seq (.w4 359236074765616562 157145751875555006 122657538015301894 72974215271493086) (.w4 48064482985968998 49048515844572498 131663981292103930 409484868649163210)) (.seq (.w4 205555559984114706 74773239628414 12881322058653386 24560953171707054) (.seq (.w4 130686987878990898 115338432642887134 116751773335102718 119138301848784026) (.w4 396962582260031814 24006953801785035 120827057537090414 183879531121938114)))))) (.seq (.seq (.seq (.seq (.w4 114070270867344270 62560246687014602 93524121947802630 97754531856582246) (.w4 400894371280654026 48626462616391070 232291242816111970 277370901662732662)) (.seq (.w4 20759254368984361 200062396410957062 120826468816853322 184440466711316622) (.w4 261854567674218238 53138973994059822 119134634190900770 157699918750878426))) (.seq (.seq (.w4 62560878101071370 55803893794409478 47369428428195166 328558755531656902) (.w4 404560078666140258 299704547023981982 277370519512879478 27796210148508169)) (.seq (.w4 393572968164688346 114349920223039046 112097875547855566 288021157679009382) (.w4 233699553777361214 390618464504586834 132796791868163538 47922581640388298)))) (.seq (.seq (.seq (.w4 48485548707874470 369085534283171378 232291242596304194 57634855594697850) (.w4 157277886677853438 396962582498320710 298441942495043275 35545168968751994)) (.seq (.w4 290526314294083982 414405458027415066 164741835109239974 130683710797316886) (.w4 299700943185191874 11473642250635378 56235223626657142 113930838776420410))) (.seq (.seq (.w4 15553384745867478 228778616731541714 42010851114289710 184440466678025286) (.w4 73679066746524410 290556429556979138 116753980916040006 54399856202026202)) (.seq (.w4 100419004806137882 48485548747065074 48345030267569746 48064483143779674) (.seq (.w4 131663981292094802 94937690436082122 115345635304605046 404560078666140258) (.w4 413144043346398622 396962582371831054 299421263598490363 8064980557142))))))))
def a9 : List (Nat × Nat) := [(1650,512568838602107140561598791710),(268,2810215142507108393886500298185699803980488721),(1992,321800740825926825311519985501370257095268455969988667),(2944,1337036905024550885179884249113),(2874,5111749114508123228351256764989470),(1970,5111679788957568580796067428810782),(2084,155351653743887864589312017),(2064,735047965838713206913430397997120204693521),(1214,5111763969788594652914555554480158),(1877,123940043199029574499325239156510379746467240943485322661969075405445973393424)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 369085542873374037 264282315336256826 393441172974669305 24003805684244378) (.w4 129696963642330694 63127895588800222 359236074765616562 57640464873754302)) (.seq (.w4 333206030423493218 115760645107952874 54397215035035038 48485548707874470) (.w4 55803876614015378 131671183953036638 409484868649163210 328528829520358422))) (.seq (.seq (.w4 317156519353191094 86203191279160270 117456697628886358 378206495735089418) (.w4 129693282800436990 177125437201908306 46936710539182406 378279680813502154)) (.seq (.w4 229055796406190869 327711165472506510 53135898779913830 15553646507920890) (.w4 111546002352046510 157136753852092098 153339461563781422 59885976741021022)))) (.seq (.seq (.seq (.w4 86203191279159322 81418924128273750 130675516108898630 294356509286925622) (.w4 94937509865524538 48909053945513334 115761396830111082 396962582260031814)) (.seq (.w4 20766086521924630 72630070349306 113505246364511358 115339171454848314) (.w4 400797296800507134 20762737556917753 11475510740326966 294356509240525506))) (.seq (.seq (.w4 157283289477746378 369898710441330150 71848375500998398 15555334523660722) (.w4 350516904662733738 400753882939197486 57636698130419394 328561921078397538)) (.seq (.w4 132788773229634814 130678823398606134 317155510182159526 398922895492710726) (.seq (.w4 217939089684376810 86204608625052186 72974296871405442 48063353409439086) (.w4 49048485763548518 115767847769146706 157277886448079234 396962582498320710)))))) (.seq (.seq (.seq (.seq (.w4 242291926934858774 59604957164015986 72834362579689250 48347345236723206) (.w4 50043470802126226 68471466088410286 52850326451851526 133210895377434030)) (.seq (.w4 396962582260031814 157276074198736675 132933569406479507 128567000919512350) (.w4 288725845802026342 157277886448084026 396962582204582506 277190714829088587))) (.seq (.seq (.w4 153756859364344174 29062838980519754 215557972623998 27796506791968770) (.w4 111394183765103178 309977880831395246 280431697064822082 232291289986043522)) (.seq (.w4 299704542729014686 401500984242278774 396951698735049997 87621497113980175) (.w4 119136210565664978 116754131247508626 280423510783758726 122659810214219394)))) (.seq (.seq (.seq (.w4 409488330525446518 186551596715846674 54963716676718150 209208091176411426) (.w4 59745664419955034 48074563346300930 113647774943085918 115336276583190050)) (.seq (.w4 398219190837128294 131671952766211398 115759996735783758 57352087915269214) (.w4 47226242885291422 409480522274901694 399882422583897110 63122324894451774))) (.seq (.seq (.w4 102810562050894866 327294987277634178 280530847482974582 74768940597310) (.w4 409479121862337194 280567757213174135 49478170613874762 106192771403194982)) (.seq (.w4 128575697974265582 125901694378118758 157277830525297254 59715455064681490) (.seq (.w4 393298279283493834 393577898896985670 120830707996757498 27522483398836366) (.w4 24564539423918454 399909591392256434 119136210469326370 405820600018217926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51159689901448994 288867682840675934 299704542729017802 280467126497120630) (.w4 157136324320109845 49190382937246630 50033708313412950 68471466087746226)) (.seq (.w4 111398521802001642 203721437151210514 77045394638050 318850780802910326) (.w4 375283339739333990 100277635923774670 347133660087518958 153761905858251986))) (.seq (.seq (.w4 288732666328974686 80855957068912398 157699888371674166 133071283156223274) (.w4 280423034371123042 299704224564315742 232299832675993054 396962582260552054)) (.seq (.w4 67914490647840847 413983206936218042 322084813870662062 111398538849755346) (.w4 309982231689364958 46514498242285942 61831576861486098 84374025009695058)))) (.seq (.seq (.seq (.w4 334464142212270690 89581079983369178 413982957745810562 405818830570324674) (.w4 57352087774630278 232296040072547742 157283289493876190 409487836586249486)) (.seq (.w4 119141677825305871 48068799438457234 50034644615761566 153335583146454190) (.w4 57352087774628958 409480522274901694 36667124947856402 248331300386450974))) (.seq (.seq (.w4 15411547501956318 80857572228800526 227643795922955318 57352087774630278) (.w4 46517328615640706 157277886526721726 398264022010110278 375278344555267737)) (.seq (.w4 62418568636995674 48345506996487730 207664364176871654 157698823230002990) (.seq (.w4 57352087774630262 208831362480932610 222724916023854297 409480169932393978) (.w4 256918542286494855 144192989262982050 39759682940636522 70714595148122)))))) (.seq (.seq (.seq (.seq (.w4 15278386392537458 42011559870268458 122656356850273990 299704499417722334) (.w4 406914697103354898 243550108708311454 131669380045020362 63126611233281838)) (.seq (.w4 132793214420323642 133075853005630734 52850326491040986 130678501055333806) (.w4 157286751329918994 280467126497124678 779573104417157 192177149874733058))) (.seq (.seq (.w4 209918599020612818 15129630131293122 97745512225899862 81420221538707974) (.w4 116746438989522786 299705281452641950 100252662062722422 109711501760072650)) (.seq (.w4 20900146357276154 409487836468285814 75788638641625119 62987394106590894) (.seq (.w4 113930920478575978 164734057008005774 70478291735894 111824887371727174) (.w4 288726494409860962 127297807836186030 288867683097184138 402451103763858742))))) (.seq (.seq (.seq (.w4 122654471350061322 409487836604207478 400892210951919647 133214662121301578) (.w4 401598440986717454 288731772903035266 127300517960549806 52859208707147658)) (.seq (.w4 299704224592496222 217275994225578358 241439119373569605 79158603088662) (.w4 55806050083997442 15270767002846962 131661404312639814 393863870888216222))) (.seq (.seq (.w4 93813087682233686 288867682830193026 288726494409729890 67909723076363694) (.w4 57352139639827506 217232365692324106 299713089545510690 406849008799781238)) (.seq (.w4 243265798878205401 163888811660614518 42440352407818286 415391436655103482) (.seq (.w4 34552232554596402 82512793240474 131664943425716542 29766449473990078) (.w4 111397254747986246 81425448248350370 164631420214642094 0))))))))
def a10 : List (Nat × Nat) := [(2253,9335178515017020711050),(1650,62569438152787346852528158),(605,132060479321203934196317022611906604353618905451651881869469007888),(1993,46952680457386690196474295794224553453550634663946),(2201,2274948266719474336822817912275119380494385176),(1825,156341615770514287149840380312531765658467405392780166271538241541),(1992,76169964506589895429046302),(2883,190836766452121318674795617740875260894215634476720170),(1543,5132046379392246323339052561580060),(2890,77076658871300867310075934),(1169,17363413828376414573130246015227131231449001783128643405527889003552165319729861736753122798140096529)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 288867682750632517 127301123438878706 409480522274901694 370320540642782226) (.w4 157278956097442210 158832956832786719 157283852060656982 397982546702567170)) (.seq (.w4 93521880031372617 129693519180405454 157277886318838326 76468318600113170) (.w4 54959825371858294 23014502871669454 324755811363390222 370362844695956986))) (.seq (.seq (.w4 324048069096964886 54256004773642674 397795986280220038 164596128380167754) (.w4 406805775301812210 67909723131678398 354740987857931414 117447919045910542)) (.seq (.w4 51159827338043170 232293446059623902 157708963857763742 409487836472086902) (.w4 37799214864701899 328554615168896434 339110712774955182 396954885811277230)))) (.seq (.seq (.seq (.w4 113367519371370275 78045364771948654 22729321378945242 221309711282537118) (.w4 361913965687145318 216950594556733502 328977398825555502 71286486455357610)) (.seq (.w4 76070092117576486 369085525692975934 150247295511235050 122372528216018190) (.w4 157283289484699046 409487840989752798 122512445622232251 43988872765187258))) (.seq (.seq (.w4 318840782050755722 280420865073808098 150106570924428718 116746331774323946) (.w4 157284492345544086 396962204537790790 40892274459714747 293511787914003246)) (.seq (.w4 216959407675082038 24559153437674930 113376607566236794 111541097478950298) (.seq (.w4 335035660666742230 121952768243868858 115339171717914950 116324115014683050) (.w4 88315705343806138 49048515871312678 111678171357980070 48485548732519814)))))) (.seq (.seq (.seq (.seq (.w4 409480307553413370 224380837574683666 193867490392869446 150247295503636506) (.w4 150106570898082402 48627518875834826 396962582457288034 11197471626270747)) (.seq (.w4 278422778881969286 330851146994620718 382461900680397973 14004464792181878) (.w4 352908359837220866 29767420027804918 162035706497794486 273675378453317682))) (.seq (.seq (.w4 77899890082514502 382457567032315222 122375002295575614 335172236558011430) (.w4 115760348807760614 116322388278448514 55102031757904254 48064641907623298)) (.seq (.w4 49048515877995858 359517652978306442 150106570924428570 369085542873368602) (.seq (.w4 299705281218552954 38607486101171218 117598015277171986 104221037884572714) (.w4 382457859143304822 121949504203334966 359514822503372930 150106570924428570))))) (.seq (.seq (.seq (.w4 232291809714048234 48485548723865626 299704233150589178 396962693984883062) (.w4 78732431437174 25263661591495318 412338152730592298 396532926623191377)) (.seq (.w4 14004267044511986 45564227893920462 231021620115346261 156859182992792318) (.w4 350793393313356790 45528579656320074 37511254387535302 346147591486505678))) (.seq (.seq (.w4 383587384099809938 52427444068094786 115335812980870250 116324115014683050) (.w4 54402128232785018 48485548732516814 157283289484437754 409487841004820506)) (.seq (.w4 117739494649342994 122522775047572914 118012118474369002 92405605378362762) (.seq (.w4 335170089069651106 157286751392697766 150106570898083022 232291809714048234) (.w4 48627497404402638 48204065163642210 409487836527274234 384013208594720055))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115339171612273326 150106570898082402 91976533823785658 409486985966716262) (.w4 15139108264717330 134056454248399586 383837219346653510 46806186386467446)) (.seq (.w4 115346979862816682 278415537669344490 296750571212319558 24840516947614642) (.w4 130968956878127766 383627705371004642 181240230534521073 155167820542712545))) (.seq (.seq (.w4 257626894137236450 299706011223131210 257667653383685426 36100108528063181) (.w4 232572382661119658 62983447052226038 61716839721404238 71989426817664734)) (.seq (.w4 299705281197052294 221321594344025106 43982614848541762 257619974687753006) (.w4 132225067292103710 383581452923898946 116323054130496978 62561204518586346)))) (.seq (.seq (.seq (.w4 47922581611809430 339812162475853658 154187988153342182 159115642784387374) (.w4 88315722519087558 51583113510325466 103803975949289062 150247295506127474)) (.seq (.w4 150106571129165902 369085542873368230 409488330462664730 389749203163229206) (.w4 71711224435786 118994987389096990 390339076934405426 117314766191666346))) (.seq (.seq (.w4 218927533557094630 59886608258508086 87049686428222822 328553146289162850) (.w4 413144043543667846 232291809547850102 364129693177818486 89300799048199770)) (.seq (.w4 120122566787769655 19070558998701698 121818202861413090 228633845984726274) (.seq (.w4 105201622629155246 336998203009207706 56930330818454710 48907778388067714) (.w4 61433779875677526 91131125064337074 50034949596056090 327154241348898198)))))) (.seq (.seq (.seq (.seq (.w4 418345038255564682 68481529271093970 150101348283649242 307442656176181422) (.w4 89300893555165614 157283289682087346 417545062198095222 270682023704076149)) (.seq (.w4 283380591548891174 283422235807124574 171215051054322481 258793175344940258) (.w4 23577268258147725 121816192574751150 115762423444210086 30047563286905570))) (.seq (.seq (.w4 71711080907734 46515022062756710 283422231409921454 178675263285042501) (.w4 122515426406630038 285070468083556494 43985690202672410 30048508212610154)) (.seq (.w4 25967348946239490 46515915353034134 48347048944797586 98032970095854950) (.seq (.w4 94648845097045234 364161770899186826 417507764636296678 413144043307732402) (.w4 52850326483964294 96901323554497058 232293849829673450 417545057903258998))))) (.seq (.seq (.seq (.w4 379405198252911133 89310677685306974 217096958247897794 397102937496295882) (.w4 64814735249550939 21181501064816502 171215042437775874 253399194267489182)) (.seq (.w4 492591963767610 39055840577126406 31888854456009806 25547614424338502) (.w4 409487836604206482 121813418034627667 396952549130310870 23574038273627351))) (.seq (.seq (.w4 12596703314775438 25545041981014038 204284130216184946 416516039214309418) (.w4 117308418237989302 337002390735619470 85500251163395826 90988270178469866)) (.seq (.w4 111398307057830422 116322195144246750 98167260813526938 82684183156428182) (.seq (.w4 122523870050059582 217100325508421958 299704233221495242 396962694171529590) (.w4 11875 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1650,7637870868257422557214),(1992,2810221961614502971694730846129923743400820753),(2350,1277592810338141165635386998788),(2717,1427420574925851316531037611358392785742192670),(2929,190077058360975389997549077011093421320142085459140638),(323,5731637271820467192075672078149661970039054383),(2538,41875550140763777413626096050965438481),(372,1597480518869262687705646104398067034111169395724646081930230916956177),(2725,1557204060231752958361360649536846699927061668184919228433),(1287,85408050778171210311670386104201707582),(1830,190078520007570288445375205413309095014853130206969873),(1542,7637668194729318793246),(2381,9408924958915279708299),(2013,96801907352540574962543191432458573755198157282384111010088317979394589294609),(2695,4766881302483960314107905545691146),(2966,8892262976068554178590),(2968,77598451132756559044738137947826913310)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 96171639972769377 163328773713889910 417789183528602502 413144043314809574) (.w4 111398302762340738 68472337956537822 396957174839711770 112804586635308643)) (.seq (.w4 121949504346728178 48344506286413954 249046279578255362 111397241813011042) (.w4 232289885549037022 46798803387092202 122512892103044706 417504384307632454))) (.seq (.seq (.w4 396962693929181510 45670493183126550 337984813120826814 121950526195958198) (.w4 170654154244819482 227643795914433994 150241849548803290 232293849598730786)) (.seq (.w4 417780662368931050 417502559111155110 340420918579375582 188241594174348277) (.w4 122512754574175238 38634092077062226 327148013273678238 357543612789097814)))) (.seq (.seq (.seq (.w4 307167168564367906 111398302723278450 122936857096947166 89442262358756586) (.w4 397102937496292634 38636914063878067 37506543178286102 122515705504268722)) (.seq (.w4 89023236742258854 122373421576553882 117448206796129638 118019295739716658) (.w4 417782822671558090 157699888421078938 307442656176181418 122941285124082094))) (.seq (.seq (.w4 413147638234030406 227057504143092758 188662363489240382 227643357827771198) (.w4 123360160246598762 389538679749288262 174307109873716613 27802510970525910)) (.seq (.w4 24559402920902658 122515743901286834 118011113798574126 87188486911241022) (.seq (.w4 93523581126643110 88314434267057546 326302755162621682 68191047729221806) (.w4 417789239363183070 413141522270462498 396962582392672630 196827215762009110)))))) (.seq (.seq (.seq (.seq (.w4 209215384054076566 117445436210217942 334181636638581606 89443997571681542) (.w4 25977905834036414 122383132556461362 68191034789661598 94655270579799398)) (.seq (.w4 326303386531596898 115760336215286886 150242086009905478 307442656262294622) (.w4 232293849598726518 396962204537794138 119844918567415395 311358228785212066))) (.seq (.seq (.w4 299707411577241682 397097044758441438 215824890839281014 235953896199491138) (.w4 383861587641832618 274371614272718130 413144043248757398 96618375543852126)) (.seq (.w4 22877441802445334 116323054137442326 52472395361627154 24850094681697093) (.w4 119419386080199998 43992183978134858 218920743223885826 238204798366067454)))) (.seq (.seq (.seq (.w4 71004285610435634 336434467089222202 50737357097993566 370072728324084134) (.w4 372472146300183010 116321623980577314 150101344226582854 157283525642357854)) (.seq (.w4 57363267741616558 396962582315740770 223851433440422934 70581365972002) (.w4 24559402707649302 131945288731656622 299704572530994762 38469243711204830))) (.seq (.seq (.w4 181913157320770578 15410757158377774 132226750856769022 416941756389985918) (.w4 227646926146085190 299713205389430502 69882271873993934 396952012384178874)) (.seq (.w4 213015614041921043 112807924121799982 414260799147284722 47781126782651722) (.seq (.w4 118856440421225718 299713205404896578 342769552658869850 92537752706811486) (.w4 52857425988488342 198794509284874318 48626462287399374 157841678371981954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 87199623993435238 232292024358609442 192144711426452498 121105070461887214) (.w4 409479718959779370 227655598488849963 127622863817868594 382458894339482809)) (.seq (.w4 37507006941822978 118432024550776434 127582177584549174 117451930473663622) (.w4 117598010909461694 238201779081775714 91974643829643342 94647444880819878))) (.seq (.seq (.w4 342769672720680850 372471768379106362 87199615445698142 150243893855592994) (.w4 115761383945214410 396962582498320710 149678065367493654 131487768784866742)) (.seq (.w4 403991081468494898 79731912748897834 96338373562927910 119987863665058062) (.w4 132649921202819554 48485548700279110 300169992626448634 45821097009291961)))) (.seq (.seq (.seq (.w4 40885621451988630 73897091990550 134909125561625002 154461547420255402) (.w4 131523303991741682 230745161837774914 115766743976315130 55804323339372522)) (.seq (.w4 157421780635288926 333340261003634094 128150569240562934 158123484101676370) (.w4 48626427922551194 132654237841425762 409484881497104710 291228090821585942))) (.seq (.seq (.w4 27803704866443342 126593952950976846 113790238929396078 80443962286082354) (.w4 322081756029198694 48063916098652378 49189773032097106 339397539382756722)) (.seq (.w4 15129630348479694 158545606178049362 369085542873368074 300129735640023758) (.seq (.w4 299704529738731066 301858842486713366 20907521072628481 134900745940434970) (.w4 109714061364366718 195283390576796230 135040104801831806 11470567033479554)))))) (.seq (.seq (.seq (.seq (.w4 119987868055572150 299986872109174330 100419442845091338 48063916050285926) (.w4 49048515844572498 158123406658447610 339398625938575522 132654168886545846)) (.seq (.w4 158165866875920710 344462108844560893 343478922107882218 93673019926579502) (.w4 62560422812518798 369085542873369606 63271673923047586 382420447062984954))) (.seq (.seq (.w4 398785803603116470 382458035241682830 80857700753018626 29770022808913670) (.w4 85501556890610678 369085542873369686 339393029596059930 115343457818840502)) (.seq (.w4 134765291356628226 396957175134491022 271275551590165878 132649908282397338) (.seq (.w4 299713089545506230 369085542873368074 133599110271413622 403997489558127666) (.w4 108299930512984782 159951104119220558 48345970945370370 319413554668832090))))) (.seq (.seq (.seq (.w4 369085542873368602 149683465296350882 305446064670583826 126034382930389198) (.w4 74100815312522606 214845390324172542 80433229152855198 48626711394453482)) (.seq (.w4 49048515855189346 372041038719027738 48204065163651330 15133964005484794) (.w4 329865606952717986 298438587849318061 27100082025595678 360080937753052014))) (.seq (.seq (.w4 406523926743031398 11471679546270754 322081820259058998 149678341116854990) (.w4 360124544906240326 296043598190684449 150244542502340666 370538741087405498)) (.seq (.w4 214556609635092425 154751818547799742 59323413634814258 92827362298631506) (.seq (.w4 130825324583389450 117587603916006558 131801007898699342 319413481845500174) (.w4 84233613776979946 321358798 0 0))))))))
def a12 : List (Nat × Nat) := [(1412,626188018489815817707414229819191425376396),(1650,932332540550299678),(877,927827290380369948),(350,5172524540983005129786037512519744),(942,7526987730287061483550),(2558,208999770583806155062235025276406421031032271471362338653053771793),(2451,759789351189255882702769415608226447405673765585986795248870818555450388232107288272190716937312771794603637376007770944634825703441)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62560508715542093 65092769889191270 77618745654707542 51584870110528886) (.w4 111827288523476406 369369049495440058 48345970941825290 397102937693554010)) (.seq (.w4 369799971230690678 48626427938281406 396954666832561506 278740433476430095) (.w4 47780864786112254 38605776704176974 46807788756336642 321941087014158774))) (.seq (.seq (.w4 333624742693506694 133349678862241442 370918531897960014 123501829801978114) (.w4 48626629801746758 48204065163642210 369085551463565850 396962582217691294)) (.seq (.w4 191337020192761423 22448623888434150 211125794308294 27937252864622594) (.w4 37793043019924246 413138429700538798 23293499858429930 781882949741942)))) (.seq (.seq (.seq (.w4 409484868529103358 55382046611382783 15555454687979718 381900518576559094) (.w4 333058601341882066 83670685521226190 47358875908247078 380208352900353750)) (.seq (.w4 68611752638351974 47922581567638534 86635277876791454 116042953309095262) (.w4 49048515871319098 133351727312343214 59890482239580138 123508409628689766))) (.seq (.seq (.w4 413145426433215694 132652171897540766 311639587900042258 406529965617777926) (.w4 261423962691544098 130824547405210562 48626896122349222 47922581567636834)) (.seq (.w4 92536472838940922 133351727312342454 46944269678094314 131810482605982126) (.seq (.w4 409487836464488774 29062465502225051 27796515091185682 120967288230183682) (.w4 311665622864830434 77626549579743950 48345971148916154 116039818024256858)))))) (.seq (.seq (.seq (.seq (.w4 49048515871319098 131802090227044526 59894330661345358 123508409628689766) (.w4 409487836464488774 30899882656440987 306600692159421078 109708564028001790)) (.seq (.w4 322081820475728914 48485548705385690 51581751963355686 48204065163651406) (.w4 46938909462178042 115345343325349954 24849312966975042 273780666649881974))) (.seq (.seq (.w4 69178585385076478 15555338956116998 309704154044115010 380211836102707246) (.w4 131811629462915778 115337195701868622 111826463864464442 53271366338807786)) (.seq (.w4 49611646170105190 94928898376796034 149685582463305078 132646657020334250) (.w4 299713089545506230 345065633652354066 80856210593224893 408322497176996538)))) (.seq (.seq (.seq (.w4 11334867555131198 120967799217914450 286756710705073874 345451390267234682) (.w4 48064590384401102 108300561799251282 49190649180783974 372041124712744306)) (.seq (.w4 159951104119213374 48345970945370370 131804740554917210 396962204295831878) (.w4 188241173362026075 276765663413215474 14004267030349030 70375187087434))) (.seq (.seq (.w4 409476570651886366 128709945808821947 219763312547399038 229191345637625198) (.w4 123497857106647282 47781126879522270 299710306313109938 45670162367098230)) (.seq (.w4 113364392903119890 213010262558182766 348965936088942694 81419783163551594) (.seq (.w4 133349236434079446 257483257205827162 403998606249632702 79729614728269530) (.w4 48485548750474190 51581751963354706 345021592746666318 116328680643300790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159953032622312122 149679002871729350 48345971018763962 396962204500165978) (.w4 39195829989125494 111680434899191070 251569542637886362 396673814584298686)) (.seq (.w4 180777305974178890 396951230539173134 66923271316417558 150805297621436110) (.w4 180363447390373526 396669068460894778 70161707532223794 319548459690435518))) (.seq (.seq (.w4 333620683960027198 71285008923298998 48626629786012030 47922581567636834) (.w4 369085551463565850 119276947722014890 396959232154079390 99406033826032662)) (.seq (.w4 301540254378822726 161080689143517974 116744484701808314 150099660308940602) (.w4 396953034449293486 36804032475342523 37510129393664002 133464218233668018)))) (.seq (.seq (.seq (.w4 314478765996581462 75648699946046214 296041665640595998 112945796621733374) (.w4 70300903110805302 166287048496187346 80433229292308374 117452428489592454)) (.seq (.w4 37507006742602750 96055163610923726 102529246742252290 183734717388755118) (.w4 131802090541223630 370918531897959690 345443753721662138 119279705386979774))) (.seq (.seq (.w4 48345971148924494 54398430219535706 48063331934865386 413138666244605266) (.w4 299704529598745818 409487840989747658 133489853663056999 23302239950414502)) (.seq (.w4 130827502057622706 52295618557321594 68048820014880586 131802090387479070) (.seq (.w4 159951666973320458 96627558243045822 54397214793207018 101262609339188582) (.w4 150097993812085602 86635277876793518 63132027123991902 132649650793942334)))))) (.seq (.seq (.seq (.seq (.w4 299713089545506230 246055587602312566 35536763628887958 169237682298355718) (.w4 24569448480842314 196690464835174834 63122672727566942 240172602072565350)) (.seq (.w4 48485548705385790 130818920777722106 393398224557780342 15696119161882062) (.w4 133498447837866022 110409317900821158 47362234366758618 174025896643339418))) (.seq (.seq (.w4 80433950766468822 273950415306951854 335451323424512682 369373855696627022) (.w4 372050079690721026 149678899588433338 102530157302976186 100417879506357054)) (.seq (.w4 48344987310689366 48204073717663094 369085542872712562 413141986025606362) (.w4 101307921580368198 324611358394092909 73820890962133082 206682826663333022)))) (.seq (.seq (.seq (.w4 212163913430800470 55100545662785470 71425797967128918 159812299406902614) (.w4 371486738811913582 82693129335416110 51160007680271226 299713089444185694)) (.seq (.w4 150241849591794782 87470438657363050 232294107305544510 322969470034979858) (.w4 116328680293732053 396962582323595962 190915031096665391 81419783163552238))) (.seq (.seq (.w4 97322921756527882 100700109553904658 337739471718786430 52708742815754661) (.w4 337703595792600614 257342060223735194 51162159684325026 299713089444185694)) (.seq (.w4 87470438654348382 232294107305544510 38607112439016466 299713055330861058) (.seq (.w4 37507968751045902 314769001983738294 314797246543892654 237500299204563541) (.w4 70766041701286 130825101224646458 321938149235960598 314938714087163310))))))))
def a13 : List (Nat × Nat) := [(2627,5172596343016883831341524874035338),(1983,34156065550753348700348433),(1980,23021282447418231759871829369893227384186410876945),(2175,53337869788814857822898483562465951776),(1829,694247147389112544927572098112559806390417),(1966,240216612356332381485283249505618433748338334851383312),(2478,222168829287862416776424613554246916048509010864039310449246871680),(2303,2676326281621275855776460238324847686124576815),(719,716148213564424222),(2406,5172640919437505889875935903326347),(2294,581892270621741582985558474769),(2757,3529453741961434691105595479941137),(2236,319899656684962818526791734281324152848523),(2237,29220867001666679796806197756859439111926786139075769052497527943596013169954960030441480)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116322946667062005 319548536820008710 397099969642436874 70976489935940982) (.w4 213852853741358078 299704250345399030 314947811144177930 48063533851682809)) (.seq (.w4 57352088042283490 189479641269472350 126031050327524206 189547358688054946) (.w4 48907963077306361 238341111997203814 406523651937339450 322507807924618670))) (.seq (.seq (.w4 133633077768031450 131801119577285570 409487836535136582 305480161081729999) (.w4 77620571318977098 49190013542008914 60026375163938158 155452207510660046)) (.seq (.w4 111677046266728198 371481486146349802 203860002129521006 46943805924249770) (.w4 130825324583389450 288169832159314638 131801007943257454 373213131323285830)))) (.seq (.seq (.seq (.w4 325036637686533893 116324162060361298 3876144936616262 202601009835343882) (.w4 293510731469360902 302659376810231866 115059333098964650 92826293143284078)) (.seq (.w4 130825324583389450 150100300218172846 68472338018274410 11476988076034486) (.w4 321937466345331858 396959232332336802 108018450185956726 74105402522929122))) (.seq (.seq (.w4 20618628424470122 233179330409732362 314762801036599109 128711547826931454) (.w4 27800681234629110 415668174006321254 25262841011702954 123498896278627262)) (.seq (.w4 257338847561324810 299710091564746038 153521529760197654 319415023537817621) (.seq (.w4 131808511335400922 68471457707795190 413138665954280878 225534915422134598) (.w4 87516029961968074 204424090297370353 241406216760534074 328701567411357342)))))) (.seq (.seq (.seq (.seq (.w4 396954670923588658 89862378900196203 92541579497244330 396962582161197490) (.w4 377250430664477107 86624265725093074 120965690257509382 102810202020185438)) (.seq (.w4 87337642725024550 377672462400687322 63271385959960750 57356696525146362) (.w4 225541576936850254 409487836604206518 115334374240458483 48065260636018490))) (.seq (.seq (.w4 206536342288410054 51164384317475526 63264913557097566 202179226774471502) (.w4 225541576936851038 397099969649249718 18337366461197686 16677763901751298)) (.seq (.w4 25548975903277390 205133661869510218 11193782250180094 416516670668483046) (.seq (.w4 47220766884436014 93944182642116762 133641422897088158 92817840346957150) (.w4 328702379410269426 377670611303467462 202179226835428342 149537573699257950))))) (.seq (.seq (.seq (.w4 386677741841615354 204426023129387146 63264024390471854 115760666632982698) (.w4 225541576936850254 232296371048091062 90471517217426538 48063753048237181)) (.seq (.w4 90428451403007646 57352087917891722 133773506165412234 299713089444185862) (.w4 101267505696672182 206720682598930890 151228905970935589 59609213490894934))) (.seq (.seq (.w4 368241105308288994 157984137901843870 63263968551442098 413138665954280878) (.w4 87475231837850430 396959232255397594 260583475365129590 23296128118621358)) (.seq (.w4 117730244168713266 379647988464422614 299704563959272590 225534782283120966) (.seq (.w4 396962582262776238 194298223949156535 150520270713456314 150099931143541198) (.w4 257342579964062190 48064908421697158 108300690644608126 409482605359334758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 27797047835404607 133631398654706030 24559153437679942 282955029138280911) (.w4 160372852998083222 83532297222292002 57352088087233934 133775567699119198)) (.seq (.w4 225539678527360246 396962204435549550 75654755137990006 92828779739291498) (.w4 60593525622376714 157982712016349986 50457582984440126 71003744410471362))) (.seq (.seq (.w4 328702379160175974 377673630637557166 257341454667288750 130817417536805130) (.w4 409487836694913350 299708987759831359 187252695086698947 117447918772627070)) (.seq (.w4 93672113699885506 123508482739211470 133773652143844830 206677024126339778) (.w4 232291216912616254 371524281463021894 371480489684706961 413138665954280878)))) (.seq (.seq (.seq (.w4 87475231792237662 409484868719021786 45674831129062418 147428173548815126) (.w4 133631690485072534 15138426243711302 328662862576419514 88035926875638782)) (.seq (.w4 114777063279766054 15130029763007830 113366119331210174 111817495840762174) (.w4 116742096755165622 206677024126339778 62983717773445950 232296371048091062))) (.seq (.seq (.w4 287150998626577782 48627102486170182 311946921493998034 126037535720017514) (.w4 70300636838961374 71003881854535634 133631711938807106 320259929720955838)) (.seq (.w4 371478681500453178 57352087784066414 203861651734072758 133775567640799726) (.seq (.w4 131808511282708806 225534915597506290 409487840989747658 180778697535170879) (.w4 23296527543243922 133635126467822642 24559153437679942 396952918633517507)))))) (.seq (.seq (.seq (.seq (.w4 159952658824206187 328662102264975062 49189219010811082 109007620795729566) (.w4 396953043100567818 67908391813027019 225639933007170654 70303450216990806)) (.seq (.w4 71003882097550130 368245876766478730 68189767759373726 83678261713899142) (.w4 116744704021697738 133777289963969682 413138665954280878 150241849496248646))) (.seq (.seq (.w4 396952755444717834 59854925537684502 133640220456060262 239046178091108786) (.w4 388096197656642634 29767406898708918 80863439085047502 51167223257827078)) (.seq (.w4 117589584082437726 412056678109351066 146586072066369401 322079174483446938) (.seq (.w4 409484868516774626 59605558616692731 55146025108702750 20621888256289169) (.w4 374479386202803566 48354754069210101 239468339064414454 70478291735894))))) (.seq (.seq (.seq (.w4 336014273323673466 94374796317369402 92822964248970582 322080699310606602) (.w4 11477958692372910 51158869822344866 150246415067186782 409479186365094154)) (.seq (.w4 87330748308106258 323909410414855598 323954627852044038 307728705296738429) (.w4 111687813517485182 340232880246687062 133631424198018718 97046506410153754))) (.seq (.seq (.w4 120973756217102538 15415576463606078 133355008684393778 115758515057658134) (.w4 150240668400944558 130817576442075402 413137566581730750 409478812877920714)) (.seq (.w4 293517525214145554 62987394372275302 17666482753310062 3589654381658882) (.seq (.w4 15141965184172074 11477958692373198 130817576635535010 123498896278629822) (.w4 101264022617402846 412046851070826762 0 0))))))))
def a14 : List (Nat × Nat) := [(621,71031771316114620135227409),(1452,38884584395480554140030824522116587550),(730,21559758634580831088716983189880647685275311505436),(620,344234790780527081658274667244601444850492283815026768),(1498,124528694396133997106380939),(1330,5172640919437468991859446959521931),(594,42373888959584708953005823547000586379),(1468,60452157612853782970089489),(2927,272254641317377212646374474800199796768785)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 397103319985624817 18516000607546386 238342422015577814 96900009321372210) (.w4 257339929950226402 114351749806620998 202180004433432226 412012886316352986)) (.seq (.w4 57352087806875378 111402868550864310 409482811423394622 62243824990891026) (.w4 82691527489686526 57362082189609022 396952012247469150 54679390025722379))) (.seq (.seq (.w4 96907697223043142 205240380244431022 150811778880046650 53974645790410482) (.w4 48063336248575478 328702379467547842 328739702440005802 128707935922230285)) (.seq (.w4 238627779604844246 123499970028308938 396962582127778058 19069931977214411) (.w4 133634207322418686 115336272553122290 15272098520040122 378658234960121550)))) (.seq (.seq (.seq (.w4 126033846121866174 63123622182592986 68471612074296750 225535465189220838) (.w4 302772103931440146 48063671274112954 380633842421016190 131801407361059430)) (.seq (.w4 68191305419532810 325600248854815678 68478819067168514 87471989046059494) (.w4 115759674448873054 225540971607035318 380672218206116298 179233647741311977))) (.seq (.seq (.w4 34552232518419718 91690475918656302 133640443632365054 370776454380063962) (.w4 25972949426573526 133772127334108806 326556357211398470 152917219047710386)) (.seq (.w4 150241849751447902 71427099422557954 106610479278261642 55663512788863818) (.seq (.w4 218918982100125418 91657191258008594 238064168242317014 84805316869167178) (.w4 297457716407896434 334183066906733090 53976329470674890 91832952846357114)))))) (.seq (.seq (.seq (.seq (.w4 74945854389029798 71425939701041542 48907778339308894 60026374937577122) (.w4 114492414304917582 68189063354977498 377671122623074458 52004428543364814)) (.seq (.w4 370777802978561230 305332070628397270 396956968870415678 246893630222707734) (.w4 23303090377138902 313821910902571746 160901220664151101 106613803631577798))) (.seq (.seq (.w4 110982210525008122 344884544621446830 160233653021642454 133774523906458930) (.w4 151648163783059754 321946941143852158 68189385493646982 119276608655918850)) (.seq (.w4 115763466997270966 232290993417684398 396953176414301662 194860227961924982) (.w4 206539318976122238 56931150991142462 332775258134742686 51161609937298658)))) (.seq (.seq (.seq (.w4 149819624146273886 111822817447973030 232290993439573766 396952609478618590) (.w4 15417138679491958 409487840724190030 96338154799273787 73776995569398)) (.seq (.w4 87893420010580310 135180881167977678 203861651402720686 116326416950431902) (.w4 123499076713908122 396959232423827914 204988164439780726 206536376923532054))) (.seq (.seq (.w4 71285365447270238 332361253249549670 149676069112712410 68472338014867834) (.w4 299704250361775878 317058491229080730 274513696024632305 211898693125398)) (.seq (.w4 202315978806202010 110131789882265338 60033637889545966 48908903669369046) (.seq (.w4 71709871383184726 344744885190985710 116748616460215846 57352088004529370) (.w4 68477457623093406 34554641911711494 249034987833197590 397102937731173610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 245236394333081983 155311491577618830 209211827852352138 134757053500163114) (.w4 71491914109310 82692948930010022 413141986025604526 101266844235538758)) (.seq (.w4 116326417075343518 82730573105933686 215269788955904029 386723547660355034) (.w4 152209060443133677 87897435919811986 52708704452551318 115758514837065274))) (.seq (.seq (.w4 232290993417684398 149677718611635678 101262712583295138 375947540517563410) (.w4 37792029646595582 135181327850475262 96338373562929310 293335081517919606)) (.seq (.w4 117164901801205022 20625350223528726 322081863442435598 284084841553011014) (.w4 15141170723881286 409480290190951118 19214645694147602 300264279887250178)))) (.seq (.seq (.seq (.w4 131531868128870402 90847532718827050 149957544089429222 25262840879456138) (.w4 396962582252949174 129277916579538151 114211948592824906 774921775284994)) (.seq (.w4 284088762917921306 25262841231638854 397102937489215158 259312942551641462) (.w4 409479207811617762 59891168479390738 396952858587235686 56366848050767443))) (.seq (.seq (.w4 129274751121950374 164734057007219190 115343745474036518 62987939837715506) (.w4 97320744453868926 123498896278618542 149819860422828358 116328203664560294)) (.seq (.w4 389634676427523994 409487836464484022 104507779559231891 48344794149492994) (.seq (.w4 100136911298046430 73679053793987362 52718501230351758 389634676564233786) (.w4 51160166595759798 299713089545506230 396956968730692414 45681956210847094)))))) (.seq (.seq (.seq (.seq (.w4 201046910297642810 115340593071070726 135040087593912702 152353337048378434) (.w4 152495242770974106 51160007660738286 299713089444185694 48627235420049930)) (.seq (.w4 232289748131580546 396962582323597470 360925792394839795 238905998176791926) (.w4 285917315180468026 191337840582922286 318840782048658658 135185729900840106))) (.seq (.seq (.w4 202314050200995570 115479758639665718 63273666702937854 123498896278621402) (.w4 111402868550867402 115343041192990370 50456217223369226 48627828124747994)) (.seq (.w4 225534348690524802 278697343346879862 299711452981825634 80443957103406454) (.seq (.w4 409487836464483994 249035980214414699 215553677656702 27945920187793410) (.w4 278735623055409942 135050103422255766 123498896356879558 284082019990973918))))) (.seq (.seq (.seq (.w4 100418631191825614 82693361227597158 15132370590040390 149681407768334006) (.w4 262241433861953802 314205975542301550 299704190176133890 409479585816319650)) (.seq (.w4 23996349777743231 241442288892186366 51161940453426942 111402868281116254) (.w4 396962582236957902 24007722742613599 378379800637411070 241577649066543162))) (.seq (.seq (.w4 15141587336495822 158404881809345690 99152625061273482 48063916093277542) (.w4 95070799818328698 101272513499309234 232289155241682922 149676842310503630)) (.seq (.w4 396962582392674570 129267947963978251 231728138190531898 23292812750168274) (.seq (.w4 345303553178930842 73681081064171998 128143555518344394 132504695689253386) (.w4 50456822771812102 48627428665657370 82693361227598478 82725547739383214))))))))
def a15 : List (Nat × Nat) := [(2690,347122079783709034847977761630903112794128),(2313,72846414631333798119325712),(2335,1434583462865511242471071720077485535414373883875709665296),(442,23112626426349747954720363741334256455246819737737),(2229,18819063829400904027721180362046020018571007451183),(718,10385230095025972644066405570314368),(1602,900807343158706206),(2747,631420452249735077861505884299),(2452,635686678259043611240437587509297795923996),(2564,345748155015774144792569130346767052243006),(2906,8965456456501169888754580108984378),(587,1250666783207325858403465962946468647488890740043080146954)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111402868550863149 225540494620298046 284125923237244278 119989070684163765) (.w4 123504028856295306 409488330525448650 634389434575890 260301687773664558)) (.seq (.w4 70796126526058 260867704575042746 409476192772890950 234821760250454307) (.w4 16678584339070990 165578331736579302 22448554991231218 165616629836480910))) (.seq (.seq (.w4 182047753004715449 43279288296346874 169518813906013638 22729540517167734) (.w4 260300906086334474 165577657233511474 47230035333023994 299707570411864734)) (.seq (.w4 39062595641125906 41306454980232178 36099786423731338 182047753086239846) (.w4 123924411632391258 112801438478702502 112382344156881186 266629969949431166)))) (.seq (.seq (.seq (.w4 125197689037194558 336433436328012566 114776268772412890 88316079129302310) (.w4 85499851770104490 116322482666014062 48769059521890886 369094103003891042)) (.seq (.w4 51584874499608962 413139696806333906 113508278593591754 204116236990884882) (.w4 96064255812112574 148832498916198054 345160165557995034 326028053388665174))) (.seq (.seq (.w4 51584874499608962 116322194933222582 396953081735874458 60027612146475815) (.w4 316590743364111238 303363098576620890 73820620246025534 96625556534272434)) (.seq (.w4 80858272084723610 124484969567292802 232292024316136930 11235929032958278) (.seq (.w4 396951660101968937 124765224776403651 59893042022386370 327857937093559654) (.w4 157842326724608318 80857099527590062 232299832553442690 409487836681937222)))))) (.seq (.seq (.seq (.seq (.w4 135322503396753727 252134653166033858 37515798564379866 123638791949331222) (.w4 303503861893107162 51583839336473018 121670026246032850 125197689046248926)) (.seq (.w4 299707570442666302 303547692346977302 59896512355967389 94649768452752690) (.w4 303510399068474050 157848786249387494 80857099527590062 232299832553442690))) (.seq (.seq (.w4 383205492996514118 49053540940449777 396954671127536762 52996935373068223) (.w4 123780861033121674 124483882631113354 232299832553442690 383205492996514118)) (.seq (.w4 359516609273073113 115337028230645094 369094103003891042 121669132928618666) (.seq (.w4 124494001776831966 409482811492471158 93390525921602578 37791806251010954) (.w4 125046703949680090 121671379216304870 15130897064078814 96619835903254822))))) (.seq (.seq (.seq (.w4 232296370809802194 163572497324256630 123637885967728986 335590802670685322) (.w4 334047062294595822 104648607017412850 48063345047833038 90567350557017446)) (.seq (.w4 157706305332906518 150109139320770950 68469249875054766 25265967694939618) (.w4 124766757775017270 383166923831191522 157281232188411346 364065194580189510))) (.seq (.seq (.w4 48916106549464521 329124707693170146 124774892446095694 68469138459263694) (.w4 121669132935564506 15130897134595550 157277942492504358 396962582329893190)) (.seq (.w4 299707428678435143 344183789858167242 96898110887757870 383166923869857762) (.seq (.w4 121671357629795546 299707570680959350 339787175753756022 396954671089781434) (.w4 80855952938280379 325992479533376954 402727278673070606 51584870211326338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 96626656018236874 312203225036565878 235639587546538962 106893380461594174) (.w4 98174549596903102 48909225838449030 90847532734024218 74945476405431138)) (.seq (.w4 326021172812253342 91174822184292522 82392516465817 259880141128277170) (.w4 125187140539985350 113930782953638430 322641532087245338 174307152673450358))) (.seq (.seq (.w4 292523580556519926 124204357549362658 312512577411558090 50457084756166486) (.w4 48626269003646474 326021164260854298 150241849548935554 87190273586038202)) (.seq (.w4 339812755243861450 402724130431503514 124485914358260006 312554891601711478) (.w4 396951849076464201 96059587380550219 48627046707570378 326027928834608574)))) (.seq (.seq (.seq (.w4 402724130461784650 68471736862843174 89443254579301594 121677928930281902) (.w4 383161417788370398 396959232185539018 15276873619189110 298578023988011130)) (.seq (.w4 414266717636329474 289853794449164202 48628579701164494 124203721955280778) (.w4 96908259887614534 312517598334493754 89449044129547722 150238843281673502))) (.seq (.seq (.w4 157278960158838146 396957175134495046 149678121370496374 299707570680958442) (.w4 253688412201397622 28641421064739254 23721991286620382 32158698649364242)) (.seq (.w4 411170819383955074 10488355338913858 48485548748638186 151513052461602866) (.seq (.w4 153338289001140446 1901418573924754 396962582203275722 391606121494326294) (.w4 288591185738534062 71217146700170 1900722758557506 281593026313394634)))))) (.seq (.seq (.seq (.seq (.w4 47362230305230533 351918107836613942 48485548748638898 90988283063634570) (.w4 122659371903944046 157138042307027270 48064483087290630 351961388341200210)) (.seq (.w4 308436756341919361 3596942768672454 132786728663195898 232287544507311890) (.w4 48626385026355998 151513052461598050 86206511386399090 409486985966191958))) (.seq (.seq (.w4 334045772952218642 403577295981844154 104641254006392810 151510557016524134) (.w4 157278822750294238 369085525692975506 397102937418435250 284230741656904255)) (.seq (.w4 408494625258678610 72977200328027394 48345030249743718 157278822750291290) (.seq (.w4 98447335585679762 396962582182168462 338267408883818383 24711466231999818) (.w4 64536812219084098 301674291942854302 116744686564480310 84233613787597954))))) (.seq (.seq (.seq (.w4 64671940447898574 49189773050710942 48767032300995954 48626385082587186) (.w4 151930742326101346 86206511386399090 68057839216166230 295452586305858578)) (.seq (.w4 288305201174482950 286339673815842818 204709237497072814 493463893380330) (.w4 133068276683971694 232296370777560650 28968852554198390 254811311023918721))) (.seq (.seq (.w4 493463933489434 133068276683971694 79729962770568778 409479272439418270) (.w4 263117252661193746 29772105680617926 351917974717664958 157138029388045898)) (.seq (.w4 299704014206078186 232287544652008578 47922581596604038 48626385026355998) (.seq (.w4 351961770555671906 117730235735019205 163752132979005262 34560118055701694) (.w4 195527470 0 0 0))))))))
def a16 : List (Nat × Nat) := [(2120,3033075590349523883809646118845862855305330705),(2249,347127064753811277373306367891567730057244),(688,1085496166949953693),(1519,7637875390553982738570),(2414,932357833344819338),(2158,8670902072479250096273),(2861,8892389103253648023697),(2292,436950475733968355660786146190843890237481),(1682,71032472513125181769760907),(1650,6510198814),(2000,182604493037524382026455875807805926872268915150659601),(2500,581894387902268005750558801937),(1491,64162225842801533919945815219954362882134017403872552394735632111450445556253436487516164)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 391039113546110797 74383780800692938 111820734403382518 232287282620465450) (.w4 209957262590676126 35396683169344073 778117404754746 4159892788019202)) (.seq (.w4 359522978654781542 113651927914316622 10488406775374142 217935065276422602) (.w4 172193779483871634 48485548697914474 299705281192863994 328556359127600334))) (.seq (.seq (.w4 209957262590682898 403577003748437133 48485548736319862 73686243630196986) (.w4 105489311679884306 366557623971154478 5993590476964542 273528155636960406)) (.seq (.w4 195983156792331906 112663892107662114 58760708215871946 48485548736318246) (.w4 299705281192863994 114218640242839762 328556363255459170 268426835296595318)))) (.seq (.seq (.seq (.w4 303085643947381718 133067477806023998 131669053679799938 172337106820474858) (.w4 209913849060592814 115339064102292702 122663460977714298 157283289477747486)) (.seq (.w4 51868853312228458 409486985966716262 204714025238506514 59885976950084738) (.w4 369085542873368198 151930742353497214 272726186680453370 286901408086163557))) (.seq (.seq (.w4 1900276172005702 23584628814092746 266213078979511206 30892018492975086) (.w4 327709820872491570 331935274137357926 125901728812440990 158833274592887206)) (.seq (.w4 117589515245784254 10489759835163866 76071917526911358 49048515852700298) (.seq (.w4 1903463075220714 80857181106801910 106331809252576966 74388084198807602) (.w4 120827121654237874 151512249395513114 48626595591949442 157136839679214946)))))) (.seq (.seq (.seq (.seq (.w4 47922581596606726 157283289418246394 310932335623744886 211500349748615034) (.w4 183604352228073385 299704014399547182 232287282522295402 361917490813054326)) (.seq (.w4 216950383919046034 40896285709896470 211458078404707286 263394274674279594) (.w4 114915709126115626 133070269613539382 217935245707521446 96337080923393122))) (.seq (.seq (.w4 63968875808621278 112664983215347886 48485548704340426 153338288998911082) (.w4 369085525692975506 409480522274899394 45677785965898770 125894732081725542)) (.seq (.w4 47080755165205778 130675546309723434 1903084986240106 106331809252576966) (.w4 299707132254684518 96337080923393122 86206511386399090 51873028055303510)))) (.seq (.seq (.seq (.w4 396962582329887874 81981384608226623 396953580062968874 41870375636600459) (.w4 363602712406300555 132927766982371370 128566743093939430 394706693651631294)) (.seq (.w4 36804100933882462 274649210676249558 71283857931177178 114915709137390374) (.w4 133070269613539382 217935245707521446 33005026332183650 263392007024870134))) (.seq (.seq (.w4 157136345723117126 47922581596606726 85500457323138178 299711745049560422) (.w4 396962582329889142 58902704106581014 411168633375628606 232290662930909250)) (.seq (.w4 48628047148812670 151927701577991522 86206511386399090 96346074375587158) (.seq (.w4 133040150342610294 184730359585777534 151930759496540486 19915197868256630) (.w4 69745538100298382 111253016862594606 286893475395734718 112250553080284606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130683101118924582 58759729001073882 217933480379746094 153338289035218046) (.w4 369085525692975506 299705281201242542 125856473942666614 232151888084271646)) (.seq (.w4 281968290317930054 68338472458594174 3589654269331694 25133575238123554) (.w4 263394227413000026 10488381282912946 48485548748638186 157138042214225970))) (.seq (.seq (.w4 48064483087290630 232287282856265042 286866225114983798 277608099542532198) (.w4 130683100935954402 10488355338920262 48485548704335526 151930742353504506)) (.seq (.w4 277652376576655414 387109231563053865 299701922662522810 29773067640441962) (.w4 277578268154724790 286897430979749474 263394261786362294 151507456053289286)))) (.seq (.seq (.seq (.w4 157278822750293186 369085525692975506 199749719834700818 210055556923852650) (.w4 70585195808102322 80866003254848934 96056580718266346 48485548747066150)) (.seq (.w4 157138042307024946 48064483087290630 68049580293162322 396952334411304182) (.w4 281417069116238870 132927174116316162 301678007045131846 100418373387093334))) (.seq (.seq (.w4 409479740356887910 33713488878611474 275502865768455674 44122330032053582) (.w4 28077131074568206 299701312554730266 24699749285563522 397103319623599426)) (.seq (.w4 180222942006379271 132930481223042150 15555334554322738 111536037987812102) (.seq (.w4 47358876025561470 71283857934847686 116321013787200294 153338289001140434) (.w4 98447335585679762 73679015167854478 157278161300685502 397102937731178822)))))) (.seq (.seq (.seq (.seq (.w4 27796356390628591 319264970166570566 159115453822735918 133220481800670254) (.w4 81422463318820822 130675512081583370 71290626705263746 48628047153006618)) (.seq (.w4 151929668574840162 48064483083620722 96336887739647314 127309374158735406) (.w4 299705281126931774 404737950757760374 341503580724473093 131672270609788162))) (.seq (.seq (.w4 71287070571310286 100419588917233690 66220104315110758 51868415261476214) (.w4 153338289035612378 369085525692975506 157283289615240738 248589906069761398)) (.seq (.w4 299708442385781810 10485851312037818 17780459538422218 39625159983300610) (.seq (.w4 132926697355543002 128568765942268574 210615689346877282 361074376568802810) (.w4 71290626705269062 217935129647056230 29767441268279698 409479169125058598))))) (.seq (.seq (.seq (.w4 249987003096574998 210508581587327278 111825166741740481 111677235039343219) (.w4 48627029367785770 114916791472686434 48064483083620722 127299298106213714)) (.seq (.w4 215305669388607814 252975843654308625 228772285823785718 334041435820331890) (.w4 10488381204270794 48627995624413642 157138029389350242 47922581596606726))) (.seq (.seq (.w4 47221415338904302 409480522274901702 65657995256900626 127300547902244874) (.w4 23577451702365558 71285691974227942 73398588078362310 72976272601843598)) (.seq (.w4 232292024201577830 396962204537790790 294634904931833699 28641421254138886) (.seq (.w4 361069583370616934 129698793425535106 70023049070451706 125890467361524974) (.w4 133068736467638110 210510325364359466 0 0))))))))
def a17 : List (Nat × Nat) := [(368,62569438139276547970416657),(1937,4787230562662679479192615704952970),(1502,5731637264177385921521285812148772106789978126),(1506,7707939609857746856435092808278107),(2038,309519165886895820973969629201),(1871,581894387902186918416002441233),(2143,10684762792285410796745716434832725171572742132925959065726410647566516256),(2867,596758130965326508677942329361),(2875,309519165886895822073481265169),(1180,61147084234341885931800361991300849676),(182,4794984200396763519089761065488811484521021471),(1495,1382037695008804460764352021289129895481573115175874205784900969349072245757756210235479856722687783480405078557369442316)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67625842816259933 153338289001139434 98447335585679762 127299298070562702) (.w4 111543605800930946 274761186208722294 132938177785699422 109846616855481446)) (.seq (.w4 195699542986001682 117448378496128438 111538147100006238 273389355298522906) (.w4 10489755498253954 59885272366520778 217933514748922830 151930742353497214))) (.seq (.seq (.w4 86206391130852546 127300062591649110 115759996900416830 369085542873369094) (.w4 299712797395059534 409477305140580726 366838677065149458 172486258183971990)) (.seq (.w4 111539529745239546 71286976227248086 49190039324526974 153338289002448242) (.w4 68048038100928914 213430640991603894 369085542873368602 397103319971596562)))) (.seq (.seq (.seq (.w4 125899199140759511 226800620720431426 255941961157781690 154043222064043926) (.w4 47226148340042990 81708533832421062 222298344127010642 157840587221698598)) (.seq (.w4 85500199793131818 48628047148812314 49190039310894434 116321117024093554) (.w4 153338289001140446 369085525692975506 263394094318291694 299712797395059534))) (.seq (.seq (.w4 409487840989745526 15981734629645631 403568800405851806 409480522274901226) (.w4 115767633341099215 232288231710073158 190777835932724598 260997674334625434)) (.seq (.w4 113515614484107362 130683809620624102 48626896116842794 336012336248587618) (.seq (.w4 369085560053762698 115902014222699726 133209040274007162 409482811359830342) (.w4 242851523718580127 299704014400461610 115337805543312514 409479203657155498)))))) (.seq (.seq (.seq (.seq (.w4 251710052590725331 41736630588473346 26680974782825518 68618658939732022) (.w4 117730974319707050 74392001479124242 299704014138579070 232287544652008578)) (.seq (.w4 369085542873369382 333199523455241342 116754062715456734 220653315988991350) (.w4 288583373110582497 232287282783125934 133068006101160210 408323506505982278))) (.seq (.seq (.w4 408390506559505510 115757591381223525 363924456938479942 407224560597806301) (.w4 81145274649871214 109286716684832326 86208362713386698 47361727551571286)) (.seq (.w4 130675468971344574 396962582392671902 218359356526340199 125901204704404578) (.w4 306175241503968422 203298804813992034 290556429576115650 111819922398446230)))) (.seq (.seq (.seq (.w4 48627866902266154 76070676234044770 217933497560139858 369085525692975506) (.w4 153765874470684098 403574774567997718 131663981292096758 409484868649162878)) (.seq (.w4 67775289449098258 67812403635095598 128566008503668073 238480406416141826) (.w4 391039113568659326 67768985455100618 133068740566255854 217934322364383530))) (.seq (.seq (.w4 369085525692975506 403574774603384258 299705281284083358 267720175737449846) (.w4 260997674658766086 24700436733956194 117308684545363218 317163833880682802)) (.seq (.w4 131662207535876362 112669505669109886 48628047290892586 48064483143779682) (.seq (.w4 112524421909775698 153765874470684098 396962582489408634 298434314604681343) (.w4 47218335945130282 266491886889639323 78605943871839630 120834569420737702))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125901123046151222 350510118665257410 266631056555451666 48627411523538138) (.w4 48063916051334498 49190649448564050 115902018551088498 359517932020900986)) (.seq (.w4 51874080587975886 132786728692817850 10489742787549310 397102937731176906) (.w4 183312582489048451 15837638418566650 93388551641568570 144611654159895282))) (.seq (.seq (.w4 111684394684190410 10062732732604390 190769689120145526 256498850823737690) (.w4 42151996867681266 157699793869672546 108300213924204934 115898818502527830)) (.seq (.w4 115759996900418682 369085542873369094 249327432238039886 333199523530868030) (.w4 299707213937585358 409482811223118198 74803557342127 185708667438178558)))) (.seq (.seq (.seq (.w4 15418715941314966 130683891304431670 133068736467639214 232287544609672322) (.w4 132796791879828302 403574916301396094 396962582392672630 115757729072192431)) (.seq (.w4 362054654812204406 33012087259999046 267729783590951370 260997674658766086) (.w4 33003738098765922 117308684545363218 317163833880682802 131662388047318282))) (.seq (.seq (.w4 115904054145525738 333206030389809426 217933583518477518 48626269057124754) (.w4 115767847769146706 232287544652013894 295444756568812918 384999178550445330)) (.seq (.w4 232290662930907810 3278919075302494 1477853315399718 259452602767445182) (.seq (.w4 184728147675909162 86344281055891666 48626294825101638 71285717641266518) (.w4 344745099918247906 111820751379433538 153339714927001898 116745489702389658)))))) (.seq (.seq (.seq (.seq (.w4 25825387186031282 409484868649160322 310364532357278742 221875835233051242) (.w4 299704542452584066 232287544553836918 318667494414429558 48064075265158310)) (.seq (.w4 191061661030876510 51162893969459450 396952334412352178 295479750679893303) (.w4 42292588312203314 232290662930908070 334010522050178422 100137371032952050))) (.seq (.seq (.w4 48626337774902870 72693139721094486 132930515835488278 51160755097114686) (.w4 73683924297517746 130675511920496122 127302888758125162 409487836471561926)) (.seq (.w4 21888259640690071 402441014867723606 50317575615226526 22870707509464570) (.seq (.w4 307168937807387238 131669380044886834 86346334143452470 111397284798335698) (.w4 221876393503819674 10489003882385026 51870910738274762 86390130055261202))))) (.seq (.seq (.seq (.w4 72702258266186593 157279617239024982 396953090311128494 264804981515070486) (.w4 318735525281602670 145878536292603757 1618603556150098 1665784119757918)) (.seq (.w4 34981080726969065 201465763973235562 328836648550075630 285771355197605482) (.w4 227643796188237470 122654282402696894 10488355380861090 116324213616482762))) (.seq (.seq (.w4 157278131162515902 86390130055127366 254953701875192917 259459182783299586) (.w4 299700539458789438 111394042112445570 409476446288150698 183601809703739455)) (.seq (.w4 166003370164813826 272260251234281750 48063641381702430 402159595688625502) (.seq (.w4 23723129571449998 112664102775226538 116322933808628010 32302846439393178) (.w4 114915099191348894 51864442756211842 270502630 0))))))))
def a18 : List (Nat × Nat) := [(2901,31904068356788832102054185279659876384),(2221,23202765913204837690869736055066558579308128108572),(2769,345748155015774146606326844193079441211409),(368,7637870856712550465553),(1576,2819571885340482255871879007174685),(741,23021338347657966719959141743400995759791943155729),(1357,41875570509833717951476759016676499595),(1228,2810068140358181362814321388647174235584987146),(2264,87731644179748044397349581149337542682),(11,10668894116746120222679885852934161),(613,5111749114508123349942949145853969),(2063,472488722161247089437063133349407053541736393613982972602981780080874853031804945)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132787240020414153 299704542424663358 409480535027159302 104360731610164242) (.w4 132794683033064758 86343894406467230 299704542392555978 292349584103641462)) (.seq (.w4 109566636592401354 396952531959360682 41870216966998695 33012233181135022) (.w4 131662847500689154 316739770033184578 112663892424337122 232287544609673602))) (.seq (.seq (.w4 87758970246335582 86351264631164074 396962582260024770 404410639604166127) (.w4 81710385065166866 115619912109984494 163197416505412766 29778689954352798)) (.seq (.w4 115769209352296774 87751913500904554 111397272040056730 51864399690400658) (.w4 409480522274901702 95916649927388178 47359605917159070 288867129060951338)))) (.seq (.seq (.seq (.w4 111819372727437718 133068878151745834 396962582260031814 32866728476314007) (.w4 384999178710877358 122652903659870370 409482811318280518 171207874224368319)) (.seq (.w4 31882317727859934 191157985486374066 10066232971300054 307168418116347694) (.w4 63973595968505010 34552176562210018 48061854717116518 149397385904987342))) (.seq (.seq (.w4 288732915349654650 112663342495638614 51161510947261546 48346387497028854) (.w4 80856322091854382 51870910715734718 1904773045092650 397103319818240734)) (.seq (.w4 63974896240143378 42301865302754646 51160712083344590 299704542702799098) (.seq (.w4 157281232090367426 135285202774338578 275494924328839254 34552176562210018) (.w4 42021189364285442 115759296568165290 384990833326099586 10486525857042118)))))) (.seq (.seq (.seq (.seq (.w4 25827599112147318 396962582483376586 31885169669999071 120827555585660054) (.w4 70441065120468206 28641133331809506 72544441401490 94372403759744342)) (.seq (.w4 114915588912515714 157847081405850682 133073516716425514 112522257049002310) (.w4 147424986559219118 149299405098003830 37658176888838913 149259066519389098))) (.seq (.seq (.w4 88880227208855918 115760048065151710 379922325229866114 384989866935126082) (.w4 10486525857042118 409480539322128842 16120306203601938 73871293350350)) (.seq (.w4 149394607269944518 398080051105039066 67908829950716902 72834362614291598) (.seq (.w4 80865281369376594 112663892145670210 86345861604512130 299704542702799998) (.w4 157281232090367426 396962582483373302 220047695470561759 132929892882388090))))) (.seq (.seq (.seq (.w4 354729674938191014 157278161287713158 112391031781698934 156011429541120258) (.w4 319685752544892190 215506435244858 27796506791968770 407931568154544786)) (.seq (.w4 100278593860601862 48345339510065494 67908086638126726 24708901875293326) (.w4 112663071822914154 112522257006268806 133071283475645870 157281232090374470))) (.seq (.seq (.w4 88923404845516226 97185611810670545 57782988954077154 80861536176122930) (.w4 227083955521784990 88879776410054206 111827683486139822 133068878151745834)) (.seq (.w4 299705281200327062 88923404845526038 264520239190580265 7811804670534346) (.seq (.w4 1900744460926978 5981663335096646 326274246579520162 48064736437146746) (.w4 94542630515967326 243405531211046725 125897601119879170 327293840472476794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48346387509875834 122654282397591110 127297116223513290 97744455641017510) (.w4 133212050793893570 46515185201907002 157841081150410002 133068878151745834)) (.seq (.w4 397093458503475526 292349661401394550 74383256628038698 306007408294562022) (.w4 73888475579558 279294553094554358 232296370771136202 379894959059962974))) (.seq (.seq (.w4 74382208851971018 309983789618277394 127306350418136734 157840531419637474) (.w4 133074384093252714 112523103091499334 157275726015307794 274898633752128886)) (.seq (.w4 257771595716953362 361210346653418454 177825881832099430 48345550270175046) (.w4 80157848747190830 131663805260172794 29778689954357678 115759717474572614)))) (.seq (.seq (.seq (.w4 232287544609673606 32160597081263198 133068878018191378 396962582260031814) (.w4 131661198232816487 46515185201909450 88884539421559654 299704014187202966)) (.seq (.w4 111820751450606722 409477305281610026 413569544616651794 401597397368507446) (.w4 206962320393343350 307163088091022522 9500087554342934 10494089017104502))) (.seq (.seq (.w4 5982140002274398 306005209282976202 33012087259595962 409482811218920166) (.w4 252845989709390363 415808911698502170 111394042287423658 232288021277648946)) (.seq (.w4 106480457001307354 328835321379620206 122656241090503466 88879789470198602) (.seq (.w4 80999104023693210 157705501942819990 51868853312229750 396953648661990666) (.w4 109013620073803126 415819618970832078 86344032017779842 157285235112742134)))))) (.seq (.seq (.seq (.seq (.w4 409478696743018822 413560436363794171 257095181199675766 1907362777997125) (.w4 407899833752038422 344737953115474262 242705683706218542 318559307041144934)) (.seq (.w4 51160561895149258 112662449122774430 86344031811211654 232298316406129342) (.w4 396959232185536130 72979883696696694 67908829621456486 127307067904695438))) (.seq (.seq (.w4 350938399870225614 157699793845035402 51868853312229766 299705281417121438) (.w4 127271094436048246 317301311224360206 282957357061837070 48064019177606082)) (.seq (.w4 378516457887967786 354731792336494918 51863325826552182 396962582193965322) (.seq (.w4 67918286121970710 72974958368726158 1477853194689266 318562824618058858) (.w4 51161403593403218 24705745237118366 157699794161962654 51868853312229766))))) (.seq (.seq (.seq (.w4 157278131194629386 363502244626768198 109154581722639677 187965986278125071) (.w4 299704014395478998 232288231804043562 404417081235451254 51170276916791810)) (.seq (.w4 362762775556984014 98458532644717286 112663892147374526 86346033403203970) (.w4 113652469079147342 416516481825052982 232287544609672894 396954885580464454))) (.seq (.seq (.w4 51158117131988342 362755005961148270 190777849884646238 34552176561165270) (.w4 70413844677422 133209039922471774 379922325204315302 127300526478929422)) (.seq (.w4 29778689954352798 115767676048972102 10488355380989058 117447016831719882) (.seq (.w4 299705281200327062 363501862374813046 157285488493796033 127274534704844042) (.w4 122657254787979382 282574314601911662 0 0))))))))
def a19 : List (Nat × Nat) := [(2735,33899370760715392245331609774369234976),(2226,2819574361220228614085271884111889),(671,1067181694008855762127841263728),(2077,90392676324578016436154170837396750368),(2163,345760784162392100985041419315195544985629),(297,347128061999383620702842664789892796645408),(613,9298091370429175939089),(631,77078356138415230262190219),(1565,2819569403717673914969674771308561),(2182,1277592507516363428922849992714),(2954,23097932889662804518100348036997947409),(1826,77078356138430623626395787),(1724,45199187889126141896829559607446962193),(774,42374031005777181325082747593120268305),(2577,23097932889660990797252971572999987217),(2582,62569438274379039233392657),(2947,42540427933788991242417954985489170571),(2007,277757742783195165935601393711424346207644876305265339377259479593847931837366180425870111252011844853777)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73115141781397341 411167821418399726 103522088815497438 132928827717266958) (.w4 133209465143365278 116321623718042762 51866581411631366 117736055288565378)) (.seq (.w4 409478357422385242 19923087583980562 125893606894666170 393158130310519486) (.w4 100137851947125582 48065810170841682 350932447252520886 97745512229175954))) (.seq (.seq (.w4 46937406336995010 354741095211401918 112663892129160330 51868853312229766) (.w4 299705281200327062 396962582452047122 98167544577694859 304029614509460150)) (.seq (.w4 72843923211485918 80995878708381022 287744742176132766 363458156657184446) (.w4 157277581637521026 51865164141887786 363501862386338198 112945676614181829)))) (.seq (.seq (.seq (.w4 71004212571866934 3451472515237206 75116833866074 15137898082144006) (.w4 401594481126605514 350228192949243426 157277581637520630 203865340735982698)) (.seq (.w4 363457022594713490 397102937731172758 415954184755907263 192180508549647906) (.w4 111825080739504566 29770778682130730 416205205285841938 147427022326006758))) (.seq (.seq (.w4 26539833767953698 116604967038550954 317579569414606538 48345549975137446) (.w4 125897532462672430 227089195381886110 10488355380997694 29768437924956050)) (.seq (.w4 132792767495479734 363459363582708414 409482811261651350 48069206719048722) (.seq (.w4 287741860482976634 131669187136261394 80575164997114182 51864399530764378) (.w4 396954885748498758 147852467875458422 24284980136574978 172477676897108726)))))) (.seq (.seq (.seq (.seq (.w4 33006928960105370 122656786297724074 71290626904626918 48627866753894054) (.w4 371057980869248354 199779804733836534 153334956044257778 133068878046365766)) (.seq (.w4 397103319748387142 76914765402582034 64811123247744894 128567382962801830) (.w4 180226781494313738 67626100492010134 113225940252297330 56975994988859038))) (.seq (.seq (.w4 127300981693420545 130676843348038438 110549621618574930 115760645429595806) (.w4 111114474063469002 199780427741334802 153338289035481314 132928020232735122)) (.seq (.w4 100419172296103958 74523233875985766 157283289418239290 253790974026263926) (.w4 243975623957224962 79484840248278 5982050026200838 408924822061387298)))) (.seq (.seq (.seq (.w4 273382895430992578 405961303226912386 151932215735561162 96337785190420690) (.w4 232290662759600390 48626595474641282 49048515871311202 217933488969943578)) (.seq (.w4 89580873819294098 116753070381664326 299702064259082490 199824163429093750) (.w4 267757527890072533 28640995888012054 278316069066704034 33003252740463646))) (.seq (.seq (.w4 409484868610496970 112668840101452791 243979694505826762 70607141536726) (.w4 133070651879530202 51302557579025398 299422564980425462 115902452376473122)) (.seq (.w4 333206030600178894 74531823875069486 232290757249796594 157283289418239290) (.seq (.w4 369085542873369382 295449270579441014 253123887130542138 30329214379958822) (.w4 68053285707689334 357684329077739042 119140866051866794 79730014240317766))))))) (.seq (.seq (.seq (.seq (.seq (.w4 409487836334591210 228355848969497622 294774907763106090 37514011978170370) (.w4 112669505669104374 232288231709803838 98451951769726326 130681726640915926)) (.seq (.w4 10210178916229066 74245877841993290 51865400365091970 58760128384665578) (.w4 151507456050136422 86206391130852546 47228690939577686 299706578282417862))) (.seq (.seq (.w4 272866919885508982 295488125711360893 299707583206981634 409476188590113070) (.w4 320107479816247767 112379732707843098 80444121393732218 63828138415296130)) (.seq (.w4 15273760598337278 119137722346570442 59885289546916166 152070406003557734) (.w4 153338289001140446 369085525692975506 397097912247977278 218327794147077138)))) (.seq (.seq (.seq (.w4 128567382860701206 51309532868183830 369647724248370590 72272688268381326) (.w4 112663355363236154 71285026103693702 151505403056424794 48064483083620722)) (.seq (.w4 310537592370038098 73537414498682326 131668684348132898 199780917145968202) (.w4 48627029215617350 409480522339517794 296716745493392402 303219096908398594))) (.seq (.seq (.w4 299707922505999266 409482811223246142 24002404631555094 291819184371991318) (.w4 320955585514112434 129692153516723370 72135459714830026 68056052676758254)) (.seq (.w4 287178729855452630 47225753259933998 157844182138949318 72974563161476410) (.seq (.w4 66218467932703066 199780917067711862 157136912697860422 48064483087290630) (.w4 396962582457288018 412721958764260374 34554491620361258 33003123804405762)))))) (.seq (.seq (.seq (.seq (.w4 232288021526020386 361489721478917587 215545298208099518 412716569448885222) (.w4 26114962380358614 5984923253932970 133213124535845154 122662997145097658)) (.seq (.w4 81000590184352818 112663892108187886 51865400295627210 106329399448766442) (.w4 48485548732516974 217933497560139610 152070406144462526 117448941014814938))) (.seq (.seq (.w4 272830171885669046 86206391130853586 157285406833444182 93989572185891142) (.w4 264093899324464153 20206573645660950 122656644678090922 317155415450389526)) (.seq (.w4 51864910786012518 94928915557190606 48909053945513334 199780917224998250) (.seq (.w4 96479055249870058 232291242495377710 151512232330595970 48064483083620722) (.w4 299705281422361938 283000019035565430 155727154035106821 15279906950676482))))) (.seq (.seq (.seq (.w4 83783893434174618 68049580016606022 324474164269614550 131660674386693834) (.w4 119141372841233006 48627372832654786 116325630955423074 272830171885669642)) (.seq (.w4 86206391130853586 157285406833444182 345769321093996870 117735690383593161) (.w4 151934444563539554 106336318728114546 49190649180783974 48767032300995954))) (.seq (.seq (.w4 47922581596608562 409481819222386938 298724807832218642 357692120155488258) (.w4 232287536194715818 348086787736546678 232296370939691066 193449272243300007)) (.seq (.w4 93382912115937666 192429235557042458 159247266349912934 24281140558894458) (.seq (.w4 93382843256740926 299705281192854418 397103319698835686 2051810284383250) (.w4 232296370939697446 339313478 0 0))))))))
def a20 : List (Nat × Nat) := [(338,633902378470226094380849528971),(368,932357279561924625),(404,222159185943034222095731748797992773004914354882868964022475292703),(1974,10425787448507227708643440903708701),(1419,8892263000810317422670),(2099,85405434292853909171817612667414372378),(1622,345768758049716242558434110732050339586077),(1653,2535581006945450565418760410718255),(2280,2576175538829649039662274883100701),(2305,2832521332555857345521564597093716107450630191),(1079,8670902071925802803278),(1814,21270183473946681755526822574931705868),(2473,85405048904786403241410969035438555142),(1374,10345271866739597075022923311833270),(1938,122138716040844835241584977537290632143982926646417608982406678353402256293900),(2588,5731479369503209930704583192211246915506118668)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193419612350261361 128566494148759982 288310131569527930 32158827561290958) (.w4 80159145897692574 104122671347469198 125901114439046965 165156243610340966)) (.seq (.w4 104081031536385514 9370160635905062 333903150973255682 111542252861458662) (.w4 91974557938557246 66220104332938246 333199523452618102 47222064066399454))) (.seq (.seq (.w4 74242519249391294 119141136627335458 48626977683473858 47922581596603746) (.w4 232296370809809146 66264291274861586 186833072497562713 247212912475970722)) (.seq (.w4 303078183348936946 23714449657110530 299280788077743746 10204449367461410) (.w4 115763436906813410 71285120658381258 48628107290805926 47922581596603746)))) (.seq (.seq (.seq (.w4 115900841527421178 132789881198814330 117590971425953326 409480359097338462) (.w4 246328631558220822 42151996613395494 144333838625870402 493481303015778)) (.seq (.w4 27937248284573702 10634826839425814 27984072032197066 113930954852208197) (.w4 131668525530682382 144335306486164854 281968406176015242 125890536006551790))) (.seq (.seq (.w4 122654286896105526 113515678566515122 48063331934866746 10627121676092754) (.w4 397097912517201566 125863637959781394 293793464768731834 130675511748665266)) (.seq (.w4 299704117210978114 196364834622221686 289570962267113794 132787261332592862) (.seq (.w4 133071313203563790 249430852088045894 207377799549879358 164453041520058134) (.w4 289567586578407678 246227634094542930 22448554992147226 10629732716446534)))))) (.seq (.seq (.seq (.seq (.w4 23299143189335586 409484868626615966 125896441585631871 27380513352125606) (.w4 128564380659942166 190352403055970562 23292906988045746 98593003773428414)) (.seq (.w4 299422891342366166 93382164767244590 71285120658381258 336012233109866522) (.w4 369085560053762698 328556363422567630 132789881198809310 409480522274903598))) (.seq (.seq (.w4 29630259207318546 231311633448501254 147564530032517306 37513509336718366) (.w4 80153884727247606 350366288767426874 115758849976634782 71285120658377858)) (.seq (.w4 86203191279158950 115345635303556438 133068736342992126 133209040084209342) (.w4 232292024435549518 350413280252603766 252981293972791473 112669505804509378)))) (.seq (.seq (.seq (.w4 25403440948905278 254216094195849674 243837557673108398 308992559559941962) (.w4 127306062738038682 131669057909228242 133077549598451430 71285120658381258)) (.seq (.w4 48064482985968998 199780917365769554 115338995385966918 328555203614287102) (.w4 397102937731174622 242570177511204175 5992074368320550 47780688960887742))) (.seq (.seq (.w4 409476188590113482 234544545756125935 34552176561165306 299708270700068866) (.w4 129662201514110326 39900334252958722 211116970550094 34833600074812998)) (.seq (.w4 144619732938720218 156153017454892026 180787072859574618 122653032503903034) (.seq (.w4 132930575909847754 18413540939080006 113930954852208197 172621867639308966) (.w4 147563817033859862 108863906962807894 175578643347475666 15277419984390386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117589755778499274 217944127672615202 106328634933578130 232298488127358310) (.w4 299704533876933966 282718544058854774 15699301942762833 23155274871016954)) (.seq (.w4 209491739317051314 127299302386764530 10207485892173666 397382372331296158) (.w4 119139100845480394 48628047142520258 49048515871311202 217933488969943578))) (.seq (.seq (.w4 369085525692975506 157283289555996350 115902018350556414 409485976745747578) (.w4 34518647158942742 115764321838891010 26670761318097222 271561476241856970)) (.seq (.w4 26670761492283658 179944137298254282 70607141536726 400333143705984550) (.w4 115760048088220714 48485548748644678 115902014222706938 409482811222860922)))) (.seq (.seq (.seq (.w4 35255042927340562 360926595565946146 186410327552625926 70607294110278) (.w4 130675554659933614 10215685058797882 224549134528482718 51865400217904990)) (.seq (.w4 48628047130331114 48064483143779682 115338424352572754 151936145388676350) (.w4 232288232013237514 199779641540812786 409487836604207478 46233340823250175))) (.seq (.seq (.w4 164318995842798802 34556050944495970 324048069111513902 113505928981586950) (.w4 25403440948912454 145989850413865418 267339386788578094 130674940495602602)) (.seq (.w4 73543977157856670 10626455914221090 33011722390277790 336014337683295946) (.seq (.w4 328556358960614622 71289634681721054 232298488127358310 157283289418239290) (.w4 99542686788824438 100282274793195386 340515828443318650 384991387336640742)))))) (.seq (.seq (.seq (.seq (.w4 133079748754082950 88887653542340346 132788554100968490 199778421694599558) (.w4 299702064259074110 109611815633752438 139262143471357809 39621857260933682)) (.seq (.w4 24281475241938818 76319162975850182 78041117059515758 139545143217296442) (.w4 138841808031911818 138560337349906742 138278875257835414 137856679972376486))) (.seq (.seq (.w4 137575213585207218 137434484834111418 137153022594584518 136871560502513614) (.w4 136590094115475418 136308632150020066 136027165636366318 31599957866254326)) (.seq (.w4 143204558498628854 135459856468610838 145878755476309058 125894079367680022) (.seq (.w4 163185386527588586 316739770220872654 13866939846305702 6130174861574570) (.w4 237498031461696422 13025817903304762 112663892066500874 119135840949833626))))) (.seq (.seq (.seq (.w4 80153433550423490 179937210543443586 199780264403347354 157283289493865362) (.w4 409487836694909314 239324522226552771 9781558236348434 111400179642604914)) (.seq (.w4 79839799196454014 153344400833447278 253683451630693394 70607311934310) (.w4 232290662782013378 199783635766283390 409480522274901702 101830335351263111))) (.seq (.seq (.w4 258326032969436198 8937288115883514 278597105987294478 13018645254052978) (.w4 117589609650913414 111400811208971258 299704439386736922 79552264020897142)) (.seq (.w4 128575655167329622 13018220057264818 139823495694716518 58345724255734978) (.seq (.w4 81982759133187194 32165287226837222 52148056388344266 109565717491025322) (.w4 76385990 0 0 0))))))))
def a21 : List (Nat × Nat) := [(2003,3310429839334956441045111786088027038779128224037116125216),(198,321787495811182930007783431543064996724263284625350672),(2096,2832537665943275459035971893768410283408474128),(1723,2141043061977194069141750792710263303546724381),(1801,21270224078384806831106197454754013213),(1929,10425787448507227767200682292404253),(2302,42207856961426993392729226724092944431),(1419,932357282313543758),(778,631411989473849844436185129038),(1503,3166895033964852131572153991392715686277275677),(2539,42373909301414527537809413131539153035),(582,31708181391494896712012937807465206733103056263597674892309651288511773281131527598768157)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 153338293468203289 199779542696266986 397103319971597030 392167006590109979) (.w4 53977772484659054 49752357922997930 328834617057810322 402440804363480434)) (.seq (.w4 68471290017548538 51018930961060102 119136549594666542 396954885811275202) (.w4 108025708614102390 157276224223388274 278417234181434386 71088167791598))) (.seq (.seq (.w4 392168548593503814 162069175830252734 94374735931704830 48063370594814330) (.w4 64117520506357086 108020010548398330 51018930961189146 119136549594666542)) (.seq (.w4 133070638980728258 396962582260031814 28792891839121691 214686104487142) (.w4 23573888144315774 77902123378091070 158827106880662410 223281672546622930)))) (.seq (.seq (.seq (.w4 54256906753608706 130678599831192966 120835204833941262 10203783700094994) (.w4 232291285498399878 51018930961191298 74242519172847150 157283289418239290)) (.seq (.w4 240980267698302326 335875541480180998 156011025598190182 259458946578719494) (.w4 29484789452833670 199780264333484358 232287407090633994 32871541891116406))) (.seq (.seq (.w4 306081349224440134 396952063811324009 185568114559715499 125896497313418430) (.w4 181763181442697386 306041410233241650 157136985745591490 76071243347994462)) (.seq (.w4 115766834156472290 117447025421651074 48344983006291810 51019605271063650) (.seq (.w4 299702064259077678 5984777105510774 34551424913185226 409478194150965250) (.w4 265085258359090194 157278766865523798 265126357688979846 122656708988315485)))))) (.seq (.seq (.seq (.seq (.w4 86204943803817950 335871482757449374 80997755340004718 157844182136064282) (.w4 51865400217900590 396962582260031814 212589875305417771 295478358950871262)) (.seq (.w4 5992529703935998 112669505585349282 397103319705655754 100281669036320947) (.w4 80160520185775494 64250351005011586 401886611844566430 132929291589331814))) (.seq (.seq (.w4 47218413082054334 199778421694599558 299702064259074110 396953429647888758) (.w4 5149125739654518 4573970638769658 129690495387895994 101827316010781038)) (.seq (.w4 120830450497162210 86204943804999322 48070049284556446 47509152338874050) (.w4 132787274356557150 133079581069356130 157844182141830458 114496043530655394)))) (.seq (.seq (.seq (.w4 299702064259074110 409479066111512950 268601552092900370 132787295628757370) (.w4 120835398107469582 112801408311561630 51024428474369338 119136549594666542)) (.seq (.w4 409480522274899394 32869523331066898 232287304219302402 114778393782881374) (.w4 146019067871168682 28647842196423346 47224748115034334 114078422412758718))) (.seq (.seq (.w4 122661029725406098 152071479807249530 217939317318946026 399775425162586390) (.w4 76071243178123902 48063327660738206 98598883731245078 109568019545786666)) (.seq (.w4 232290662758418494 51018930917937542 299702064259077678 397103319711420790) (.seq (.w4 402583645360335890 119146952257375934 131660244812498370 232296370809801770) (.w4 310233278168370302 295198348645837994 293793559349234162 52146677664786126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51865400334812586 131667009223328046 415109209885969450 409487836604207478) (.w4 128570780281905311 48062580376410678 371763343293222594 47642584294034454)) (.seq (.w4 25121966049790694 131660386456635634 396962582392672630 125890274176311823) (.w4 128571020848991846 207520856396726950 295199040194153610 10627271846071426))) (.seq (.seq (.w4 131660386423868570 354732071460866018 112523154637269926 327990200597546394) (.w4 132931370409471282 310257260035116054 109576420562248206 51865400196274634)) (.seq (.w4 130677216902977070 299709447320841750 396962204537786742 20766766246168795) (.w4 132928990919462394 393153397194951918 48064689197882050 306748181624466738)))) (.seq (.seq (.seq (.w4 80575366860571058 130683723806092466 157844182141840918 51865400334812586) (.w4 299705281180667550 415152520612744318 47784438563147453 409480522274899266)) (.seq (.w4 344739718372558147 408071605273957226 413558636571069086 116321623708994226) (.w4 52146639049265526 97744459931387306 87617600289877010 88737909223007562))) (.seq (.seq (.w4 125901745794254226 97750228014537146 115760636557330502 25121965988971978) (.w4 47370832951843274 199786324434160954 299705281180667550 414228596900048246)) (.seq (.w4 358528753962913002 15281019071177386 10629080126130906 130681846804843674) (.seq (.w4 131661365999509522 199778447526792234 409487840899174774 106473541807746066) (.w4 413277397685052546 87752970142952622 157278955890739098 102356019216713994)))))) (.seq (.seq (.seq (.seq (.w4 113930954737388366 286612721983491778 155311362540775374 259037116507558786) (.w4 9359186870076218 113505108732349570 131660386576696010 4762008863580486)) (.seq (.w4 129692917771471709 309276091817856706 4714708033274626 288726644921011322) (.w4 115766293135034134 232287991192028586 15272502394162818 157847919030505150))) (.seq (.seq (.w4 48064981242152930 133068886668159494 47370832951839450 119140380700905118) (.w4 409484868649158082 271137567051983890 240845302646123894 324755811077917518)) (.seq (.w4 179933946162119010 129691702530739410 12880909934734386 156015015878657062) (.seq (.w4 320112156896468506 14004267035204802 10629118599954698 288867682832161226) (.w4 354732891715471626 125892915392219686 402580352160963026 104649873951492758))))) (.seq (.seq (.seq (.w4 153338310674416998 415108965059071686 52146583190308162 157283289418239290) (.w4 396962582260422190 108863554875991147 324758546994499174 15273550108492566)) (.seq (.w4 409484868619931294 92681591358923791 80378306562934 25123898893345806) (.w4 91411908622617538 153344319380718934 133079581069741758 157849761310771930))) (.seq (.seq (.w4 47365253684987338 119140380700905118 396954885811275202 178674068357885302) (.w4 30196109289914562 633342538089446 70869123268682 130675511864008622)) (.seq (.w4 132788554336116034 232287548904246490 127298641023796546 131666017351183894) (.seq (.w4 409484868649159722 406212285255199766 110839780874719650 48063345070508342) (.w4 384989617814703746 26051354 0 0))))))))
def a22 : List (Nat × Nat) := [(767,41875550224948234221235575069449748619),(2174,85739627595507359260865153994615635978),(554,1079557465853138080790670901300),(2604,1739647343252551702500879846621355785538707472),(778,9408771834877875855438),(336,631411989473633677702526148673),(1089,5172640917623084133752272980107388),(1926,39880247635311020594638905982545371141),(2949,9408771834871433248815),(2027,77076658871282176619192398),(198,643118322844352401007930020331045798353862580459927580065579456855732633576364927782410067650960906144866617717128667152)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 112663892143833881 232287548848014794 199780208475047234 98588193399310378) (.w4 285348820702400034 396954885811277510 32870438322810230 112669505859034022)) (.seq (.w4 319732885482314186 63825960923114413 409479358128131434 106188605042437138) (.w4 128572592927737878 49469813438615142 27380513254870522 116329290143957782))) (.seq (.seq (.w4 47358489149113802 67907420937848874 133076755292032546 288867682749451678) (.w4 131667009385996206 396959232185535530 128537409720364054 112387799027091714)) (.seq (.w4 234262052882289918 10629079839875966 122656782281934146 285354073182503614) (.w4 129692939274099146 346989752929164102 98588167665557598 73541434434979274)))) (.seq (.seq (.seq (.w4 51865400535354914 409487836604207478 113927583132720335 70864838793590) (.w4 129700876356492494 65937736007359302 24708326554273118 285349000973454978)) (.seq (.w4 52148056365408874 109568152636425642 51865400217246154 127300067028043658) (.w4 397095623299640854 129663120636980598 48352039659051846 96485012482494082))) (.seq (.seq (.w4 51018930895915890 127300066905229354 117449070097272510 103137508928983414) (.w4 285488218003148389 317725469325722974 51018930961189746 127300066905229354)) (.seq (.w4 117449070097272510 103137508928983414 19211369640040509 369648991110237766) (.seq (.w4 292243342442827366 97188944550239046 48063864533354466 379932401152755038) (.w4 288866179630698114 117457719882485150 73537410079203246 10627126013922850)))))) (.seq (.seq (.seq (.seq (.w4 157844182136065694 119140380646376906 409480522274899394 304453716760275986) (.w4 46520828849757354 304533236915310282 34556033583487721 33006379437326338)) (.seq (.w4 255798207520802090 222157967246824666 31455144486185962 35684351415616486) (.w4 636821352547170 53694729799532558 229614610306499874 48344708132572242))) (.seq (.seq (.w4 64109978440893482 115758850141784314 119135840866995330 46514553903449002) (.w4 133071360548209834 396962582260031814 190780675848703059 132794519802943810)) (.seq (.w4 145738120953529302 392595459367053318 131660244915135474 122661536643746898) (.w4 115760645107163598 111395304839646338 133208846655362606 232292024435543082)))) (.seq (.seq (.seq (.w4 184129112746044790 775200834258214 145874714035952678 323629984370595118) (.w4 299700664274852882 232006666554117214 232288231709803478 401566956013685978)) (.seq (.w4 211576311481314850 299704014346322830 232287535940439170 365995498654696335) (.w4 114772832858472466 385273330788930110 37507517889056866 49752358230494910))) (.seq (.seq (.w4 157839359158060382 26673389780665802 232006623586886094 115757591351591894) (.w4 279293548024106626 109568199974918602 299705281126929966 384824159869939062)) (.seq (.w4 132794519802945026 10205050712165594 279293547820811094 157283289494002122) (.seq (.w4 409479066187926622 279297108618288899 109568200258162334 304489140353442118) (.w4 268182956333444470 385270512944876734 48347379602228266 74251225336317726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119135840866996614 397094407691243210 132893013352983926 217659405698932386) (.w4 49752357936896202 89581685844411742 52148056365146022 51865400334812586)) (.seq (.w4 299703825208771498 409478207224746358 116751635000306706 38634079206188614) (.w4 28640995888006166 74842088998074 112663892335733578 133208846655358402))) (.seq (.seq (.w4 304489140423298090 415536249911184798 409484868649162286 38638188656700434) (.w4 279859998264197122 37506998268660786 125891201655314814 401888089308335806)) (.seq (.w4 131663607654984802 389916653914620198 415531177702131978 51018930961190018) (.w4 33004523825731118 109568199896009882 304492645046755654 401712658472578422)))) (.seq (.seq (.seq (.w4 46939970682424018 119143576441528306 109568200057226690 304533236782670150) (.w4 89160701574321465 49192732249098866 73264748632933742 116322212129474590)) (.seq (.w4 115759077501381558 52146639049133186 119136528043935146 32158827537565122) (.w4 133075174479177442 112522965696190922 299709773732976174 32205814797898102))) (.seq (.seq (.w4 368108708569357953 309983571609714762 132786801785897682 133075174479177442) (.w4 133214129538139586 299709773732973610 232287536020394358 32205814786370934)) (.seq (.w4 354274435172215961 775145003359182 145881821950705670 323629984229956966) (.seq (.w4 34560427373435946 26106986922704898 111397160433683674 409482811222852522) (.w4 97181269648516079 48068666495404002 317583610796773798 323629842639030546)))))) (.seq (.seq (.seq (.seq (.w4 54256524497850046 157849293090129286 109568199918683594 67907420937848874) (.w4 157283289653513762 396962204186383918 23159852380564854 232289958603329154)) (.seq (.w4 199780264235306298 304489440956714698 299705281450938014 120790684571086198) (.w4 284362128950888010 245661244083218698 158967633950869510 97188244675436442))) (.seq (.seq (.w4 65937736006175122 48344794033358422 130684222221525618 131662654226768878) (.w4 112519933355175010 157703444650593498 133209589702529414 51865400217242666)) (.seq (.w4 299709773732972426 397103319787966838 212312449432005650 72278340386621034) (.seq (.w4 53977678097624278 72693676597514890 318143429696226654 157278955823236894) (.w4 73536894639870342 207343462520522634 49478231794975626 145877883573572350))))) (.seq (.seq (.seq (.w4 392596245561806894 133068577576393982 33004497993534558 318559307080729706) (.w4 122654677581889838 51865400432332322 32167331631268582 299703825208776238)) (.seq (.w4 397097912343007606 163854835589393782 247915367311679134 223984372016415482) (.w4 22588768476273254 135323839071322118 268187097598205106 4439452247069330))) (.seq (.seq (.w4 38633563716518034 390195985699112074 232006623823080134 112670081086981078) (.w4 26110336731250990 409487840899176906 259171325425396423 157699033705945630)) (.seq (.w4 309519600620996042 135319797494121018 116610524896497222 48069761521752414) (.seq (.w4 398086235797524630 63828138280298118 42584847807356266 117447919034502350) (.w4 39759188932503110 39793527007937494 0 0))))))))
def a23 : List (Nat × Nat) := [(2271,85405718301066185316325475502086643744),(732,347130055293687840201875750902169424076816),(778,1148531718123954254),(1796,85738025300013018415334262415818989584),(2163,932357279561924655),(696,76473450353620060787056779),(2299,23097932889663106417428279528366776336),(228,7637870851214992326685),(455,34397912480391594613848156571384905744),(2737,139194422149191435679157013434904335494500804295098384),(282,5849132527544968414741230685956622171707458209617427417584419491234341540284775261704202461230361356816161650579274182608022735027404816)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131660244663477085 288867682750760734 112663892068994462 51018930961191298) (.w4 232290568286569386 67907420937848874 157283289653513762 397102937731175982)) (.seq (.w4 133070286807271307 67907257886115126 109568200154746402 299702064259077678) (.w4 91656873441956214 98169000365727326 115344935275924062 116324115014683050))) (.seq (.seq (.w4 96056142703567994 369085542873368198 409620468276898834 134625756418738898) (.w4 87050936452845286 328554615200359558 374155214851870894 51865198391004266)) (.seq (.w4 409663758401866882 30477287910346473 97462980576483350 235528277727840746) (.w4 116324334030757034 100420783125105338 112530885536974182 71616462913826)))) (.seq (.seq (.seq (.w4 328977398781123594 396957174798028970 156719449312963958 33012087381502006) (.w4 131210781883958006 270575988368287142 252553425033298786 409617467052861490)) (.seq (.w4 115339171612265690 328555216495780998 150800276764299438 112523085935356298) (.w4 396957174854649282 364448816652256099 319967150200134902 1911374403797858))) (.seq (.seq (.w4 157277581637520490 10206901837825474 310925227464530378 382317383917438226) (.w4 10206987777941830 103799810026310926 96057916691515818 116330797722568038)) (.seq (.w4 111679782193531622 112661942228684990 396962204537788874 299708223396817523) (.seq (.w4 253727003556252802 252416540112393237 70161574417205042 234542509731943798) (.w4 253683766150501554 38643356433323002 1477982030595094 25825511938916354)))))) (.seq (.seq (.seq (.seq (.w4 232287536020398406 236697767618751506 299712140154314217 113506367270358146) (.w4 283661950699740651 120545608016920706 304208082092231502 112943812354572714)) (.seq (.w4 114209212747550270 12174847439606778 299708704167624850 85500199684215158) (.w4 193590327361863970 111678046821616910 116322529954434198 328976535564520106))) (.seq (.seq (.w4 74240595007967402 150811619924970706 53276228290940030 51866349642517658) (.w4 369085542873369038 5184599274236946 640935827414909 41447445879128066)) (.seq (.w4 266493579119494282 64250342102467158 300969096831241714 114209212747550270) (.w4 183314527927347202 131237864764146410 74242549484165702 373591234152436546)))) (.seq (.seq (.seq (.w4 150806130975509606 366976168511867622 157277581637520654 328976535575268506) (.w4 328554615168897194 85500199625101486 108300192431016618 48063838740874598)) (.seq (.w4 10206902075852114 396951015873255882 119804774839954454 232296370774809770) (.w4 310932176721611902 255368175038566430 409482811222861750 269593711239605270))) (.seq (.seq (.w4 193866897715301478 152216452151185138 258185652001115346 157283289477743326) (.w4 150106570898083022 51866349642517738 48485548732516814 30476755081963770)) (.seq (.w4 145218017947223866 157277770648587585 369085542873369258 115483335443328018) (.seq (.w4 360786468053650534 131382441877504758 173461220134950586 145180930606564790) (.w4 115339171612265690 96619835686200454 71285120687350906 48485548732516814))))))) (.seq (.seq (.seq (.seq (.seq (.w4 30476755081963770 397102937731172154 182888368272478239 115482331461264890) (.w4 258184492359944254 150106570924429686 150247295510449386 48627497385133506)) (.seq (.w4 10206902075852130 116743733041502666 182936047066877982 299704134535023949) (.w4 131385414086335983 269584228824323770 30471652786508878 96619835692884294))) (.seq (.seq (.w4 71285120687350906 396961349503092070 12745595725917206 297167221816885414) (.w4 242842834906588474 265502326474214642 270567823655641266 33003755252816906)) (.seq (.w4 115339171612265690 328555216495780998 48485548739072174 150800276764305658) (.w4 112523085935356298 409482811318273474 359526413667511314 374155215085309618)))) (.seq (.seq (.seq (.w4 232290662930910314 328977398861992310 30473100103585962 212591845849804150) (.w4 23159865974135574 134056492780298146 25834187772860862 112523085936140614)) (.seq (.w4 284970725971132706 216947575192489613 130960216619026502 373592956493963170) (.w4 150806130899227050 299703649078020838 113509584200862850 150106570898083022))) (.seq (.seq (.w4 150247295510449386 53272070736119234 48628107297622478 30473100399019362) (.w4 193772833670241290 134054731934406689 115764463560100334 87049656419950918)) (.seq (.w4 96619835686200454 48063435108721786 252554353057793362 217342726206199170) (.seq (.w4 159151028982450898 360791604724305633 134197221709382390 290281281100911018) (.w4 157283289477748098 116324115014683854 51866349642517178 10214731502126422)))))) (.seq (.seq (.seq (.seq (.w4 409483429717023178 358673523302050834 409476570904995766 349525556339649558) (.w4 269441923629649534 95634531500493974 98169000368219450 115760172714101342)) (.seq (.w4 87050936278655302 96619835686200454 96054918637888634 112530885536974182) (.w4 252554352930390306 396962582293974262 132232759597372879 132332459730346310))) (.seq (.seq (.w4 132235405384558498 30477373728167374 157281232359719202 116324115014683854) (.w4 409477305205204090 34556506088440675 112389903190402858 383723560196055686)) (.seq (.w4 346149769013562558 115759751797608638 87049656419950918 328555216495780998) (.seq (.w4 89019268194177198 10496206479361382 113508197058543670 361882033559243906) (.w4 364870496620446890 115620491907111146 116182252160230542 330387187613504902))))) (.seq (.seq (.seq (.w4 115759309419776066 157841892963328326 89019156566706602 91410478348307238) (.w4 102106510282918754 374161876390053238 352761952789662826 40885294805746530)) (.seq (.w4 328555216645586946 232287282522296494 51866345347943630 359341122470358390) (.w4 274515319657532606 134196019118539946 299704014158761382 88315430526717058))) (.seq (.seq (.w4 352769778159519078 36811260627452770 1900276357464066 150106570924431818) (.w4 51866349642517738 102574563258871158 123218396298025193 150247295566941922)) (.seq (.w4 88317354831972778 409486985966716262 68896812970126354 193870556833188510) (.seq (.w4 87048861795293218 96619835686200454 47922581656249466 48627518875830954) (.w4 409487836668822882 217379953664235555 157277675953916770 95529354))))))))
def a24 : List (Nat × Nat) := [(368,113813144477774),(1071,77076658875803921141579914),(1922,345748155015734529804617633466998399033373),(1802,1967616586756287925606133621014532),(1681,11816639082767586282718750947594758790627937664631759733688025445296111630),(1834,5152356021558928199257886839513104),(2377,512569139025686535107852582928),(1915,2832537678072866286358518957102250804721721360),(1130,6021546972363630434011583970938358742620708992),(939,42208100528625248062061312383616925743),(216,623984346802874594036638146589),(2506,42373341166142289946086795692103401489),(1950,623984349274783350755680649244),(728,104502195296054846169662923204703221501443256899977266716316393489)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 112663823423703905 30478043891177930 224373871047017922 89303852792877286) (.w4 150247295566947750 88317354831972778 369085542873369058 335278516654910838)) (.seq (.w4 217380761115103666 87050936452844386 328555216495780998 96056142611943598) (.w4 30480929825817958 112663823423711626 178774924910467530 299701269857114886))) (.seq (.seq (.w4 29769541678858538 404664572326904246 286929024950538302 384287717159675193) (.w4 299703610614292442 328976535575269750 150247295528800426 48627733627602370)) (.seq (.w4 396951016110359906 245377041496181603 34552176790675094 310960315892302678) (.w4 10626391433355202 173462710460943570 111686598102427066 89304179276978622)))) (.seq (.seq (.seq (.w4 113509584089451738 53271709988752590 108300561831496142 48064482985968998) (.w4 48204065163642194 30478043658135802 232288012763210054 150106570903980934)) (.seq (.w4 51866349642517222 204609238033181718 157277895207488833 173465802833169443) (.w4 87050721731350902 48627497458541702 396962582457288034 122090490892026519))) (.seq (.seq (.w4 159115462478470166 118014626790318222 339111597515672982 274511806162338454) (.w4 157281232359722202 116324115014683854 51866349642517178 48204065127597398)) (.seq (.w4 369085542873368554 396962582209037154 774501039515047 178670985497353222) (.seq (.w4 78114749874434 299704014352885782 361104299615259778 182047590102273301) (.w4 16681015251635022 118293477494555254 35966371830771138 40884263990002314)))))) (.seq (.seq (.seq (.seq (.w4 145733671578313570 361066766150215334 25828810463322042 285814768541833674) (.w4 246509409729057445 38637639780864054 147844733691429846 299704014399153834)) (.seq (.w4 409482811237403778 119562189447145483 113929507326857918 43136549150461230) (.w4 352537378488950 181911147469669370 70740275430474 144612195384763898))) (.seq (.seq (.w4 23584535297859882 111968867744681258 9218621222620438 114774851551300742) (.w4 92537366374713902 299704083131205050 115337835744791682 91973776228419562)) (.seq (.w4 114078083131179874 95634583149937374 96618942282665194 103796893582036150) (.w4 328976728881308794 48628107252404394 396953674695116130 156711199884347643)))) (.seq (.seq (.seq (.w4 178673923249609658 232296370771140042 13272698087740410 29349158666305930) (.w4 226482244549411226 297167213383058250 38352127600300766 145738112671098546)) (.seq (.w4 14425607617452886 1478798209785290 113513930781032450 397103319818240734) (.w4 296745198532460587 296787267436880198 114208676067478925 268606565550853522))) (.seq (.seq (.w4 123082464893799246 170373722794296378 299704014199001130 114497035644636330) (.w4 34551510874393854 117070902516581514 14433106602165097 171207835533744983)) (.seq (.w4 116753770487678010 44028145731437358 162065413406657933 122233616117992874) (.seq (.w4 249738679542158574 156149293490704434 34552301188225878 121808753861918722) (.w4 9218621279250590 115478517253475462 339815959250282094 193586882774762934))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157283289477745846 54397648549383322 102528190228138446 117593260388459942) (.w4 103796816197913182 48485548739071210 328976535559284986 150247295510450346)) (.seq (.w4 193632096181880258 118993870949918725 157283289476827630 122512307884695767) (.w4 346147376716778598 299706389455635094 30473186101107146 113367635631213410))) (.seq (.seq (.w4 96056885689649822 98175661724730726 96620866644937130 396951668741579898) (.w4 119707604159468927 12745810557374838 358232721916314 46092930009989134)) (.seq (.w4 42017860519928106 193596146966660138 115339171549479646 96619835686200454) (.w4 119707582709834874 299702064176499554 339814399214595090 93382319621612858)))) (.seq (.seq (.seq (.w4 328976535614329218 150247295528800426 48627733587363182 384612485602018658) (.w4 118863041824105817 87050936320593178 328555216495780998 96054824054231214)) (.seq (.w4 396961349503092070 179942536331298155 299704014399282602 360828232194655146) (.w4 112801421341829789 152217826564581390 339815959295102162 30048508223752686))) (.seq (.seq (.w4 26670898880118786 193596151588914090 299701411408586150 87049656419949002) (.w4 96619835686200454 54396622084711546 48627497408203318 409487836668822882)) (.seq (.w4 115343479513843211 374155214954892522 48345970853095842 157278728420656474) (.seq (.w4 48627497458541702 51865228693800290 409487836541422722 261428068914603819) (.w4 145738120959820874 361073685342519298 118997190694076850 114774851390744362)))))) (.seq (.seq (.seq (.seq (.w4 188805257035189374 93382319403902574 87049656552597314 91975193577983210) (.w4 329962625682180778 54406483538152002 328553137636837790 150106570963488942)) (.seq (.w4 48485548731860418 25828767340243194 396962582483376586 254668937189299447) (.w4 357532637667382 9640756323221518 235524188918972694 5981654745031302))) (.seq (.seq (.w4 270539826073901514 119837973718178582 1910579830132786 113371234642633002) (.w4 159391225048140898 273526106897453474 112669505666089250 96619835627474126)) (.seq (.w4 329960834687371830 86625584436808258 150247295465358686 51866345347944822) (.seq (.w4 369085542873369038 188806429496249514 382564526035905910 89303376062514090) (.w4 157283289477745854 3595894806349250 340799565913763190 224409689835907750))))) (.seq (.seq (.seq (.w4 298443333787784138 112669505571061814 116322190670371274 117446930874436234) (.w4 86625584436808258 150247295465358686 51866345347944822 369085542873369038)) (.seq (.w4 397102937497736438 113375726238018934 119418677570907586 151084419054249662) (.w4 298434554984475310 115757372474593698 87049656489812294 96055511293431018))) (.seq (.seq (.w4 54406483275752610 328553137636837790 150106570963488942 48485548731860418) (.w4 188846639337384186 89302787839299209 150247295528800630 369085542873369258)) (.seq (.w4 282400440240679954 216950822026940046 340796642285919754 130960242330766550) (.seq (.w4 115766817020908858 96056284405894350 49190649229150690 112524224304842098) (.w4 48345971151677834 112663823466038618 188802065969125834 88449350))))))))
def a25 : List (Nat × Nat) := [(1544,596749668410523006800306323484),(2038,37783101304552712118329361),(776,594273788331934217558347186192),(102,10668827251964440277021668510351374),(1749,18777171070277342432418113234269454350),(312,5753935287116940590048754092976388999416774660),(850,623984349274783350752995934224),(346,512569139025686513116680257552),(2563,17678378350940182665902354841241015158785331515728386586804240),(386,76169964209335277592363055),(1341,62567003042935487479636015),(634,63174011950224687562817594),(674,1015369081072718603807661097540822522105180592662356606341541081387261393927118865)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 88315430468650505 328985142627468646 51866349642518698 94974738887683446) (.seq (.w4 26680803120979465 116603983492219818 115343517947857546 112524224007048426) (.w4 86625584436816266 150247295465358686 88317354831974774 113516047955461478))) (.seq (.w4 232287282617451970 262372761076968466 15419819736240234 1902853156963150) (.seq (.w4 86625584436808938 150247295465358686 51866345347944822 369085542873369038) (.w4 409487836541419810 303922608282962571 119848182644151654 115760018139056778)))) (.seq (.seq (.w4 117448983930413382 86625584436816266 150247295465358686 51866345347944822) (.seq (.w4 369085542873369038 188806429577120922 224374326415797266 328556466305960426) (.w4 150106570898084014 369085542873369038 383829213515951478 328556466520787550))) (.seq (.w4 91975193569071278 92405424702162278 353650237959906438 26680802881641445) (.seq (.w4 95635132794995626 157283289477752122 328976535575268506 328554615168897194) (.w4 48485548739072174 396950556206901498 276901822480288987 197250438359223730))))) (.seq (.seq (.seq (.w4 359524705216827814 10485000952938934 188802924981323114 329961861444348298) (.seq (.w4 232290662930908682 150247295526179190 150106570898083022 48485548731860418) (.w4 369085534283172254 134159672223018358 134096788288242986 152210512150730021))) (.seq (.w4 97466627351187706 96619835627475330 131909186680990738 411456116843681378) (.seq (.w4 150803193162567394 112669505665444234 328555130603117002 150106570924429486) (.w4 88315705357174210 48485548743133666 86625386563832210 117738172605859166)))) (.seq (.seq (.w4 134240493578946058 264524809034210345 7811847611422618 310971177864594082) (.seq (.w4 111678721137256638 98169000270698942 299704069994515038 87049656379183478) (.w4 328555216495780998 91974519226437806 25826989227707398 112527969214595362))) (.seq (.seq (.w4 58764990336797866 134204458743694694 371058477953559926 396953678792826026) (.w4 374153587168674647 134193918876789154 157281232185532742 328556247454518426)) (.seq (.w4 88315705306452142 48485548743133666 86625386563832210 117738172605859166) (.w4 134240493855507978 114215213001674101 246220251156381974 7811985232298394)))))) (.seq (.seq (.seq (.seq (.w4 310969442818916354 82264586050406462 91697549726132602 93383925890878454) (.seq (.w4 115337835745317250 116324115014683050 53271946182068606 49048515877997574) (.w4 5981654664285458 154744328087339858 47218855776424230 112527969259687654))) (.seq (.w4 58764990336797866 96627549352822118 150247295566946630 134584938409821634) (.seq (.w4 154745582535911222 47218885528201858 299703915533766374 328978678872870018) (.w4 150247295510450346 48626595474638274 54398632333215074 275038031210679466)))) (.seq (.seq (.w4 63971689010496158 9787975029817374 302382927003320334 51866564364014574) (.seq (.w4 352899310057098410 396953498474053930 23574038269170671 126179991100395086) (.w4 145598410040213926 229902429044019282 11611386134865710 73798276677734))) (.seq (.seq (.w4 224415414998207678 10485000912570950 109286411391929450 366976460603730574) (.w4 231867930572295350 103796747464287466 157277581637520654 328976535575268506)) (.seq (.w4 328554615168897194 59885976744431790 88315705343805786 369085542873369606) (.w4 25828810234858770 397102937404545482 195277355061325174 396953678925467046))))) (.seq (.seq (.seq (.w4 371065806310116775 232290662737448358 150106570922725750 106328755287827578) (.seq (.w4 100418914590591658 48064482985968998 48204065163642194 58759561502861562) (.w4 234545545263950866 116749260871110698 229871622550138230 38644558940018138))) (.seq (.w4 71358766318614 304063814180212746 353184379907145782 98167316774063254) (.seq (.w4 112669505657965150 328976535575268506 328554615168897194 106329743038681262) (.w4 48485548750473898 25828810293848314 29908157291764170 396962582164212278)))) (.seq (.seq (.w4 123362367935917431 91973389645327734 328978678935651974 51866349642518698) (.seq (.w4 369085542873369550 58805199766359314 373591659498379709 332502880023809202) (.w4 157277310862428902 96619835686200454 96055906480366714 48628107297621482))) (.seq (.seq (.w4 396952811406689634 134055277615811591 48628047353679498 396953678990083426) (.w4 371065806310116303 157283289470798798 150247295560262790 100418914590591658)) (.seq (.w4 48064482985968998 48204065163642194 396997384343202042 389354245208614201) (.w4 47218885528201838 54398632044211218 48487614574168746 11264969221242)))))))
def a26 : List (Nat × Nat) := [(952,76776087785515972597514337),(692,45312015068749884355968954441707016584455574364302),(873,84411130058663736783139017481496829980),(2622,2542566740497825879947444677305057834747625519)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 36 then (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc413880c101716422c4c5460a84150029f85390a6c14d6298c5310a59133825c04ac88ab115422a0444087210a2212041a053e0a7814e016882a603ee04ec09d01350120017402a0014 else 0x287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff) else (if page < 3 then 0x28fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f else 0x2988530ca6114c1298052fca5f14bd297852eca5d14b8296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d1499292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a409480)) else (if page < 6 then (if page < 5 then 0x2a145424a8395062a08540ca80950029fe53f8a7e94fb29f453e0a7b94f629ea53d0a7994f229e253bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5 else 0x2aa8554caa915512aa0553caa7154d2a98552caa515472a8c5514aa215432a845504aa0153e2a7a54f0a9d953a2a7254d8a9a95342a6654c8a98152e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425478a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b) else (if page < 7 then 0x2b2c5654ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2ab8556caad15592ab0555caab1555 else (if page < 8 then 0x2bb25760aeb95d62baa5748ae895d02b9e5738ae695cc2b965728ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc1597 else 0x2c345864b0c16172c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1d963a2c7258e0b1b96362c6a58c8b1896302c5e58b8b16962c2c5658a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b else 0x2d485a8cb5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d245a44b48168e2d1a5a2cb4516892d105a1cb4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f) else (if page < 12 then 0x2dd45ba4b7416e72dcc5b94b7196e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d7e5af8b5e96bc2d765ae8b5c96b72d6c5ad4b5a16b32d645ac4b5796ad2d585aacb5516a92d505a9cb5316a5 else 0x2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c80b8f971d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec)) else (if page < 15 then (if page < 14 then 0x2eea5dc8bb897702ede5db4bb6176b2ed45da4bb417672eca5d90bb197622ec25d80baf975e2eb85d6cbad17592eb05d5cbab17552ea65d48ba897502e9e5d38ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f else 0x2f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd497a82f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb9776) else (if page < 16 then 0x2ff85fecbfc97f82fee5fd8bfa97f42fe65fc8bf897ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d62fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b9 else (if page < 17 then 0x30846100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c119822303e6078c0e981c30366068c0c9818302e6058c0a981430266044c08180f301c6034c05980a30126020c039806300a6010c01980230026000bff17fd else 0x310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d46198c32986430c66184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c221843))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98b6316862ccc5918b1316062b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c48188f311c6234c46188b31146224c441887 else 0x32286448c88190f321c6434c86190b32146424c841906320a6410c819902320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dc31b66368c6c98d831ae6358c6a98d331a26340c6798ce) else (if page < 21 then 0x32b46564cac195732ac6550ca9995232a0653cca7194c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b4c95992a325264a0c9399253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b1915 else 0x333a6670ccd999a33326660ccb19953328664ccc91990331e6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b)) else (if page < 24 then (if page < 23 then 0x33c2677ccef19dd33b8676cced19d933b06754cea19d333a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e else 0x344a6890d119a2234426880d0f9a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd009a0033fe67f8cfe99fc33f667e8cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e2) else (if page < 25 then 0x34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d1a5934b0695cd2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348c6914d221a4334846904d201a3f347c68f4d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26 else (if page < 26 then 0x35626abcd561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a8535086a0cd411a81350069fcd3e9a7c34f669e8d3c9a7834ee69d4d3a1a7334e269c0d379a6e34da69b0d359a6a else 0x35e86bccd789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad0d599ab2)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c20d839b0636086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af5 else 0x36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d66da4db41b6736cc6d94db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38) else (if page < 30 then 0x377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337626ec0dd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d else 0x38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe0dfb9bf437e66fc8df89bf037dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bde37ba6f70ded9bda37b06f5cdea9bd437a66f48de89bd0379e6f34de59bca37926f20de39bc6378a6f0cde09bc0)) else (if page < 33 then (if page < 32 then 0x38a67148e289c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1b9c36386a70d0e199c32386270c0e179c2d385870ace151c293850709ce131c253848708ce109c20383a7070e0d9c193830705ce0b1c1538287048e089c10381e7038e069c0b else 0x3930725ce4b1c9539287248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e321c6338c47184e301c5f38bc716ce2d1c5938b0715ce2b1c55) else (if page < 34 then 0x39ca738ce709ce039be7370e6c9cd839ac7350e699cd139a07338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d4e5a1cb3396472c4e581caf395c72b4e559ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c99 else (if page < 35 then 0x3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39d473a4e739ce6 else 0x3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b)))))) else (if page < 54 then (if page < 45 then (if page < 40 then (if page < 38 then (if page < 37 then 0x3b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7674ece1d9b3b347664ecc1d973b2c7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7d3af875ecebc9d783aee75d8eba9d743ae675c8eb89d6f3adc75b4eb61d6b else 0x3be877ccef91df13bde77b8ef69deb3bd477a4ef41de73bcc7794ef21de33bc2777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db0) else (if page < 39 then 0x3c7678e8f1c9e383c6e78d8f1a9e343c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c427880f0f1e1d3c38786cf0c9e163c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df5 else 0x3d0079fcf3f1e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67944f281e4f3c9c7934f261e4b3c947924f241e473c8c790cf211e413c8078f8f1e9e3c)) else (if page < 42 then (if page < 41 then 0x3d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad0f599eb23d627ac0f579eae3d5a7ab0f559ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d147a20f439e863d087a0cf411e81 else 0x3e167c28f849f083e0e7c18f829f043e067c08f801eff3dfc7bf4f7e1efb3df47be4f7b1ef53de87bccf791ef13de07bb8f769eec3dd67ba8f749ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec7) else (if page < 43 then 0x3ea67d44fa81f4f3e9c7d34fa61f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f949f283e4e7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f123e207c3cf871f0c else (if page < 44 then 0x3f387e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc19f823f027e00fbf9f7e3ef87decfbd1f783eee7dd8fba9f743ee67dc4fb81f6e3eda7db0fb59f6a3ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eae7d58faa9f54 else 0x3fce7f98ff29fe13fc07f78fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc1fb63f6a7ed0fd99fb23f627ec0fd79fae3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d)))) else (if page < 49 then (if page < 47 then (if page < 46 then 0x405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a8031005a0094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe8 else 0x40de81b9036a06c40d681a9034206640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a4090811d02320454088810d0212041408080fd01f203d407880ed01d2039407080dd01b2034406680c9018a030405e80b1015a02a) else (if page < 48 then 0x416082bd05720ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a070 else 0x41ea83d1079a0f241e283c1077a0ee41da83b107520e941ce839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c8315061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b1)) else (if page < 51 then (if page < 50 then 0x427684e509ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a1264248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d086a10c42168429084a108420e8419082a1044202840107fa0fe41fa83f107da0fa41f283e107ba0f6 else 0x430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485990b2a16442c685890b0a15f42ba85710ada15a42b285610aba15642a8854d0a9215142a0853d0a7214c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c) else (if page < 52 then 0x438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183 else (if page < 53 then 0x440e8819102a2044406880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1dd43b8876d0ed21d943b0875d0eb21d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4 else 0x449e8935126224b449489251242247448c8915121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a4450889d11322244446888110fa21e443a887110da2194430885d10b22154428884d10922114420883d107220c44168829104a208))))) else (if page < 63 then (if page < 58 then (if page < 56 then (if page < 55 then 0x452a8a51149a29245208a3d147228d45188a2d145228945108a1d143228545068a09140a28044fe89f913e227b44f489e513c227744ec89d513a227344e489c5138226e44d889ad135226944d0899d133226544c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250 else 0x45b68b6916ca2d845aa8b51169a2d245a28b4116722cd45988b29164a2c8458e8b1916222c345848b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba296) else (if page < 57 then 0x46468c89190a31d46368c6918c2316462a8c51189a31246208c3d187230d46188c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc else 0x46d48da51b4236746cc8d951b2236346c48d851b0235e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d0d1a12341467e8cf919ea33b46748ce519c2337466c8cd519a233346608cbd197232d46588cad1952328464e8c99192a324)) else (if page < 60 then (if page < 59 then 0x475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36b else 0x47e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f951f223e347c48f851f023df47bc8f751ee23db47b48f611eba3d647aa8f511e9a3d247a08f3d1e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47748ee51dc23b6476a8ed11d9a3b247628ec11d7a3ae) else (if page < 61 then 0x487290e121ba436486a90d1219a432486290c1217a42d485890ad21524294850909d21324234842908120fa41d4838906d20d24194830905d20b24154828904d20924114820903d207240d4818902d20524094810901d20324054808900d200a40047fe8ff91fea3fc47f68fe91fca3f847ee8fd91faa3f4 else (if page < 62 then 0x4918922d244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ec91d5239a47148e091b9232a46348c0917d22f245d48b8916d22d245948b0915922a245348a49145228244f489c9135226244b489491252242447488c9111221a4424882910121fa43e487a90f121da43a else 0x49b0935d26b24d549a69349268a4d0499e9339266a4cc49969329264a4c8498e9319262a4c449869309260a4c0497e92f125da4ba497092dd25aa4b4496692c9258a4b0495e92b9256a4ac495692a525424a7494c929525224a24942927d24f249d4938926d24d2498492e925524a24924920923d247248d)))) else (if page < 67 then (if page < 65 then (if page < 64 then 0x4a469489290a5204a3e947928e251b4a34946528c25174a2a944d28925104a1c9435286250b4a129421283a5054a069409280a50049fe93f927ea4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca938d27124e149c0937d26f24dd49b8936d26d24d9 else 0x4ad895ad2b525694ad0959d2b325654ac8958d2b125614ac0957d2af255d4ab8956d2ad25594ab0955d2ab25554aa8954d2a925514aa0953d2a7254d4a98952d2a525474a8c95152a225424a8294fd29ea53b4a7494e529c25374a6c94d529a25334a6294c1297252d4a5894ad29525294a4e9499292a524) else (if page < 66 then 0x4b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d3a5a64b4a96912d1a5a24b4296812cfa59e4b3a96712cda59a4b3296612cba5954b2496452c8258f4b1c96352c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57d4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256d else 0x4c18982d30526094c10981d30326034c0298012ffa5fe4bfa97e92fc25f74bea97d12f9a5f04bdc97b52f525e84bce97992f2a5e44bc697892f0a5e04bbe97752eda5da4bb0975d2ea25d34ba4973d2e725cd4b9697292e425c74b8c97152e225c34b8497052e025be4b7a96f12dd25b94b7096dd2daa5b4)) else (if page < 69 then (if page < 68 then 0x4cdc99a9334a6684cce9989330a65b4cb4995d32926504c9e993932626494c889909320263d4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985530a26124c229841307a60d else 0x5eaeb01945631185e00bf3d711ae2964fea7b57512f92590ab7797a5a81e4f7cbb418102de35890a4158432e5e63d6bae96a9ad6d5150b32d7d3308b5faa9bed7b0ac0a60189f6d78c31ae54f6b501538b2675cf2c7e1344a6844d049a05340267f4cfa99f133da6794cf099dd33b26754ce899c9338a66f) else (if page < 70 then 0x533ebee1924b0f36106c6a94deafa45152c0397fc31715282b085664a95b5392b26d7d5b0555fdcc27574eae145edcbab9899284d54b8b1cd8bb2ecc6078afd94193260603ab8417c42eb85298bef1937a7fb5906a1d18dfae835cd0b22d653af6459b8bcbd5cdaf0f5740a53d4ebb1b66370bf118d22f6a else (if page < 71 then 0x53eebb95746aa9a56b2b9a981c2e195b00b7e5738a85f6340bfa96f9a9cb5f9cb9d588da9195edac3696672fed5cf0b6a978faec25c0abfc17ebad645a8abc89752a8835082c9c96d5b2795eeab43140c2f0c531cbe8537d2bbb5a2ec7017ce32445716bd39668accd5d00b5856c0afe36438bd7582eacde else 0xc4b552c29a3554ea5a587928495482a09d6e22755)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9967 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9967)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 11, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4555) : wantedMask i=outRhs i := by
  by_cases he0_36 : i<2304
  · by_cases he0_18 : i<1152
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
      · by_cases he9_13 : i<832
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
        · by_cases he13_15 : i<960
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
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
        · by_cases he18_20 : i<1280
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
            · by_cases he25_26 : i<1664
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
      · by_cases he27_31 : i<1984
        · by_cases he27_29 : i<1856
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
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
        · by_cases he31_33 : i<2112
          · by_cases he31_32 : i<2048
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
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
  · by_cases he36_54 : i<3456
    · by_cases he36_45 : i<2880
      · by_cases he36_40 : i<2560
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
      · by_cases he45_49 : i<3136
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
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
        · by_cases he49_51 : i<3264
          · by_cases he49_50 : i<3200
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := outPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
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
    · by_cases he54_63 : i<4032
      · by_cases he54_58 : i<3712
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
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
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
      · by_cases he63_67 : i<4288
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
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
        · by_cases he67_69 : i<4416
          · by_cases he67_68 : i<4352
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1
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
