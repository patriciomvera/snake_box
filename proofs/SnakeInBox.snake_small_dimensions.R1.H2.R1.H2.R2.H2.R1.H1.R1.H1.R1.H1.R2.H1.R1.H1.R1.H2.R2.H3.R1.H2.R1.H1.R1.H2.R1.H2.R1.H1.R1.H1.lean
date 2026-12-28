import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x40410003fc0eb03a80e803980dc03680d703540d4034c0d103400ce032c0c803180c502f80a702940a2028409f026809502500930244090023808b0228089021807101bc06d01b00670190063017405a0150052013c04b0128048011c04500f003000bc024006c01a00640180058014 else 0x6fc1be06f41aa06801960654194064c192064418e063418c062c18505ec16e05b016b0590163058415e055c151053814d052c14505101430508141050013f04f813d04ec13a04e413804dc13604d413404cc13004b812d04b012a048c1220474112043410c042c10a04241080410102) else (if page < 3 then 0xa4828d0a3027109c026f09b826d09b026a09a42660994264098c262098425e097425a0964258094c250093824008f823908b822908702190860211083820507fc1fe07f41fc07ec1fa07cc1f207c41f007bc1ee07b41ec07ac1ea07901e307881e0077c1d9072c1ca07241c707181c1 else (if page < 4 then 0xd3433e0cf43280c9c3250c903160c503130c183050c103030c083010c002fe0bf42fc0be42e40b842de0b682d80b5c2d60b542d40b4c2d20b442d00b3c2cd0b302cb0b282c90b202c70b182c50b102b60ad02b30ac42b00ab42ab0aa82a70a902a20a7c29e0a742970a582950a50293 else 0x10e843910dc43610d042f10b442c10ac41e107041b105840c102c40910203fc0fec3fa0fe43f80fdc3f60fd43f20fc03ea0fa43d80f5c3d60f4c3d00f2c3ca0f243c80f103c20f003bf0ef03b90ee03b70ed83aa0e643940e2c38a0e243880e1c3860dd83710db836d0db036b0d4434e))) else (if page < 7 then (if page < 6 then 0x1448511143450c142c50a1424507141850514104f313b84ed13b04eb13a84e913a04e713984e4138c4e2132c4c012f44bb12e44b812d44b412cc4b212c04af12b84aa1280494123848d1224488120c47e11f047b11e847911e047611d0472118045f115c44f113844c1128449112043b else 0x171c5c317085c116ec5b616d45b416cc5b216c45ae16b45ac16a85a7168c5851610583160458015f857c15e057715d85681590561158055f157855d154054f1534546150454014fc53e14f453c14ec53a14e453814dc5231488521148051f147851d146c51a1464518145c5151450513) else (if page < 8 then 0x1ac46ab1a9c6951a506911a2468319d06671994664198c662197c65e197465c196c65a1964658195c6561954654194c652194464d193064a192063318c863118c062f18b862a18a4628189c624186060118005ff17f45fc17e85f217c45e717905de17745d8175c5d517445d017345c8 else (if page < 9 then 0x1e507921e4078f1e3878b1e287891e207851e107821df47791ddc7731dc076f1d9c7661d907631d7c7561d547431d0073f1cf873d1ce07351cd07321cb472a1ca47281c9c7201c7c71e1c7471c1c6c7161c507131c487111c3070a1c247081c1c6fb1b346cc1b286c01afc6bd1ad86b3 else 0x20a8829209c8262094824208c822208081f207481b2060816204c811203880c202480720108021ff47fc1fec7fa1fe47f81fdc7f51fcc7f21fc47f01fb87ed1fb07eb1fa47e61f947e31f887e11f747db1f607d51f507d21f3c7cc1f2c7c81f187c51f107c31ef07bb1ee87b91e78795)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x245c91624508f023bc8ee23ac8ea23a08e4238c8db23648d723588d4234c8d123408cf23388cd23308cb22f48bc22ec8ba22d88ad22ac8aa22a0899225c8942244890223088b2228889221c8852210883220888121cc87221c086f21588512120847211884520e483720d883520d082b else 0x2818a0027d09ed27b09e4278c9e127809de27709db275c9d627549d427409cf27349bc26e49b726d89b526c09a5268099f267899d267099b2668997264897e25f497c25dc97325c096f25b896d25ac96625949572550950253c94e24f892e24b092b24a891e247491c246c91a2464918) else (if page < 13 then 0x29c0a6f29b8a6d29b0a6b29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a582944a50293ca4e2934a4b2928a462914a432908a412900a3f28f4a3c28eca3928e0a3728d8a3528d0a3328c8a3128c0a2f28b8a2c28a8a29289ca122844a10283ca0e2834a0c2828a07 else (if page < 14 then 0x3590d633580d5f3578d5d355cd523534d473508d38344ccf633d4cf133c0cef33b8ce93390ce13364ccf32acca32c88b212c80b1d2c70b1b2c68b132c38b092c0cafd2bc4ac32aeca8f2a38a8d2a30a8b2a28a872a18a852a10a812a00a7f29f8a7d29f0a7929e0a7729d0a7329c8a71 else 0x40dd019406101740510124044ff63fd4ff43fc4ff03fbcfee3fa4fd03f3cfcb3f28fc93f20fc33ef8fa33e7cf9e3e74f9c3e58f903dc0f6f3db8f6b3da8f693da0f613d6cf563d44ef93be0ef43bccef23bc4eec3b9cee33b68dcd3730dcb3720dc63714dc036ecdb636c4dab3684d65))) else (if page < 18 then (if page < 16 then 0x4ac92a74a892954a15274498d253491924248e5221484520047c11e1474d1c746e51a9466d18d45fd170458915344dd12b448511b443d10643fd0f543b90e6433d0c643050bb42e10b142ad0a742950a14161057415904f413904d412904941210454111043410903f40f503c40ed038 else (if page < 17 then 0x511d446510143f50d143150c142e50b542c50a9429509542350894215059415504d4125045410503940d503140b502940950214075019403500940150013fe4ff53fc4fd13f24fc53ed4fad3e94fa13e74da93654d713544d193394cc13294c7d3164c212fb4bbd2e74b5d2cb4b112b9 else 0x542950453e54f853c94f153b54e4537d4d753554d152f14b652d14b352c94b052bd4ae52b54a752994a2527d49c52694995261497522148752194855211483520947d51f147b51e947751c946e51b14675195464518d4625185460517d45e517145b516945851594555151453513944d)) else (if page < 19 then 0x588161d5865614581160258055ff57dd5ee579d5df57595d057315ca57095bb56e55b556cd5ae56a959c5659591563d58a560957c55ed57955c557055bd56c559956155815575559551553d54d5531549550153c54d553354c953154c152f54b9529548d520547951d5471515544550f else (if page < 20 then 0x5c097015bed6fa5bdd6f65bc96ee5bb16e95b996e35b896e15b756d85b5d6d55b516d25b356cc5b216c65b0d6c05ad96b55acd6b25ab16a95a9169f5a796955a4968f5a3967a59e566f59a9669598165d596165559516515939649590963f58d963558c963158b562b58a56285899622 else 0x6065811603d80d603180b602180560097fc5fa57e55f857de5f757dc5f697d35f357c75f017bc5ee97b05ebd7ae5eb57aa5e8d79f5e617955e0d7815df97775d917635d8575b5d697585d5d7565d4574f5d2d7475d0d7405ccd7315cb172b5c7571c5c697195c617115c3570c5c19703))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x653994164fd93864c192e64a5925648191c644190964218fe63e18f763b18ea63998e263818de636d8d9635d8cd63118c062f18b762d58b162a58a26221886620d88061fd87a6165858615d854614d85161398486115844610583f60f983c60ed83860dd82d60b1823608181e606d81a else 0x697da5b6959a4c6921a426905a4068fda3b68dda3668c9a31688da226885a166851a136845a0f6825a0367f59f267b19e867999e467859de67499d0673d9cd67059bb66c99ad668199c664998e660d981660197665d197265c596f65b59686599963657d95b65659586559955654994f) else (if page < 24 then 0x6de9b706dbdb6a6d89b5c6d69b556d41b4f6d15b3e6cf5b356cd1b296c9db1b6c29b096c0daff6bf5af56bd1af36bc1aeb6ba5ae76b4daca6b21ac46b05ab76ad9ab56ad1ab36aadaa96a99aa46a8da9f6a79a9d6a71a996a61a976a59a946a4da926a25a866a11a7d69b9a69699da64 else (if page < 25 then 0x7319cc27301cbb72d9cae72b1ca9728dc9b725dc927225c7f71e9c7071a5c5b7165c567155c537135c4970fdc3d70edc3a70ddc3470b9c24708dc1f7069c187055c107035c026ffdbfc6fe5bed6f95bdb6f35bc26ee1bb76ed9bb26ec5baf6eb1bab6e9db9e6e71b956e49b8b6e25b87 else 0x774ddca770ddc176dddb476b1dab76a1da6768dda07679d9a765dd94764dd927625d877619d7f75f5d7a75b9d6d75a9d677591d5b755dd547549d4e7535d4b7505d3e74f5d3c74e5d3874ddd3574c9d3074add2a7439d0373fdcfe73f5cfc73e5cf573d1cf273c1cef73b5cd77335ccc))) else (if page < 29 then (if page < 27 then 0x7ae9eb97ad5ead7aa5ea47a75e9c7a65e977a49e917a29e867a0de7d79e9e77799de627985e5c7969e577959e557949e4178dde3678d5e3478cde3178bde277891e217879e1d786de1a785de137849e077811e037809e0177f5dfa77dddf677d5dec779dde67791de37785ddd776ddd6 else (if page < 28 then 0x7e9dfa67e55f917e41f8f7e39f8d7e1df847e0df807dfdf7c7dedf7a7de5f707dbdf6d7db1f6b7da9f697da1f637d51f4e7d31f4b7d15f437d01f3f7ce5f327cc1f2c7c9df247c6df197c61f127c31f067c09eff7bf1ef87bb9eec7ba1ed87b5ded57b51ed37b39ecb7b19ec47b01ebf else 0x83360cb83260c7830e0b282be09e826a08d822e0878212081820207a81de07281be06a81a60688186060817e05081320488112043810a041810203d80ea035808a013803200b8029ffd7ff1ff97fc5ff07fb9feb7fa5fe17f79fd27f35fca7f25fc87f0dfb67ed1fb37ec9fb07ebdfac)) else (if page < 30 then 0x871a1c4870e1c287061c086fa1ba86c21ae86aa1a5867a19d8662195865218f863218b862a17b85ea17585c6162853e14d8532147851213d84f213584d213084a21278496124848e120847a11a846210c840a0f783d20f383ca0f183c20ef83b20e983a20e783920d8835e0d583460cf else (if page < 31 then 0x8c2a3098c223068c0e3028bfa2fa8be62f58bc62f08bba2ec8ba22e58b522c98b022b58a8e29d8a6a2998a4a28b8a262878a0e28289fa27d89a6262897625989622578956253893e23888de23488be21e885a20b882a20387ee1f687d21ef87ae1e6878e1e287821df876e1d787561cf else 0x900e3fa8fde3ee8fb63eb8f9a3dd8f2a3c88f1a3c38efe3b08ebe3ae8ea63a58e923a18e7a3998e623968e563928e4238d8e2e38a8e263888e1e3868e163788dde3758dca36f8dba36d8db236b8da23678d9235d8d6e35a8d5e3548d4e3518d4234d8d3234b8d1e3438cb63278c82313)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x95a6564958e562958255d953654a951e54094da53094b252794465099422503940a4fb93ba4e992fe4b892b24a992a24a3927e49b9262494922e48491fa47c91e647891d246b91a6468919e4629186456914e451914244f9126448911e43a90de43590d242b909e424904e410903e40a else 0x993e64e992e649992264798de63198be627987e61c982e607981660497fe5fd97ce5f097ba5ea97965dd97725d8975e5d6974a5d197425cf971a5c396fe5bd96f25bb96ea5b996ba5ad96b25a2968259c966e5999662597965a5959652593964658f9636586961258395d657395c256e) else (if page < 35 then 0x9d727579d4a74f9d327459d127409cd272e9cae7299ca27189c5a6ff9bee6ec9bae6ea9b966e49b8a6e19b7e6d09b366c99b226c39b026be9af66bb9ade6b19ab66ab9a9e6a59a8269e9a766969a566949a3e68e9a3268b99f267999de67599d26629986660997a65d9966654994a650 else (if page < 36 then 0xa4328eea3468cfa3328c6a3168bea2f6893a23e88da22a889a21e885a1fe87ba1d286da1a6867a192862a17e85aa14e83ba0ce82ba09e821a056812a0367fe9fea7f89fde7f49fce7e99f967e39f827de9f527b39ec679d9e6e7949e4678f9e3277c9dea7759dba7689d9e7669d8e75f else 0xaa8aa78a96ea5aa956a51a942a3da8f2a3ba8eaa39a8dea36a8d2a32a8c6a30a8b6a2ca8a6a28a88ea22a886a20a87aa16a84ea10a83ea0da82aa05a812a01a7d29f2a7c29eaa7a69e6a78e9e2a77e9dea6ce9ada6a69a6a6969a2a676963a56e958a55a954a52693aa4d6933a4be92e))) else (if page < 40 then (if page < 38 then 0xaeb6ba9ae9ab9cae6eb98ae5ab93ae46b83ae0ab81ae02b72adc6b70adbeb6eadb2b67ad96b64ad8eb58acfeb37acc6b30ac8eb1bac62b11ac2ab07ac0eaf9abd6af3abcaaf0abb6aebabaaae9ab7aad1ab32ac8ab1eac6ab16ac4ab0aac0aafaabcaaeeab9aae2ab7aad2ab3aab6aa9 else (if page < 39 then 0xb3eecf9b3cacecb3aece9b386ccfb33acccb32ecbfb2facb6b2b6cacb2aecaab2a6ca7b28ec92b232c8ab226c88b21ec85b1eec7ab1d6c6fb1a2c62b186c60b17ec5db16ec5ab14ec4eb12ec4ab0e6c36b0d2c2db09ac25b08ec21b06ec0fb036c09afe6bf7af7abd8aefabb4aecabae else 0xb716dbbb6eadb9b6dedb1b6c2dadb6b2da9b69ad9eb66ad99b646d8fb63ad86b612d81b5ead79b5ded76b5ced70b5b2d65b586d5fb56ed59b55ed56b556d51b53ed4eb52ad49b516d3db4f2d3bb4c2d22b486d20b47ad1db45ed15b44ed0fb432d07b416d04b40ed02b3fecfeb3f6cfc)) else (if page < 41 then 0xbb02ebebaf2ebbbaeaeb5bad2eaebab2ea5ba92ea2ba82e9fba66e94ba4ee90ba36e8bba22e83ba06e80b9fee7db9eae79b9e2e76b9cee70b9b6e6cb9aee65b992e5cb96ee5ab962e4eb932e41b8fee35b8c2e2cb862e16b84ae10b836e0cb822e04b7f2df6b7a6ddab766dd3b74adcb else (if page < 42 then 0xbe42f8dbe32f89be1ef85bdeef72bdaaf68bd9af65bd82f57bd56f52bd3af4cbd2af49bd1af44bcfef36bcb2f2bbc9af22bc82f1ebc6af18bc5ef0ebc36f0cbc26f04bc0af01bc02efebbf6efbbbeaef9bbcaef1bbbeeedbbb2eeabba6ee8bb96ee3bb72edbbb42eccbb1aec4bb0eec2 else 0xc02afafbe96fa4be8efa2be86fa0be7af9dbe72f9bbe62f95be52f92))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2704 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 16, refAt (2688+i.val)<12299 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2704) : refAt i<12299 := by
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
  · by_cases he21_32 : i<2048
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
      · by_cases he26_29 : i<1856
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
    · by_cases he32_37 : i<2368
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases he37_40 : i<2560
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
        · by_cases he40_41 : i<2624
          · have h := inPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7245, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2704) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7245, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133641526279343653 368532647746546046 377248519143621722 258289673055839774) (.w4 116466278247238018 93247637690589946 39198991979450622 118996434822957626)) (.seq (.w4 137019552360112970 373732289544923702 343339567655889162 158973792902254834) (.w4 368532694692866550 181907405605153330 21040827906333610 133067318971665670))) (.seq (.seq (.w4 296466863021690474 102389617649330562 338123561778875702 106620198833423938) (.w4 342918459082876934 377250507728299550 118293524772360618 368523100032797418)) (.seq (.w4 196543923820538402 23577315333965770 294353408376511502 172339258695028554) (.w4 244814216167623582 234117372378948062 85639493988844578 352617779221954574)))) (.seq (.seq (.seq (.w4 159526082641592458 21885059896644026 202178466700659250 66923486863756354) (.w4 342916594949883474 120270983604539638 115337165731597590 98308097106314898)) (.seq (.w4 369650910899932990 379502750129393374 380067130302081526 377258440442062366) (.w4 122230889093964027 57212595832433150 95915538224055874 107039907332030486))) (.seq (.seq (.w4 369650911124720950 98307122207723254 91560213858028230 380073169026099702) (.w4 297073166559938082 128427891145641801 81335958045190 79308789697159282)) (.seq (.w4 21888031770609782 116184227745571974 117308401101901418 173750271417584538) (.seq (.w4 108300798121544242 97463805309168002 117731571515991570 117879159269435210) (.w4 379500443469156778 102390154285230314 132760676517489142 117306107646777494)))))) (.seq (.seq (.seq (.seq (.w4 273668248901850770 369650911199438354 377962106705612510 273709708173453546) (.w4 258469506368737669 11330452567953586 20055111418707978 18233856324862534)) (.seq (.w4 16537615032844290 360784492139842858 174449805799001730 93240413878945746) (.w4 117871239557090490 318985148807318058 94930186910238274 94647698290838006))) (.seq (.seq (.w4 127724121990177610 379510042760521994 94973098183698934 116182784543758801) (.w4 118998402165314378 104640605698171855 85644935963810990 318984642094238954)) (.seq (.w4 94647698336057410 317858510164264942 295449347667202290 159391379699598206) (.w4 263393823757504954 119144125921956174 258891139061977498 39758583291514698)))) (.seq (.seq (.seq (.w4 234117372510802098 212195016901698 211458215844708354 94931166095147362) (.w4 369658418569875166 71997264905310014 76494194376902626 57213111267822138)) (.seq (.w4 94508116144096834 317859248940714626 55241163115668330 343339567884610102) (.w4 114212064682774770 158966590483795290 379500443735886378 329266105738176746))) (.seq (.seq (.w4 57213420758175354 226238766058644874 117872309003945786 133641826627817898) (.w4 137150376894474774 353895661193332246 377258436147881502 130403331365317175)) (.seq (.w4 94647698327409482 317859248939797458 379080503310623594 56085583601930038) (.seq (.w4 343339567884600854 117879159487009010 368532647478366630 176848119757187635) (.w4 16536738846679514 133501097703837302 119841233566901106 104504347628080062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123788849715677430 121811824552510062 62710136927231770 104923033889082390) (.w4 153054752422038318 56648576429788474 322080806653602350 152775201821107022)) (.seq (.w4 158966590244457746 59188637398536618 54258465774709238 53841699363031762) (.w4 353891086828113710 380072065153313250 379509883782630690 91836075291477279))) (.seq (.seq (.w4 57211509236763302 101404661143899146 118291845427956698 377953318966463762) (.w4 83530673946953362 136308430083007222 297460194628409414 46138293541742110)) (.seq (.w4 131523256671086981 21043576916612110 101404248846829138 318991217651818766) (.w4 136447969303135518 136728125697237750 120271430313649682 379510171632871906)))) (.seq (.seq (.seq (.w4 353891086828118278 181588201453857330 353891086828113234 181658569124293170) (.w4 211185683006295705 137722251662400650 120127969856392398 66924749516244218)) (.seq (.w4 118292794661997902 160796297760540474 114217643811218962 85648071295174278) (.w4 297460087073351462 159528943197424706 97041601523157554 100417935341587730))) (.seq (.seq (.w4 91554398510326606 377961771703535250 181625897039496710 353891086828120546) (.w4 4962675042757170 290417998433944758 300548451929493590 121811897650315886)) (.seq (.w4 101689005206997554 100417935310522938 117731571515597646 91554591816223918) (.seq (.w4 279299526712692514 377961771405222150 181625897341749958 181668511973578822) (.w4 181630815074586229 279299526712692514 54265707170956946 368532647746543878)))))) (.seq (.seq (.seq (.seq (.w4 181668511973578822 249183164210283065 172056112980627630 18226563478263170) (.w4 242572470761099050 21041214449716246 297733045102511698 181631463561956662)) (.seq (.w4 195978608592752338 218644765700333314 117731567221024274 377955376253577034) (.w4 380072834028865170 28369957777874691 234120890190201318 350225242223345678))) (.seq (.seq (.w4 56928973497371310 119138173099249090 69315367006571302 321102284460461270) (.w4 54114562980127666 120263776682059282 91554591745452514 279304792366450322)) (.seq (.w4 136307244783045922 377961002904921930 321518045900342179 56931416406067002) (.w4 318006158295242354 121923653772579062 114493475202082462 109575677530678414)))) (.seq (.seq (.seq (.w4 58910005808270070 57212819218565686 96338699924866626 196264348457437862) (.w4 350235043130444770 173039729113108282 152781021501787938 377250507915595026)) (.seq (.w4 377953319002639638 118298382679213714 379509883782630086 326029921739637667) (.w4 56936154592120650 100420100033285578 115617962021029838 97892735302968142))) (.seq (.seq (.w4 342911063066610262 120263669307876894 368532647478366634 54680124500027938) (.w4 279305058331461158 352344151489291187 118996671121396674 133499826643734310)) (.seq (.w4 379079678675330786 380065107139044894 21755523673425722 32723169048077842) (.seq (.w4 321517792442526178 227224404407593462 98738890927574230 91973746430906186) (.w4 56367110279465734 96372935175374410 0 0))))))))
def a0 : List (Nat × Nat) := [(2700,112713365028961),(1984,112713365028928),(2282,5111761502069540344013471287181452),(232,986401031759167600),(2284,1144034715634303148),(2689,1139531116006932652),(684,20406610616634288623257456800334200480360900706882945612991314162071639424891925789860536822615588796325475917872)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164603421265562277 93100973235443146 98316687057953706 32722129666646962) (.w4 342910500388144954 120270983637181982 91554591745452514 368532694692866550)) (.seq (.w4 121918512808667698 115619826277754526 227364906449702154 98174175722932982) (.w4 54124462879870502 137012697440129346 173039712202073926 117737386901311266))) (.seq (.seq (.w4 377250507692386122 379500443469155606 318990041073920234 101122919865976410) (.w4 56931683527887418 152634468604381826 137546511616250278 130227169859675054)) (.seq (.w4 101405434298312478 117877536012831698 56931400270810422 158967651285404290) (.w4 55390009544999530 279305058630567442 379500443737854198 343340637320710698)))) (.seq (.seq (.seq (.w4 6833887949136891 124060098387706566 130682340816522942 127722799063567646) (.w4 227364906449701790 196404175171160830 353746673019195718 136589922276149966)) (.seq (.w4 55381904921666554 110419359330272786 99434121542830666 318991217629136466) (.w4 59191712672714998 117872497748421154 368532626030275062 152675468385521906))) (.seq (.seq (.w4 343333198293438153 357827815146858422 368560972845224178 125337980103757581) (.w4 357694804547147706 275356865942098162 130151650568375918 11760108134534861)) (.seq (.w4 275357051473169902 82553452899543522 153338151788415490 70727207868272898) (.seq (.w4 11191158235532726 355908921918014 32302691709812750 37648422786509286) (.w4 125330858809691718 238621633550946022 343339567787089498 326839150469255410)))))) (.seq (.seq (.seq (.seq (.w4 213714031565275470 20900146249673190 343339567881981554 90145108256296226) (.w4 153197435583801274 94086509522363467 56368244029197594 355153837235701330)) (.seq (.w4 499940785852630 39902516096731518 368524993796444358 135604665398398722) (.w4 275361239163408202 118300336854733174 357827815139511470 116463894561624326))) (.seq (.seq (.w4 357691870873461834 152353941586940146 166423177453568626 22167260680097050) (.w4 108584454796411406 37649006911881230 231588268080040474 157562673028343078)) (.seq (.w4 85502226842980838 238764587118036042 125471355804651626 151648786397859562) (.seq (.w4 343339567638977394 90144640104860962 153197435583801274 151689803244965202) (.w4 135323100188316117 239325759263801978 50455354111236674 133209344890701154))))) (.seq (.seq (.seq (.w4 182606906173751302 37370413842892738 127160029468361770 137715770681659138) (.w4 157282546595207806 152640283840287090 157556582714221987 182611093890732386)) (.seq (.w4 134337817546395762 338970383398801182 151648614419595758 343339567639110730) (.w4 90145108256296226 153197435583801274 368521987536364619 157282546468851178))) (.seq (.seq (.w4 357687936894838290 154045011945296114 370915714472150594 65375172646995906) (.w4 127306298944456798 151648786397859562 343339567760878050 357827815134013366)) (.seq (.w4 119983384037626098 2886104224272599 121527437593486754 45810566029180942) (.seq (.w4 135604665407570990 275361239163408202 152640284013433206 136170793733226579) (.w4 151648614402824122 357687936894838290 152640726159657470 213679320739156230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154604853609703458 326867443602919682 368495905163776302 238624614248684266) (.w4 343339567677120146 152634528771018018 368948842672204011 128706428192884674)) (.seq (.w4 368525212923268482 21466437901691362 343339567551021654 90144304828327862) (.w4 153197435583801274 282400032486958154 343339567787085582 47333244468793586))) (.seq (.seq (.w4 45254569350332430 147852017971168782 336298750459710958 326866461295978978) (.w4 357687936894838290 208224998050337010 121677147409026674 134338453287407434)) (.seq (.w4 343339567657064378 357827815132695038 357686313220116742 208225083996606706) (.w4 121536822347107870 135604665407575998 377251637418856266 67345635129370130)))) (.seq (.seq (.seq (.w4 153197435774896642 152640722085152570 21891205755216995 342915293794471654) (.w4 90144416543614494 65095763579054010 121638729931106230 148132732825049806)) (.seq (.w4 333906045726166762 326864803432828226 357687936894838290 152640726159656826) (.w4 51836556364812550 135460977346281482 273389853373566442 152640284013436562))) (.seq (.seq (.w4 71504978682979 209914166555382142 136027303086201474 327713763670035950) (.w4 208260956605589010 132226875440964845 117455619822393122 51863398739151150)) (.seq (.w4 351850287409402 234399504529294734 135460977185588502 238624614258249446) (.seq (.w4 157138205631127130 152640284013433198 12177676613293854 215826700206678498) (.w4 247211873038307610 68752782143722886 153197435774896642 37225067942579406)))))) (.seq (.seq (.seq (.seq (.w4 148130409266223542 213714388040886198 188845002697674994 281127018094202241) (.w4 17527579120047610 357827815134006510 19914498626359558 137716440855150598)) (.seq (.w4 314769857436520562 357690848785270158 343333172434505970 130114103820321267) (.w4 17531058144349570 168819799208041018 351845916673362 131385512783316002))) (.seq (.seq (.w4 50036379994362238 38498989519217394 136027303086198894 157139927783378666) (.w4 343339567835059998 326902659302493474 53561435799231393 13299707682292238)) (.seq (.w4 45811725386580794 135604394733798442 275361239163408202 152640284013433206) (.seq (.w4 22870384329198766 195273787176066846 9640769215987966 37506555679408654) (.w4 44688960984384558 29063470326288202 147992755710525498 136167349085081706))))) (.seq (.seq (.seq (.w4 343339567762446266 133182455230697714 354598257479853194 355552442385906) (.w4 54818469662097422 135601718969042198 275361239163408202 68760740953657718)) (.seq (.w4 153197435774896642 152640722085159666 300693582087163170 130115521213957774) (.w4 116460905141837782 213713396113024530 212690748116116598 117306236305867610))) (.seq (.seq (.w4 59049420207623886 342908108282989954 68752318261430014 153197435774896642) (.w4 28081014030670466 37506551391786398 148130409266223542 136173117195620458)) (.seq (.w4 65092486575236638 357687812325450482 135997621613433074 328414543382650562) (.seq (.w4 231584681697805762 147852018057548158 45816574494314610 343339567835063026) (.w4 304450850 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2283,345763110453525022266461232304341329379400),(1084,13758955692),(924,927851486079451182),(2681,184309267041736543293493120536301390233217863652576814162327625744),(2408,22498689824430730427129752909010664644686445016824799312461840),(1099,1058466322781405384),(2389,5152227267332177387030348529524784),(2680,42041277724492913019350235523316301888),(2328,5152356021559961482671930244546639),(1479,5152356023374383301828944446890074),(1116,42208100543482948008506128625044152384),(1768,5152227267332804693426293927698497),(2236,5152242131076347227686639525118017),(2322,628939736246574483251095756897)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 326902659273795509 362480703675767209 154751784185301298 362507985197141330) (.w4 85781631659485489 194429478078678691 130114597619041954 85785686148065182)) (.seq (.w4 127160446136948906 362473466789567210 342910551936666718 154751891622929950) (.w4 157278346084818578 9641666856550926 273383715739337826 39516708080913698))) (.seq (.seq (.w4 39480999615340033 37225076407468266 137715727723725866 342911690260160090) (.w4 152640721890911774 57774926218765386 128707965826697470 183874071958067318)) (.seq (.w4 28640600903982878 125468649839202414 213720340797007390 280247057389129970) (.w4 175712307049857678 130118845299360222 59748774075764258 56367110087185394)))) (.seq (.seq (.seq (.w4 91271037979919954 221738967718367542 29629383865601134 107182659197541734) (.w4 121671091417975154 18508562423157370 37506555679408266 44688960984384558)) (.seq (.w4 238761211307822922 125471991459549294 342908095315119850 72279723414201886) (.w4 153197435774896642 152640721924858490 247213220572669002 344599620862150574))) (.seq (.seq (.w4 193876368101546146 153344413601433506 275354882693992706 4860243102470230) (.w4 118298201971687438 130083395844253622 212163449512596890 219624121321989394)) (.seq (.w4 213854747722583754 494026672377214 273389853372253230 118300336854736530) (.seq (.w4 90144880352627198 326867491919964090 152640721848043322 377254386054764707) (.w4 90144416752801726 65095763579054010 4865921046087686 157562685617537038)))))) (.seq (.seq (.seq (.seq (.w4 118300774759993162 152636577336332394 135750870381930979 357688396341126282) (.w4 357827815134005758 72278675474682118 221876750080612282 80154944404039198)) (.seq (.w4 76069293331646842 55102869313624634 50883033865979426 17101140312790014) (.w4 90145108029544546 326867491919964090 134336138161491150 342914176831393902))) (.seq (.seq (.w4 352095024775966 37225067862098986 148130409266223542 38496215038502838) (.w4 213720353991626522 256329664542873762 130115692890102642 36521449306526662)) (.seq (.w4 377250550828307438 231584685992902794 148130718485385598 65097859579317994) (.w4 118300336854730758 357827815134013366 326867491919958258 98589262837221383)))) (.seq (.seq (.seq (.w4 102108301544983638 21747912774323970 374581262877920638 342910715073208270) (.w4 120130469487519262 238628814677288010 493146143919946 37506551393092654)) (.seq (.w4 152640721890909786 130113030213115855 199225358825753814 343339567654708362) (.w4 90144459459987322 326867491919964090 137718914729183238 37647293184676214))) (.seq (.seq (.w4 37506551391781182 59042342150151770 199257841687144374 56649615843600273) (.w4 103379517166388802 119137838073318486 241161947787628290 342907756074051998)) (.seq (.w4 154750345434703390 147148326448990214 493146143919946 357687936829686830) (.seq (.w4 326866070254719218 130086101798292170 199225358820514970 82553014782332618) (.w4 153197435774896642 137720035526517834 286475815772426614 102107678537850831))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116464242419506034 175714819524073822 279865173617482682 18515722250814270) (.w4 147145538896855054 238624614167023814 342911690260160090 74672153342060062)) (.seq (.w4 153338151788415490 286508547689484546 72412068496607277 249777407479319382) (.w4 135748929241550449 114212541463732906 38632846436270314 9650982667223098))) (.seq (.seq (.w4 166425793014333450 37647293171961326 148130409266223542 343333760933892202) (.w4 294220504885666475 135741941293452914 17111044665712414 18508343508674078)) (.seq (.w4 29066949436440634 266912616563451410 136026925043096506 133354729774588610) (.w4 166422352823918762 2041580527878522 44687638238531054 492729704979074)))) (.seq (.seq (.seq (.w4 8233437305701422 211842854354954 137716440787256358 152636328166887538) (.w4 127307102111703723 374999008723411682 82553014812479182 213714396648900514)) (.seq (.w4 326865022437761706 357827815139509862 152640721923412230 12599889281256738) (.w4 285067135090499598 120122837283047522 98592435737430998 305480212619005142))) (.seq (.seq (.w4 102115237738120762 154742966874613278 42995867494587010 37647293211542746) (.w4 37506551415767358 148130409266223542 312228104537706602 74662996666032078)) (.seq (.w4 153197435774896642 28363262128753954 102150696929012130 179480652119872205) (.seq (.w4 169381537026376294 156856709272374102 4860921692357182 157562685617537038) (.w4 148130409257176354 72273358361536438 375038964820551186 127304679928434449)))))) (.seq (.seq (.seq (.seq (.w4 151790026504870782 38500050381639374 374999188835862058 51871293011070338) (.w4 492591951184446 157562685617538090 137712996153626986 213714396658342530)) (.seq (.w4 342916865506615246 74672153342060062 357827815134004838 326902676292047090) (.w4 187395790522751877 343333168128926250 155026004993183986 135181791666412423))) (.seq (.seq (.w4 108582140035410010 56648576470682438 355161263234288162 342910440422709674) (.w4 203722236853555462 343335028059736766 148274110169939970 157002643468390218)) (.seq (.w4 352095232920914 357687936829686826 65100607231856882 276487057360358662) (.seq (.w4 90144416752796238 203722189609052090 332356378505321086 343339078085189266) (.w4 273383720034435598 276518638471286050 111256238035115133 157003506736630298))))) (.seq (.seq (.seq (.w4 275361333551636054 96760684846584070 343340018806625678 90997623755477234) (.w4 75513494526297666 90144639898164986 119983384037631930 343339078085184190)) (.seq (.w4 247208948344100794 152640721848175582 98025797561651707 68755204532675730) (.w4 153197435774896642 213720353944704398 152640722010971826 135749822595895803))) (.seq (.seq (.w4 203718435969640186 327154983234146078 70583374717854866 327288858314999438) (.w4 17100526303775946 161922549860730266 90144261920990738 203722189609052090)) (.seq (.w4 28084415643325838 231584681697804522 357688847236403582 152636328166886690) (.seq (.w4 116330011955891998 133351761837330939 240174277105618134 121668217962437366) (.w4 68756179609260538 153197435774896642 161963639967258270 0))))))))
def a2 : List (Nat × Nat) := [(424,166841171901165652526899339),(1774,8722067551835561630423739435982987),(2090,393639211113829210547910760960004239096351398666936327),(1203,91276297723372304490348558),(1275,82210534748957991988502535),(2322,986401581514981473),(1964,9335038902878548099151),(1150,555859479056193229110258100060059239720943907906034042105943454420053441651064846)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 342914176831394297 493146143265126 137716440787256366 147848341770408050) (.w4 276482951397054394 20766052136625694 342911045909417586 343339078085187230)) (.seq (.w4 357692764317358722 191446607182500082 90997676442063310 111256238221624898) (.w4 119981661870427478 194158388362416390 152640284027200586 127159939302074395))) (.seq (.seq (.w4 132224522055000262 216814529810999158 249741535991896946 128567241249853666) (.w4 65661011323063922 284361729476330074 360105214542350 29211569417682958)) (.seq (.w4 37648422884544630 238624614441488138 342911690260160090 68752541599730978) (.w4 153344413601433362 357690251752182018 361213241741086962 329398408898840339)))) (.seq (.seq (.seq (.w4 83955536370142794 260155272360169110 114632486069936802 68752318261430014) (.w4 153344413601433958 261420449517736194 65094702606517762 50033553814392302)) (.seq (.w4 148976908640000882 326868741802368706 136164664592893378 361206915172214290) (.w4 37647293208667678 148130409266223542 63690235526319394 162454701793159094))) (.seq (.seq (.w4 261287601888100966 136165171445308678 361206914977045122 326868741802370578) (.w4 37647293171967518 231584681697805762 357688847236403582 63690235526319394)) (.seq (.w4 313074426618941682 65661659946749714 90144459452649166 194152040400889786) (.seq (.w4 136024159365571658 213720341075142682 225005642345678610 311946668074928465) (.w4 96899747210004438 67346464012307950 90144944768092234 117590846735591354)))))) (.seq (.seq (.seq (.seq (.w4 361206914977045122 326868741802370578 24137628157158942 157562685617274886) (.w4 118300774759993162 152631749793091690 30761132452185538 20766040326343946)) (.seq (.w4 342909474010107506 343339078085187230 37647293186251394 148130409266223542) (.w4 213714388040886198 84690366455416594 127301029144896641 115616222617731550))) (.seq (.seq (.w4 1907285630064642 51864347995079270 231584685992903182 238762525660090750) (.w4 213714027291414634 194153582487734034 357827815134012490 152640284013438902)) (.seq (.w4 357723121089843462 204000610908442285 29345039902113794 118295358819341162) (.w4 282393865969405206 135037978744131274 45257567235414086 152640283819970318)))) (.seq (.seq (.seq (.w4 41874739429545555 268175286208758758 292523095033713822 117878111398073938) (.w4 56789313942267830 56368119455747378 135609188024911422 218639809297842510)) (.seq (.w4 201083301572191774 212869374906011061 18366454858585774 76772306340613778) (.w4 219202673274193066 157563394479031186 201047979764945250 118856419155444974))) (.seq (.seq (.w4 56226346816442786 40189170903224578 135041444756262670 133214417315633222) (.w4 56789313929291702 201083344699461350 229057596004701109 337988278960848902)) (.seq (.w4 11752806627610742 268176862500526447 229754175227238486 11752806704160890) (.seq (.w4 237504826167695727 11757715851776082 112382430063955718 81848360793998454) (.w4 127165282495039762 82827274262088042 118300323774535482 135041715439996182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68331372830332998 282393397629228770 90287945794528238 103798572786320962) (.w4 357695152173024850 201089164202544910 325459322362079057 267471599015103978)) (.seq (.w4 43844716363976830 212199334151398 357687923800351186 154606803315789542) (.w4 56368119455747378 151227106640070206 135602109818275054 342907412536037618))) (.seq (.seq (.w4 165441785975710163 192038435391743894 56930399315625694 75227737646761550) (.w4 147011594876061358 117871256736965074 135041758315358134 304666136128985158)) (.seq (.w4 52678146611943929 357485210307902 150101670483266842 49335630265654290) (.w4 242983275825267874 154181348150682066 311672129523749146 31747481393236294)))) (.seq (.seq (.seq (.w4 291961266183799926 135186975604411650 118300323951871662 134197333680917782) (.w4 108870925019188990 56930541076941386 155027061636925006 56368119455747378)) (.seq (.w4 152634481523623486 41734002123904595 290552546865775578 135182392698012946) (.w4 120263621992713706 311665661301687190 127165282495039758 209208804128008246))) (.seq (.seq (.w4 119989624592076490 218639809306103566 206112137004386594 154609062453514550) (.w4 56226346816442786 56789313933611266 343335238324660066 93669797606691058)) (.seq (.w4 354414532689988738 118300323791316822 31599661720210710 135041758396351606) (.seq (.w4 366555446633240646 357687923800346142 31596070998052606 135178999789199194) (.w4 366596437623514654 108299561102939341 119983396923445534 374118734579175734)))))) (.seq (.seq (.seq (.seq (.w4 169662643751683310 60024540974746630 366561936100755394 282394823433585938) (.w4 81558338793836290 158826973817802350 102811490558744290 92678803684002634)) (.seq (.w4 56930034227678230 354730572471273054 117871256560281106 134197333680918954) (.w4 152640283897695998 117033436260699322 307026323586879150 22448361729361282))) (.seq (.seq (.w4 131237710039023626 29345039818884266 180219188088345450 117871256736960630) (.w4 11755645589202870 152640283897695998 21463787720184683 276197336049452354)) (.seq (.w4 32165205623899310 156575264248503054 44408014201229670 135180361277711890) (.w4 73961087223139646 72413533089106010 357686154271985354 135041500590834806)))) (.seq (.seq (.seq (.w4 73997392714602566 229060576866409053 118431822675118134 118858527791058462) (.w4 120263613607909178 58900719987528098 108445143465396294 57211517802842630)) (.seq (.w4 81982101746812482 153203220870928322 135604231599754530 114211970254835454) (.w4 201045506050951726 133211294880958770 103620234200420594 323494946197669450))) (.seq (.seq (.w4 56368420268090190 159106052120451362 195107048862059858 373598806132588786) (.w4 32310646247465194 373342014438573174 244819945698693509 42292699765216330)) (.seq (.w4 198373091418898450 102955999088938474 72692641513146218 283377013778877670) (.seq (.w4 69878755278395194 21051647028300526 318000480517948690 82827273993653870) (.w4 153343958375008074 159107327730979074 218639809306103566 73994562153555486))))))))
def a3 : List (Nat × Nat) := [(2541,120410349306028),(1627,7012929231026999292252566497027781409971105377667394115202155508958208006),(313,36391815348537901072886171776123543690),(2164,23203780696482296817792222654667056288018230370335),(1662,42205585329073992505655128498691883013),(547,675201973269630583303916992405699300786321),(769,5664952830068184193730464734049951187102589070),(1428,5152358503183470786330991681699904),(2259,42041906565848545772079642769750106251),(2652,12756542052239922654848714442804586187348914244342294923026463),(525,345768926069400447671886468118396086517818)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74003650231080529 103658857500576781 153479533347677026 100844052147409178) (.w4 93662518720924446 119423384679156866 91694135271297282 376829157429577382)) (.seq (.w4 128567352934072930 221172590224805146 62006230353118918 34693064390674018) (.w4 72415358684598 83534225607295322 234118798391969422 366280602883008854))) (.seq (.seq (.w4 342910770918130566 119983564393221410 114211970254835454 135180653294192294) (.w4 134199330601508698 343333760861153206 48907752647862443 135041715454289230)) (.seq (.w4 117027879779244102 226097221324023119 150528997031382138 148553201545580730) (.w4 34693296416689994 172614531621650950 50454911455266054 117871256737359378)))) (.seq (.seq (.seq (.w4 372502863728289718 150804816675415373 343333305682301286 296463542849574278) (.w4 336053082498598266 216384710857398777 336015243973830850 70675851838558)) (.seq (.w4 372470810499022870 154885233061595366 206114898683695402 95352880421607358) (.w4 56367118642645514 68189389788743242 85504872802882482 115477104299542466))) (.seq (.seq (.w4 100842535985686698 153197435761002586 357689182225370402 134199867504790866) (.w4 73963685811261682 83534307345213611 372501622436989642 137687987497937401)) (.seq (.w4 14566959565579038 83397319286394438 56649590287435498 118858716740127638) (.seq (.w4 359095341618242402 65375567735755478 125327607758392862 92397217275783514) (.w4 179653124079028110 119418080404245094 118294534177367570 134196856754605334)))))) (.seq (.seq (.seq (.seq (.w4 152640283897695998 59886599572753594 163434516864640950 167693839124071418) (.w4 157699987143984366 28648400642183522 45670279206866094 154604977009164886)) (.seq (.w4 57211509235328202 59045902630324070 72364010442218 21051548465827358) (.w4 101827698404164882 366273279862440834 114210299377814786 118294534353917522))) (.seq (.seq (.w4 134197333680917782 152640283897695998 232714266906498643 53137062819470366) (.w4 70388106200254 13164025534546450 131238212579426354 83390928376892906)) (.seq (.w4 75368504946657606 282257994465610990 117878111290336702 56931481897864974) (.seq (.w4 56368119499785806 154604789180728894 228879729658761526 13170068729562230) (.w4 362197437597814250 357687923767315422 154601864030653462 56226346816442786))))) (.seq (.seq (.seq (.w4 21893297433814882 121530946545198610 125302663452108318 342910771222354034) (.w4 135189273334451490 369900290750096926 365995477405470798 133215018530046306)) (.seq (.w4 282390438286665838 191196724965740290 56367406398769670 354730572471273042) (.w4 117871256560281106 135041715454551990 343335238316791878 344746971569688818))) (.seq (.seq (.w4 226808995907571530 20903041078853986 5284323955222099 131241837529727710) (.w4 204001392612282570 355442755628630066 116182410969025974 115617957725145554)) (.seq (.w4 337846661000530198 345162570889103726 339957311026826822 20902431252614086) (.seq (.w4 322087566959904330 335594650875536226 74100789526858526 106897030913263370) (.w4 342910955625449778 117871256560275718 121530942327689642 357687124968416798))))))) (.seq (.seq (.seq (.seq (.seq (.w4 378062459447086402 251010809465769166 372330626843486382 372357178368658642) (.w4 187957679609023509 119983384191635874 129971575365997791 103659068009678942)) (.seq (.w4 187959646902879818 342918428924119366 117871256559756830 226837085311144362) (.w4 158824469758939729 165053533896647522 21322891446255725 118012307564593886))) (.seq (.seq (.w4 198379357822848658 357413080220633546 106196195612363330 72130881305906090) (.w4 56649590042068594 103656344988354130 155027078791634774 123502182024941874)) (.seq (.w4 85505778802296762 345303394177321054 153343958252585334 193870745779769602) (.w4 65374403839462722 209072460410063598 135043755550905242 343333241168795718)))) (.seq (.seq (.seq (.w4 27630271198859506 346426197534904530 131238169621110130 132226793870918102) (.w4 193587999504012550 176284662971966910 63545057000621954 319830673304651338)) (.seq (.w4 83529810490365962 98456410923535050 226802343043729218 119419197185527042) (.w4 118294534177367570 135611485837921558 121533493552287462 176559837353547346))) (.seq (.seq (.w4 356702482162292535 97182240138532214 14572495739328815 135323018530325710) (.w4 360221031087933518 152493073987867782 189367137540181170 94226022705600626)) (.seq (.w4 57212518530222598 68189402662241866 85503884971811694 159107340648386822) (.seq (.w4 97182240099861526 60312935224117574 21894353971514858 135041217225238034) (.w4 152640721866133250 35541486878041630 232146506521313838 45674312417745482)))))) (.seq (.seq (.seq (.seq (.w4 74805941478556546 123498986636512970 115616261266673130 21885802868451478) (.w4 209069664530933054 201047210984278574 342913562734431998 152633944655465750)) (.seq (.w4 97188625768883742 310119175824969042 152640283806074390 56789313967033682) (.w4 354730589652323114 115475463812584347 348969268136870714 349557370237288826))) (.seq (.seq (.w4 108864108807266925 57494332800173650 121498018400765534 303082147900236782) (.w4 152640284013429618 56789313962315030 349525517954295650 342910388930021990)) (.seq (.w4 357687923800352286 154601864030653318 56226346816442786 119420416904210274) (.seq (.w4 68329899857324183 289815836546500574 292525032183628250 348963840365625346) (.w4 365569334727344178 135038026246589982 125327620455601974 342910955663860266))))) (.seq (.seq (.seq (.w4 357687923800352286 56931636306447698 155027061636925006 56226346816442786) (.w4 119420416904210274 216669020682359707 148271898499550974 253543402218789798)) (.seq (.w4 211443420300454 11621436550618146 118300336642785494 158826973963685142) (.w4 354730555291535878 342907755955818754 347167723585602394 74077479837205))) (.seq (.seq (.w4 50458356211196910 40191778172506314 117871256468652390 56789313962321846) (.w4 56368119455748394 28363279305868862 152633944350467602 336686909183567390)) (.seq (.w4 228777731844802026 293652409551356494 173603220267667054 135047578215713918) (.seq (.w4 342917484031318998 103797559454797078 154606420990821970 90287945794916658) (.w4 323323458 0 0 0))))))))
def a4 : List (Nat × Nat) := [(716,42041723969692751178489095148121759883),(569,377183434387157729095588130079845276814961451581579449),(2646,5192923322390921827258654981759115),(1937,47134977879958592640465889416818061618781679362077),(2452,1066724662733587518656261356480337130064924009939096297489),(2686,23097912532970148384168958570619199517),(2645,167629398005101482855403369654808824537561210269458460),(1335,5132046386344455500090427057905821),(1172,23386847569632149825134315285907529464563182428206),(1611,42041277726969398335729188864764649614),(1428,76776124584428530727223360),(2186,153542914242567268369653917),(2153,21270163144491125149309389693725696029),(2483,85574875051291139072205009922802534129428356803234226493513244688),(1485,76473782548158318233903242),(503,745936171116939357967477628369504230834208),(1254,42041723969690634377433889362229600314),(2466,14881469415602724659208002992109790019350162176314642197030225133890396191)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 153203581863134781 201048890180177218 347174677115375374 349386091256424669) (.w4 121527480473948738 13311162480796654 357687923800344086 154601864030653318)) (.seq (.w4 56368119455748406 119420434271766078 135601491620201254 272085769425719538) (.w4 336726005089640586 154463162416955982 70020867132558654 173606072269081814))) (.seq (.seq (.w4 96766981383064702 119982318896090878 56789313962314506 155027070178891490) (.w4 56368119455747378 119420434271766078 201047640481006374 347132895623063058)) (.seq (.w4 164497855316829726 56656715396228221 56789313962313286 194681975963330402) (.w4 27801037889802322 71908505878758 163899467477493982 21604125759440406)))) (.seq (.seq (.seq (.w4 135039735652192819 64957195019555378 347132895684529642 119421147015086938) (.w4 357687923800352274 117596649219886418 158826986659452498 354730555291535878)) (.seq (.w4 135007824957214978 256221847070124454 342907554061943666 152640283810795210) (.w4 116186409778322547 372923641915185906 117024001371213457 260305364568441774))) (.seq (.seq (.w4 129976888094035382 13310827701931390 117589768666157314 125327620415226474) (.w4 98456337934525982 317296375467059126 159247996401816826 329823520551670210)) (.seq (.w4 98456995048131262 125327620529786398 118293924435797910 117589833313619222) (.seq (.w4 68330986308044510 62700284134623358 158826986707421350 354730555291535878) (.w4 135179021400740098 256258246752937502 70027885167453393 368243518905714346)))))) (.seq (.seq (.seq (.seq (.w4 97885876028254418 365013557474954622 117878111292827770 354730563881740214) (.w4 343333760997854978 331483191363306330 12597231760779706 250839506598036074)) (.seq (.w4 135323100417950426 93525522222752670 117871256524359638 95351381433060106) (.w4 90287945795180258 21748617075164738 97180157088966162 152640283819838174))) (.seq (.seq (.w4 17100941803497398 243832687400524794 237224119922921858 42715170114438110) (.w4 492591979889638 33995106382053382 270991062504375242 118299975917833598)) (.seq (.w4 118857527270771990 56226346816442786 21752559945459554 30198655966449410) (.w4 176566399860546674 152640283820365394 24001344784082127 374713564893877142)))) (.seq (.seq (.seq (.w4 299705586052962682 320815139949970106 359098184898776262 121528927932188550) (.w4 68331639151464710 56648778293642834 158826995297355334 354730555291535878)) (.seq (.w4 135179021400740098 30198655966448898 64961266627058802 367680513305415198) (.w4 343333241231053722 76220178801725682 175149769514616506 260155272390452398))) (.seq (.seq (.w4 135039735589315646 183595552126866746 331511034415613750 30199411971001034) (.w4 282390434196030246 154886345595883266 90285282918732074 76494108482013182)) (.seq (.w4 59605360802465686 56930034227677038 354730572471273054 117871256560281106) (.seq (.w4 343333760861153206 160481310394617102 131241837603523698 103659471651538506) (.w4 230889721927372462 74101343800858714 93663102802926534 102247995164007358))))))) (.seq (.seq (.seq (.seq (.seq (.w4 376124904356644534 117872321888846650 176558767920058794 31036140327078878) (.w4 201043886566214958 343333760861144182 76777399422520642 25122425626103442)) (.seq (.w4 160094994109632262 78182602058568114 57212539995491210 187395292299070474) (.w4 117032947832525118 97181772091821366 348680952363428054 118294534353915202))) (.seq (.seq (.w4 117589833128676630 106901038229686830 54818198862237386 12606482922671886) (.w4 376132385115969106 290810284643517974 45254079808868706 375147000446128330)) (.seq (.w4 348681253028823658 118713744329213046 357687923800352274 115480497338387794) (.w4 343333760861143922 25694651836765778 125330738790728010 155028062458939702)))) (.seq (.seq (.seq (.w4 90286408244203938 95916723756271170 326022061929466998 135040607316811614) (.w4 118294534353921718 201047640428317974 106901038229686830 348722789487283914)) (.seq (.w4 129973280336978225 352902960842483406 91694070808782354 343332983437463242) (.w4 352938081035948274 90286408226771361 83114091930125890 65657699920054986))) (.seq (.seq (.w4 68761384084147166 56368115071256742 364476583447300794 276201326188891717) (.w4 355716276178062514 68470516862486814 152633871627257746 8098363948639774)) (.seq (.w4 123507744101957634 156716920800085942 173888457698250934 364448146489810798) (.seq (.w4 151223786423133026 30612613588783302 348821831640485130 135182066289813934) (.w4 54817657917482302 159107327730979074 91696390087314770 98447713597589322)))))) (.seq (.seq (.seq (.seq (.w4 127165445503779642 152640284027195082 379362024432838162 282540611888680318) (.w4 125337503136680638 133218673628225842 357687923800352274 343333760861146450)) (.seq (.w4 372296483091584594 332214464118718822 102254114634173650 152640270874911966) (.w4 357687176457030934 102255700518937823 234120778392209078 12320433663713662))) (.seq (.seq (.w4 112529756028600934 153203220873808478 357689182225370402 332109946358271742) (.w4 236653718080264913 43987609941383982 71457553056958 331933075242681278)) (.seq (.w4 135047754178174810 115485247582578478 117871256559756830 117167444533520310) (.seq (.w4 332106209736327974 249884588210457153 102249382467930726 352793752950316567) (.w4 121535091493900033 13311162480797482 91694070808782354 152633944373405622))))) (.seq (.seq (.seq (.w4 270993999485314590 343339567643830018 357687124936036594 101270348078615874) (.w4 119426481407988022 117871256560281106 65376225133793706 332073984605881878)) (.seq (.w4 348681785612111630 188485772769825690 70443923085638 45258602441936714) (.w4 114210011562050798 105595248842179418 319268337526178506 220467309414649518))) (.seq (.seq (.w4 104923033932727874 95773589639464850 117589833123309466 117026844433254958) (.w4 54820861984578522 98447980123718490 364865647320434354 342910487507177218)) (.seq (.w4 127167086181288650 176565820049532126 154891817539540562 153203671882343266) (.seq (.w4 299704515598455026 356982544111832722 127159806204516242 212342343767887338) (.w4 8515479367784349 104928845029113878 212306046747089222 212338551077407918))))))))
def a5 : List (Nat × Nat) := [(1593,2832522711299462160631015478400997187770204222),(1164,856075400089150864826421343237160628040116783704271606099340182126609),(2649,10322858950641239550870442146567500984019966959621),(1254,76776124584428530727731276),(2665,190081077624285243430510667148319980945623406770118685),(2124,5131991910030517951280934162768011),(2477,76776124584428530727223354),(2507,189218100017733849649256101729748247863327),(2359,42041277709629168849568133173295407135),(1925,4888602994786697915207914301415569),(2506,345763276464965911114587559897917842481181),(2496,22016310616150439472584460416649157228140907692048),(719,628950013407380846753159585868),(1617,12756505270850364196889269254438185407263550255190512335290384),(1508,807031284766123716217069649995370596818363932067601575007306811153197978760205153016268298008247702854149994016881737744)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 54819246754830225 362613749017674346 59041216850233258 101264748527553918) (.w4 97189700730293526 332073984605883882 201048890476793614 227614183216719390)) (.seq (.w4 212306467934637366 101264748208007298 117871256468662058 127166785443276726) (.w4 201048890476799198 101300465455533838 68760122240075649 57494014972201398))) (.seq (.seq (.w4 214838819051866882 125336648376978266 112530641008010082 153203220873808478) (.w4 117167547612729770 98447868173026138 135047724100684478 127167236498197310)) (.seq (.w4 201048890476799198 361101868959469326 376836116403130185 118291398724355334) (.w4 25125770559720622 99301402849775278 99330140618557330 23442612334431917)))) (.seq (.seq (.seq (.w4 118016658443406654 231303370080845830 233980277251445122 153203221059407154) (.w4 98447868243153322 117871767827058046 152640283812505526 296463542860316818)) (.seq (.w4 118297003640816602 116180577007766490 358110196482900750 91693503815681666) (.w4 96760027630079234 194711176397260722 123499141150474482 34415085697695934))) (.seq (.seq (.w4 365014176100581398 118290724426682114 135047724100682342 127167236498197310) (.w4 361070644391912670 201054143216422670 129940657078735090 365014175970044294)) (.seq (.w4 21614223327043418 101264744201129342 28359525483351582 135606705555580598) (.seq (.w4 117872304709379602 75373958591522742 152637431948840310 343335775407640834) (.w4 57070797484656194 295619607819228059 240590738529786938 147849252243571606)))))) (.seq (.seq (.seq (.seq (.w4 120795292712240246 343334491000211598 101686003208229106 57494332800173650) (.w4 7397644429788766 36528304137118242 343339567754715346 357687923800346866)) (.seq (.w4 359518426004786514 38635960316660946 219594448011598 32306561700929658) (.w4 343334491154620562 148137122263141666 115337896058234858 217479993310642234))) (.seq (.seq (.w4 114631799050675678 308571558203036570 278595766036139246 38632799469636954) (.w4 117871256736956474 152639734082637930 56789313962321846 121219545313257314)) (.seq (.w4 125156200742461994 192713828707017258 176557728275046130 112662711182497150) (.seq (.w4 334613856423846098 325319435388004330 103797220152381682 100558668502207306) (.w4 307487053202785890 132654491090751133 246079788329541754 41869404933399114))))) (.seq (.seq (.seq (.w4 133634757194482850 70725644435947854 118009498645368202 84803744898553890) (.w4 11758922651733626 125752615999704358 278600237325166486 133632772881195562)) (.seq (.w4 342908116877250286 334607040134188322 325319435388004330 343335775407640818) (.w4 56931636273546974 307485773579486798 137152120600731373 312798450351410914))) (.seq (.seq (.w4 307482363378214430 235251913894205873 183029634314867042 42996846894193114) (.w4 351953261364206 231584686027374606 265923486433745978 255333098981888106)) (.seq (.w4 185847961533613114 123366637213253782 69457530431540878 67487656564820158) (.seq (.w4 32026714487458066 117871256420945162 325319431093036326 68330561208520946) (.w4 56226346830989974 38642905243258062 56930541315104894 98449835542251086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127017415168165702 181728075667154462 25410536217713474 292524332028859306) (.w4 15137326619496178 128426512457344022 114069695024271018 212448433492135178)) (.seq (.w4 222446563582347142 153343958275132630 147849252080127266 159114702391283822) (.w4 68329938537615666 356569252266182226 98449835354033358 127017415168165702))) (.seq (.seq (.w4 206497873617692190 251573717488437174 120261843929867226 127018845329359586) (.w4 77063651239071430 334607040167088390 325319431093037034 218646603961538130)) (.seq (.w4 101684920640022046 56368273979541074 57494474574857790 119425141555922526) (.w4 112662887276118755 343329895377341814 296006916065798070 296083163477510238)))) (.seq (.seq (.seq (.w4 70864763585371885 56789314069274846 296087316645742170 133076205342625301) (.w4 359524829982826718 56789313933609026 293091494501263202 207099171026735218)) (.seq (.w4 265477051505774186 70375403881718 359238114830516358 246510638219599998) (.w4 25969564886434166 343339567638053962 359518434566934770 56930541056890450))) (.seq (.seq (.w4 26010633660073550 278592407520742881 108864108977785986 277369230694221394) (.w4 134060847954206445 343337566100066042 155027199218754854 357688984734344222)) (.seq (.w4 237223338275930851 123357720696661470 69453965754705390 98451639326018774) (.seq (.w4 127017247574394110 147848341756645102 68338528372854894 38643266071496274) (.w4 122627964169553582 341081158076671402 47365404178584630 244676016894051526)))))) (.seq (.seq (.seq (.seq (.w4 54536887028616314 209208804147142382 118294517174052334 218640204455815094) (.w4 68329766488450590 38643266071496274 291961266183513583 152640284012252870)) (.seq (.w4 56930541315106742 340489596140848718 133604096409535062 296045410715375418) (.w4 342917316683442146 359524829773243934 56930541043910946 182019184252749390))) (.seq (.seq (.w4 184860136323616062 494430509534606 120828951390916878 278600911525579374) (.w4 54536887262448366 121955005924837682 118294517174046074 218646659791660982)) (.seq (.w4 94366571235190302 341651078500517458 4856094206371311 340232893246803538) (.seq (.w4 60593254958434234 207103716275195226 133634134363409134 246509800697695982) (.w4 38642866620662134 118294517174445586 147849252303473942 72974472995481578))))) (.seq (.seq (.seq (.w4 341686262872606290 108869838383680973 192040173929727894 115621611773332962) (.w4 176559863050471098 246511037492956622 342912446017511978 295621179608730902)) (.seq (.w4 56789313967039982 334613306526082914 152640721928923114 117447496833541662) (.w4 98447855287868238 70440223212765782 246505527057255958 147989981188531730))) (.seq (.seq (.w4 155027199218754854 68338966398051358 307728838449077627 126845982599743778) (.w4 191198198091552882 153483162770546042 334613856455696594 325319435388004330)) (.seq (.w4 82263104533762290 56930541035785238 230432880246982222 120267341383015534) (.seq (.w4 278593592675337290 36382013176745474 137152584666646834 25976492760305378) (.w4 117878124389671458 155027199218754854 307480885763580958 0))))))))
def a6 : List (Nat × Nat) := [(2677,7012932626939239199873047679248610485595985978210987728584573776860266524),(705,3334899634555109908792751890173643064840891973652410015801),(1428,9372085520560123379788),(1709,11693429364763502748043342411890818715948620701725),(1254,691495811368205972907676038220879860301840),(2100,691495811368205972907676254393662376984604),(25,102852773342923796827829131410778443658086351469785052201800155152),(1321,82209907559649590259220497),(2552,601661265993928833177702234307847027802142),(1970,23112715659280541510139638399261871411732851146780),(2103,314470925711964419699031515165),(1751,50059252455005845855375475976790699077646875344924),(1293,563543991436412729876512794863122732269596),(2184,5664952830234520210126677124549665607301726266)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68331373040052149 307487053202261586 308848690926256393 115335340229329230) (.w4 13169354375005258 292527647977940439 9360316643351610 147849252218011650)) (.seq (.w4 31596745211711598 149541705580584327 193587969555897670 148129803776757082) (.w4 38632502937981238 341676401590207278 18225773332207009 265782748911698186))) (.seq (.seq (.w4 128431005017899226 12879342211370222 16537619420089558 323628712829718122) (.w4 148136684184997242 357694254806798442 56789313962313438 115345253042825058)) (.seq (.w4 118289921263866098 341685902069147094 67630258141207677 195698172731656942) (.w4 77059575487337854 25976467183045762 153203220764492590 155033315029093666)))) (.seq (.seq (.seq (.w4 56376279887848478 101684920640013886 57494332800173650 11023135901025886) (.w4 7819522695561222 300971952980303994 115479629664034962 221587036275590)) (.seq (.w4 70886549952386 226948183184711802 121387198252253538 343333065045384126) (.w4 325319435377774850 40180872930070770 342910500630891798 83529999409915427))) (.seq (.seq (.w4 343473278711960958 343339567568060714 325319435349593378 56226347065479410) (.w4 354730572471929734 71641448162798 176458828157228162 75088584684539457)) (.seq (.w4 159248469109837038 311666090797369674 292523387254410574 774212969763782) (.seq (.w4 148129803639266150 96197395782897770 56789313960348550 57352281092590086) (.w4 127017565459778250 307451469461923362 121386141722544986 153197414299933630)))))) (.seq (.seq (.seq (.seq (.w4 343339928360257090 175118258423797330 66926132632061862 95351381433059222) (.w4 123321562452395586 68891118781136922 73678138994264150 184717977198067858)) (.seq (.w4 74384274569108326 72975963544422294 98456844651398738 116329960275380022) (.w4 343473716595592026 121386141722550818 153197414299933630 343339928360257090))) (.seq (.seq (.w4 134585861777462866 105908630087607194 57494474533570114 50460906118153822) (.w4 37373003720890806 24137220134993930 134616161423660202 114914111325541538)) (.seq (.w4 132091876064169614 67630648901175174 184721482077644902 60593323460329582) (.seq (.w4 118294534177364926 359524125426258026 152639734082507178 68329869577492550) (.w4 56368596102088274 57352281096914494 357687331075204962 125196477878044470))))) (.seq (.seq (.seq (.w4 201052884789831198 117315320267833455 13589064219301598 70508503829718) (.w4 36521436483231122 31602410279212346 64950469108498902 342910710869461706)) (.seq (.w4 117872321711646238 147989981006735286 66922391604897770 354730572471928478) (.w4 307451525498080514 278736476891616850 193586964366036322 343473278524268270))) (.seq (.seq (.w4 155033315237111278 357688984734344222 56789313960348550 354730589652323114) (.w4 239752725191434786 324189206278905978 36521436327775878 122373795296512094)) (.seq (.w4 274933035256190334 343339567848820474 359518430299492466 152635941785112886) (.seq (.w4 56931417250277302 57352281092589134 123331651564545890 341081222501179746) (.w4 192886292029576382 43700435611753186 244683004805842118 118294516962100298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 218640204455815094 354730572471928542 342908262653691406 343333206971059738) (.w4 28218388450019471 778542498906354 192888259235224030 41730097681996858)) (.seq (.w4 28500022144336274 320814688978279734 359093765393419462 125187978083768442) (.w4 118294538436282510 334607894860598550 325319443977938922 56789313929285874))) (.seq (.seq (.w4 354730563881731854 44966737829367042 308148607053669906 77099875225767662) (.w4 64958247282613049 292526689935755978 21892047563325814 152633510532423022)) (.seq (.w4 148137122263141666 54546602255124034 127026047970378762 77025702214312502) (.w4 308148607178966698 233037012323471086 126322197593918877 192886292095116766)))) (.seq (.seq (.seq (.w4 42996636324010582 36382013209772046 28640871420462606 343339567532541002) (.w4 147855647286825202 354730555291537518 125758349792151695 309700602265114471)) (.seq (.w4 261701361783080054 27910410245309318 7812560736288774 148133553307977182) (.w4 132610137876794626 242001751527070114 131660790094569958 41735298989762022))) (.seq (.seq (.w4 40184730024869890 343339567815525254 334607890537712930 325319443977938922) (.w4 56930584263069938 305931665211983438 116604872500384961 17106096703472426)) (.seq (.w4 176418927966360990 126312155670718802 235109505808007190 117871256737359378) (.seq (.w4 159114702391283818 357686162862706930 85226278720472074 116744201329776598) (.w4 306318654658780394 342907322065682830 260471820123711006 53135469443748817)))))) (.seq (.seq (.seq (.seq (.w4 260434724383687870 127441689127496018 120263613442630134 278600237278103386) (.w4 210757354564814802 44123038767974542 147848393087062274 155027199195549806)) (.seq (.w4 218646603961541662 74381804936308254 56226346816441366 291961669845846170) (.w4 56789313933610242 341647363635750754 311701850773070370 77099436891117413))) (.seq (.seq (.w4 5281562372279717 265648827702517126 235805968871129574 266212490721689622) (.w4 357687923832333854 38632502968389746 18507433157133102 118294371053666318)) (.seq (.w4 285767974918856079 343339567652081234 182329321629519106 285768842623261270) (.seq (.w4 221171649509525270 340102528052041478 147989130784999770 155027199218754854) (.w4 108862335023129630 114632417337739158 60026671326498002 342907764405512118))))) (.seq (.seq (.seq (.w4 494026505781774 84270181210463018 16541725296627281 342910869780369054) (.w4 221172868466451998 296048546037306430 278592403284493566 47366288774203738)) (.seq (.w4 244672138555360454 147989980978947614 64811346459952862 56226346816440318) (.w4 69880821192533858 28640141490456234 166572559776065042 136877062462313434))) (.seq (.seq (.w4 154885276035384842 54433747740068502 44966591769287501 54403163297092966) (.w4 60027844027419930 342909241964038082 147849406731986462 359524125591408750)) (.seq (.w4 152640721928918610 57352281051301442 56789313929284630 10488921167734626) (.seq (.w4 343339567568069174 108343597430672674 44966591769287501 342910779588412426) (.w4 8735027439134 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2184,5152358503183470786327140639440954),(184,2576106207235055517779554361122828),(2421,38386973787924936565956625),(1889,11693429328011843802694280294144556183787101462540),(74,2576098779594856775547247124652063),(1253,23202765913204504876753599354474356822387126960134),(1244,4616815078327064247343937808521171129311789086),(78,35352568838610749761328750654980373977806973009950),(2427,5152358509833263896601886079066176),(1655,2821370975078041270282959543642489397191376955),(1497,594271670977837022068559380508),(2142,2596462902913208872817863644413983),(55,23202765913204504815906369939019465686741734907910),(2214,345768926069383108955550100202568823873600),(2418,164565522247630926879616916870181183630654084624705133651180060684),(386,1030208561754430385392635386958762567060075715141602270480614272682247742928199752),(547,1557204808520858917478860252522954876933391132437127110715),(769,39881282216479286236494374425435004959),(2033,326704306473560717987822841078260359979038)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129381671198203845 212592108879414058 8515479202365454 156574942108255278) (.w4 246788569788252182 14145391050562618 341362362399784962 359093765380312262)) (.seq (.w4 108306231161328342 119842672319860058 70444831930262978 77057294690748742) (.w4 342910388918882914 119982305968197894 159114702391283818 152639734082900278))) (.seq (.seq (.w4 108870925019195318 56931451576977994 56507830358181454 341647363410044770) (.w4 195669805652058658 2041567631189462 195662645896488466 115625048770026862)) (.seq (.w4 340100037019635034 97181784946974446 343339567602407270 334607040134188322) (.w4 325319435388004330 56226347065479410 354730572471929878 360227903036623879)))) (.seq (.seq (.seq (.w4 192886429468534238 43700435611753186 44973094330631366 340799549692380170) (.w4 343339567566619438 147989981016952098 57493448053295606 72975963544421982)) (.seq (.w4 359524739521644114 108300106815178426 193166916778895359 120549748454922474) (.w4 60590098265083382 119982306177389906 68338528372860906 115485934713505362))) (.seq (.seq (.w4 357691437074287342 121958068236101631 343339567557322198 31596208462404975) (.w4 125754827837080830 108308490463288686 342914000986379578 147848341579441694)) (.seq (.w4 59604368762671214 307451868830172754 34551359624685038 11761052836371302) (.seq (.w4 115335482093928662 243968982887662666 44125194786898518 38633314868465202) (.w4 118294517174435898 117172869298588950 354730572471928858 342908262653700074)))))) (.seq (.seq (.seq (.seq (.w4 156715967145878171 220752276120310111 1201042731375134 246790661222371530) (.w4 12174954798718902 36385152740953546 343338481024275483 18336288161861874)) (.seq (.w4 14567766727786502 28504570534633982 64820078393366406 56226346816440318) (.w4 359066935749053698 341364303600354986 191336118092893362 66221689224891514))) (.seq (.seq (.w4 70444831930262978 311667018491562310 118294538649275578 359524125400173846) (.w4 325319443974132138 108862489832919282 63544709064755094 36391466257548874)) (.seq (.w4 311708817210017022 126172337291337065 309561032846153842 191191935933160142) (.seq (.w4 137150054934580630 307451469562318586 56789313927972510 152640284013438818) (.w4 148137122263141666 56374045575321170 102253411072018530 314343195464240394))))) (.seq (.seq (.seq (.w4 342910951387628662 357689001869125150 126884438682543599 103654889195899186) (.w4 112663436843357566 152640284013438446 289401887681882038 69464307870796010)) (.seq (.w4 233030754556120498 81845547582687513 29347767155624154 132089243293650182) (.w4 20621626224086594 16825403665878254 343333163855317982 9645296325823766))) (.seq (.seq (.w4 270992029159850042 195277923318172206 352095082843346 137716440787256362) (.w4 29382560751882354 129693179685314921 56367441017636738 29347204508488914)) (.seq (.w4 115477104299548182 343339567641863662 152639734273084694 20200607952472622) (.seq (.w4 352185205850126 137716440787256362 59888313268506738 307134811106256822) (.w4 29383054653720078 38073272384689481 120263613527166770 81981307184683298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 32160811948510906 197106831828388146 312790294375632598 119983367034709522) (.w4 37647293186251394 37506551423238462 148130409266223542 210650014802054434)) (.seq (.w4 81983330083481001 281689937875641722 36387880224493066 127441667842180622) (.w4 147990126924994402 44688767814932550 37788035270122114 37647293211542726))) (.seq (.seq (.w4 231584681697805482 118294379543990654 210659261764931690 56370232489088537) (.w4 188949872853328582 86071275723229110 129838929493298754 36387880132748754)) (.seq (.w4 134478731238508046 359518430309978374 44688767814932550 37788035270122114) (.w4 37647293211542726 231584681697805482 118294379543990654 115476288219844714)))) (.seq (.seq (.seq (.w4 123186254083459822 340665392162611742 133634327610590218 105908170674735334) (.w4 90425814167784086 56648559250966814 68189389788746674 75226796927558646)) (.seq (.w4 334608053779506718 325319431093037034 494026688106738 37506551423239214) (.w4 148130409266223542 201044681221803298 357687331045575890 198092061853452226))) (.seq (.seq (.w4 116460900856565330 16825403665884150 133634224557721966 117872321889248786) (.w4 157560396475079298 98449397263175498 122899989950179254 337850642328528298)) (.seq (.w4 340659048550436406 239888713235372630 188942210628649870 152630985408059234) (.seq (.w4 343335775409344622 342914176831393994 494026506437830 37506551423239214) (.w4 148130409266223542 59889936793668898 217203556344341026 241859175598329046)))))) (.seq (.seq (.seq (.seq (.w4 342910766702338790 238765807189829150 231584685992903230 118294379543990654) (.w4 357687185062563946 125048520727500643 152640283799005530 299003220531718070)) (.seq (.w4 343334868960349670 118298567341969650 285384962593853546 307726390493253333) (.w4 213852664456350750 109178002288609082 343333164012867045 125719528873857266))) (.seq (.seq (.w4 192711234547292462 226801054761289738 115477907466291506 337671341441746754) (.w4 125049216335546750 242149244792150318 210620972146295818 109145446416189378)) (.seq (.w4 343330930669592494 155027199218754854 357687124968416286 43005767602734326) (.seq (.w4 231584685992904002 148135588978299262 341681572853124386 193588102570646133) (.w4 56649100459841082 112667268183295554 119983367034709522 120374446112969014))))) (.seq (.seq (.seq (.w4 98456174847526842 281687927711270922 36387880019760570 121956354482446874) (.w4 65657300422565806 38637519465287034 152639734273085550 151232909014149046)) (.seq (.w4 643783607780598 493893326275634 37506551423239214 148130409266223542) (.w4 126987720851787042 342912656484407602 148130409261639198 121248608511500827))) (.seq (.seq (.w4 152639734273091102 285384052154902454 126877966257165889 153197414286560778) (.w4 125016193391208374 56653760700680518 193590533510203058 178110217256897750)) (.seq (.w4 314197557299061150 343339567635570606 357688984850075958 231584685992902794) (.seq (.w4 118294379543990654 285387763070341226 342916436153929097 195666412582807070) (.w4 343339567649331918 21893919198908658 314412534 0))))))))
def a8 : List (Nat × Nat) := [(2033,39880896786323329832497903754451312670),(547,33234188860307303339504282321914650653),(1883,326704306473560713756582458912411075698717),(2205,2292152472783932131844292843118604),(1111,84630415579556811005657095),(1286,12756296836490024865051509665764069324609561243208728344428560),(1217,5040545601557998753925495986683713891528065064),(2184,628950012595638523721574785088),(1655,2687521583457345196008853130299036855588880408),(208,39880896830884939305426667647745458240),(1342,42041277709635214696295465006624358428),(2427,42208120858078992681623477810580947002),(1704,2821342388201735395141733359885237150032543773),(2182,2821342388202141112659960193271387544906842140),(2027,2821372336207508904510749381881893871495413818),(1424,42041703640230845718979369363132637191),(1611,4868273532881755116981476221239303),(2398,39880896741747512529484422447414607889)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 343339567845018977 133637613322675579 200487473816346930 342917316634288046) (.w4 357687936717235742 201048022854995786 156571420295734767 116460942926123390)) (.seq (.w4 2041567792141418 217193802156410102 114634504759740046 372465565254519398) (.w4 152640283798997810 40185974513706934 217231841656376858 119416431297629670))) (.seq (.seq (.w4 18511637913740830 11189779228459638 157562685617405962 238761671056756842) (.w4 117872167078929938 285383940373555126 126736266564408845 29352500255722910)) (.seq (.w4 110133588494624286 69459759521400718 128426722786084458 190387295584456298) (.w4 343339455936007737 198654719808082162 177401324325637538 85504872802879374)))) (.seq (.seq (.seq (.w4 155308545154295326 122830775746497262 339252798826809229 122797364977274466) (.w4 65375567847950274 116466995575724062 378097329368929386 115334434020197166)) (.seq (.w4 154886122235831838 44688810747826494 28078277831098894 231584681697804562) (.w4 50457965273354622 342914176805706402 118293456135720778 217272206027851430))) (.seq (.seq (.w4 132647683721073585 136867578985257070 40189957037163998 31775999997313926) (.w4 141938101498220485 141657047427911634 141375164429045718 141093702336974818)) (.seq (.w4 140812235949936618 140530769562898418 140390049395183614 139967849673854990) (.seq (.w4 139545650093297690 139123446217773090 138982721726648362 139263981848825866) (.w4 335170557049635898 144893713289521026 148980344546463582 139686430518743186)))))) (.seq (.seq (.seq (.seq (.w4 127585772678748882 31740192915001230 75227789004572366 63412351093510762) (.w4 56367092868385274 66641238751512162 120263613393471350 372463564736763838)) (.seq (.w4 29350198096235210 143915053475106782 137997322971582722 343335775219814222) (.w4 145738451818581166 44688617319502026 144190215015043382 47359515638829318))) (.seq (.seq (.w4 53550865609850894 6825937871372298 157562685617143810 342907412325404778) (.w4 114634294407792026 156581371510460262 217237021460598602 138738114793383406)) (.seq (.w4 117451243020813793 128434024421985478 97181037512428782 237220426431405894) (.w4 125189958050186250 147990144397283054 151227089432809790 42996455891862774)))) (.seq (.seq (.seq (.w4 53551763223414082 157562685617405962 17106925653921898 148130409438845570) (.w4 285347085259181334 115481244874512414 138699799390127938 48349895463118774)) (.seq (.w4 177403415964353402 85501823376102926 237223432853588058 125754827853988874) (.w4 151226947538069022 69879687308444918 68052436411257779 59045902629930562))) (.seq (.seq (.w4 65375567804961714 59892509543698278 155308545346441474 156856713360253982) (.w4 47359476979269650 211842854486030 147849539948839974 238761671056755970)) (.seq (.w4 307445246255900178 357687923877417074 166422751334599970 121393009459501087) (.seq (.w4 138736637358056978 179098283066067841 120544779140270406 144224179424660842) (.w4 102248257254918617 126456488134641990 116463799942319566 302802141688960090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112664759656448054 153203233966853990 357688984850081770 231584685992902794) (.w4 118294379543990654 203158564211888234 117023975442812166 48349896424495006)) (.seq (.w4 188099684139074426 71989602654562314 78010323291539054 62419449117608726) (.w4 117305566397142278 67634093512529822 68048931497386978 128426722863547970))) (.seq (.seq (.w4 183313698984231298 97180350255141830 342910710864219754 359524125431113246) (.w4 152639734082900394 492729531699558 37506551410263086 231584677402706606)) (.seq (.w4 239890624599626110 98449397235387670 224411806267058102 90152121668798790) (.w4 193587578573358666 302802141586066646 112664759656448054 65375567868663782)))) (.seq (.seq (.seq (.w4 217231021360875186 155033315237104962 4858928856376350 37647293188080142) (.w4 231584681697804522 239888588785127806 137722097265869286 118300774731812978)) (.seq (.w4 121106732776065499 220330776572661086 183877082734725502 198796781347610398) (.w4 2041872576350350 44688669030681806 37647293184671882 37506551393092382))) (.seq (.seq (.w4 117168471065696694 265115783754482150 342913816299507081 121357469702759966) (.w4 343339567655885518 80997154316390403 13585104016313794 178108885771947246)) (.seq (.w4 367396327897375134 343339567644216954 37647293171967926 144190068829919670) (.seq (.w4 183349373012873034 121105564405007841 116463954628122126 242149244946025834) (.w4 54536887211596374 226802862743032922 88743076293318630 17101144804368302)))))) (.seq (.seq (.seq (.seq (.w4 147989066360497646 152639734082900274 238762512787777462 42996455891871250) (.w4 53551763223414082 157562685617405962 118294379702062922 283350175725457514)) (.seq (.w4 161499272282441738 314062966026210950 106892650290286394 343339567655487306) (.w4 148130409229652210 285391357727675986 129271173416822729 72136516380727414))) (.seq (.seq (.w4 71283600164979502 282250753148520018 100840731995875674 153196400441761414) (.w4 325319435574644846 18508343703965938 352137961209870 137716440787256362)) (.seq (.w4 285345779616649330 238771575347678970 342910500485014050 2041567896048387) (.seq (.w4 266064387273951211 221169334500529178 306317035458863762 112380931131639386) (.w4 372463564870322130 310961656039540538 238762512756707570 37647293211551250))))) (.seq (.seq (.seq (.w4 37225067823825054 148130409266223542 59887299683749154 307445160304125878) (.w4 343334327798268938 124169079893861870 183880252427937194 2041872576356126)) (.seq (.w4 56367402247465334 67626444129764938 161076050526668738 237920716341448242) (.w4 285345779638406970 147996384807159462 18517444628907254 352137961209870))) (.seq (.seq (.w4 137716440787256362 147848341575246370 343339529001571922 98453627730960303) (.w4 60449871798404930 137152210836984290 178110217270267118 36521436492274382)) (.seq (.w4 341648961142727394 231584685992902794 342916272862073214 118294534176712222) (.seq (.w4 201048014116693942 10489768558502435 293508536653127818 187535003301908086) (.w4 56930034298462038 31632483579529522 0 0))))))))
def a9 : List (Nat × Nat) := [(2398,4868273532881681330032120760475676),(1704,314463973687466804089553502215),(156,3390121637597633647863328072038742503584931856),(1352,10647190683336038678827244670441188971357552084329449209970712),(910,89726946675303326084774820546863235096),(1543,227507213036115811722252207845012690789110605007790087),(985,4056957341695059733943036074786823),(1024,4868273538926900723888685962493959),(506,279803768650382339762328690717),(2184,76776124584428530727395392),(224,394198293963305647935920257743604398496582604725452424618843966418900404835735397813937610756)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 342917715872259821 359518434566540578 357690462318825782 112664003911814958) (.w4 307450120867747510 314346136351647262 343335775393877622 132510919007052519)) (.seq (.w4 183879767164784206 133493521367893402 83530227004804594 90152121674304774) (.w4 103656344893720138 100840710528372102 28086721792641882 492591963898430))) (.seq (.seq (.w4 157562685617538090 31602852676044022 297452854310931586 342913562895783606) (.w4 147849252080526878 357688984734344222 2041580736520739 286052903181161830)) (.seq (.w4 117871256737359378 155027199218754854 357688984734344222 30891987246883362) (.w4 342910762408545246 357687923800352286 307442716389215570 130537501766878083)))) (.seq (.seq (.seq (.w4 339394863723384230 183878362669190710 44684678905403738 118300336854733002) (.w4 307450971273497878 56789313962313438 56376279978412646 292527544760600126)) (.seq (.w4 122907085358305394 76915157073074294 117454369890699538 211391897607910) (.w4 244397849257246722 106892121959504358 119982319062683238 68330561142722666))) (.seq (.seq (.w4 72983359478760982 342907777290407118 31597398126560330 108863885650493818) (.w4 56372989853632082 153197414297175614 172446681405263034 54820840188356058)) (.seq (.w4 8910140522431290 352129343886758 231593383336148994 65517787069485442) (.seq (.w4 31604059554389342 2041580527878522 118300336854731982 307447178810822762) (.w4 56376279978413186 114635359479465534 354730572471929878 126884236814091139)))))) (.seq (.seq (.seq (.seq (.w4 129698986581466463 87055527610979751 278873397105724530 230038953291883970) (.w4 157985890421771526 292530289249816954 117871256737356474 147989981006728530)) (.seq (.w4 155027199218754854 117590829600154654 56930399347739058 98449517714671182) (.w4 307451508019374006 43418977639931206 18226533422269602 30899903840453026))) (.seq (.seq (.w4 264517941348991566 343339567635563394 159114702391282978 108866582906605878) (.w4 307442716254864978 56376279978413242 153197414297175614 122942573533629571)) (.seq (.w4 126456539876104018 278309175961655378 118300336537272698 61860261795926326) (.seq (.w4 54818984786725766 56376279978412646 153197414297175614 112661281018282790) (.w4 217372801600692770 339108251771537002 308852324468594514 12597231687376174))))) (.seq (.seq (.seq (.w4 117871256737359378 103800033325814070 307442716254864978 56376279978412646) (.w4 262867119089714750 210089744979398101 41736085000625489 14707623762789438)) (.seq (.w4 262976043613233274 274516492084118094 112663935015125850 152640284013435838) (.w4 357687923800346882 117592307216486514 54828077231834690 152071929703014946))) (.seq (.seq (.w4 260582943889365550 118712735034049790 13300579562227222 82967092362518139) (.w4 53276257249496734 288588943784739082 355436308802504866 98451729355311030)) (.seq (.w4 133634134366422854 29063470558551674 343339567638052922 117871256560275718) (.seq (.w4 155308674195465510 307445701391492126 62700284134623126 63544691884361894) (.w4 116323032429168202 133603078784616110 115484448798220842 69456293739011375))))))) (.seq (.seq (.seq (.seq (.seq (.w4 86066791738705790 153337309757770718 56789313929283874 60167000754030350) (.w4 62428033936755438 97181342452485770 28931932961317926 119983388509146374)) (.seq (.w4 68330986268992034 63544691884362246 98447709255697994 56789313967037790) (.w4 334613306526082914 152634661769127914 235771361389913630 235109926584386822))) (.seq (.seq (.w4 21745052241824982 342910706573317418 118715668573005342 235148074420733462) (.w4 130956235084993169 117448945467071798 67635321886671466 69033720371023574)) (.seq (.w4 98446755939296294 60173293073145182 334608058251421202 155308549454768106) (.w4 357688984734344222 68330986308046094 56368119360718418 56507830358181438)))) (.seq (.seq (.seq (.w4 114640066672535394 274512449495207042 118300336854736614 125721783731686678) (.w4 194999699423044138 118300336780025134 359524125426126102 201053430076871082)) (.seq (.w4 108869829932028146 112671184946398802 123920120977071403 286754825384822758) (.w4 60176016041643246 25969638184390182 13308070228076438 343332622570429734))) (.seq (.seq (.w4 155308545121389858 61865041933706270 56367561014969938 28360277123728958) (.w4 53382714412049938 228072300441436166 301539519923821242 147854070935389302)) (.seq (.w4 306069774122291310 308007736628416013 259454952157806782 33707953502231514) (.seq (.w4 36382013226942466 343332992051511914 342907755922785814 340943258415235930) (.w4 235918175974919438 24145780004816282 292531302888178146 147989981006731962)))))) (.seq (.seq (.seq (.seq (.w4 51722166468051578 157564403785073326 114916177206910638 359093769688916894) (.w4 125751052587440250 117871256560412190 159114702391283818 152635941785112894)) (.seq (.w4 63544709064755094 28362179516499530 98455255488734738 16965684817536950) (.w4 235812686430802086 176697336158954034 33707953502229110 263108736641466886))) (.seq (.seq (.w4 148126870100313342 30189056739184750 286092859260312887 286056862910325205) (.w4 112668376229682486 117871256737359378 155308674195465510 357688984734344222)) (.seq (.w4 112704926207649634 217798442451280397 37506551394534898 71642438769078) (.seq (.w4 31033000619352650 225503288304013418 4855750692114530 246792112921051158) (.w4 36522037807618858 2045209876959346 70865011752665466 278315266020677050))))) (.seq (.seq (.seq (.w4 343339567638053242 56931936954159346 217792936450000462 197141647066860822) (.w4 287149022637919713 26389441030984086 133600819349757878 30620769743738858)) (.seq (.w4 119843561398799934 83678227379719598 306747292367785610 1196425473760206) (.w4 342775079979652518 13870290094201702 264517223927971894 342913537023218586))) (.seq (.seq (.w4 119982305968203294 334607894860599410 155308549454768106 357688984734344222) (.w4 108862717243624718 90284831852268206 54828077231834690 122058584421900834)) (.seq (.w4 215404010997882874 121952588012391258 120830046830659258 77064175397053914) (.seq (.w4 155025953663156602 357688984734344222 56931481647385870 112662032648570446) (.w4 77089880836473638 0 0 0))))))))
def a10 : List (Nat × Nat) := [(2233,6125782928913138025355737714655239),(2184,9372085520560123379776),(1977,4198800497793712330640637714341917),(1879,691495811368205972907676101271274643505180),(1385,691495811368205972907676173328868681564188),(1492,12756548227126724806374950959033240220733260064732253146824732),(1950,39879416019370908599644906368226664477),(552,4861906859581321979557161791474022998121971764),(205,2832539042360386428563866420859407518671290396),(1620,34396573677926091412608112402964520992),(1963,784732757827617443978831884770844977057037458979019735046),(1869,326692176030686483248291072972362468515885),(2032,5152046505417274665183557905244191),(800,5152358503183470786330991682117729),(1547,314466089750377500956078587935),(1602,281777728713750643507145905736617640042513),(1400,298120587611567737162766940315762299453469),(2179,410082746860891436092280248851642928077268234893787164),(1340,435582533607646068385747363188770441691142),(930,5152358503183470786327142652977210),(547,345768926069383108047601275807247251234845)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 77098341674454665 250618941899608921 173181175403318669 351917643985000866) (.w4 103796167872030170 54828077232358994 342907755841788882 340974870314945858)) (.seq (.w4 24425021599056949 48351760591688062 120967597148406394 114914111417558038) (.w4 67771583958026570 340940094097400638 153197435498070330 154886461707194474))) (.seq (.seq (.w4 56368987194200374 54819336983348798 117172869020980538 354730572471928858) (.w4 64953316642596842 195697829372431714 342907755841788882 130964962540589298)) (.seq (.w4 357687923877421602 158126626671398178 33707794583591678 79295847399942) (.w4 148126840246574406 263112455240648214 250591123275581582 112664355921920858)))) (.seq (.seq (.seq (.w4 117871256737359378 112704926343833526 71732587208825 30760566798754858) (.w4 13300871645171826 266775671448109646 70375333233854 33707661538171646)) (.seq (.w4 263677175712653434 29062353760227442 284933500362785358 185848657434971970) (.w4 211884079339741194 76915440493332406 191897624885399234 175292125925023874))) (.seq (.seq (.w4 154886461707193622 82264684890760222 56368596138002326 38633327466186302) (.w4 72983359478759802 98456698622510674 127862007811212970 118293709522671298)) (.seq (.w4 175334203816224274 178816722153445101 120268552844155886 204988053828342646) (.seq (.w4 153197435761004166 159114702391282978 357688984850075954 56789313929284910) (.w4 105202988437539478 134063283176932962 168644046197034498 256082269152550818)))))) (.seq (.seq (.seq (.seq (.w4 56084999400530654 175298418151588458 307726368763085178 343339567655488478) (.w4 159114702391282978 152635941785112886 103797220105594806 112671184946398802)) (.seq (.w4 44684154917524343 13307584889684234 292522919046087754 148126840029519174) (.w4 12604958304666463 30332779387620914 292522919165104534 130816128961813830))) (.seq (.seq (.w4 152640284013435838 357687923800346882 56368952866312306 158438803406652990) (.w4 341082111510385337 38634616192965014 56084552791818298 264348003312010250)) (.seq (.w4 341114198973677926 1619213676126329 299705586264113154 320814689053508282) (.seq (.w4 359093765394205894 98447979846506618 116321370541854258 334607894860861702) (.w4 325319443977938922 56789313929284878 354730563881731854 21744807495929018))))) (.seq (.seq (.seq (.w4 126172530586486330 175293375859989614 118300774809281058 112670837320519922) (.w4 218362126931627715 29912508311339054 44969684247976554 137149346026947594)) (.seq (.w4 342912239785939350 357687923800352286 112669741971738738 308752286377612151) (.w4 64537074163586037 70867628331439770 64678619320094258 251572957244756954))) (.seq (.seq (.w4 274235622629909466 29069174142469690 134055719972703746 334606988627480838) (.w4 155027070183090154 117590829715886398 68331372830330158 56789313936885786)) (.seq (.w4 56226346821158910 354730589652323246 36531271957807498 21607716463509558) (.seq (.w4 122382162070677010 148136684171629430 44692142528632402 188095655454775782) (.w4 225539717347213578 325319435349984330 56931481688674546 292523292931196494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147985527021708286 175292276240748650 201048022888418434 342916272996680486) (.w4 262237018587335514 15699038550982730 250447426598934786 5137375756485586)) (.seq (.w4 147852262743146530 13863301914497134 323168495232680742 60595380856883110) (.w4 94788431479637910 2607545565513306 322927623839485754 153203727880360242))) (.seq (.seq (.w4 274234673611737750 282249069515836718 1901070938742906 148126865909157998) (.w4 307444481596788118 56375829093879074 152635941785110078 354730589652323246)) (.seq (.w4 251614360614801670 157416184496462909 4722125415972870 294783613657481346) (.w4 282249898566815366 1900379449008250 175292276254638694 118300336854731906)))) (.seq (.seq (.seq (.w4 147849252303473942 112704926343827566 29063470326284541 108582461982055774) (.w4 58478155197125318 270991754059124246 343339567763362514 159114702391283970)) (.seq (.w4 307445701507223862 195273559631399470 37506551391784110 112664562200680886) (.w4 201048014088900722 38632846436242295 282287736996299578 133634134564736501))) (.seq (.seq (.w4 251614360608777758 21745052242090517 47359477166447598 282250705821433870) (.w4 357687923983062446 352137933819054 137716440787256362 147848341575240834)) (.seq (.w4 54862900961550882 129693454826016213 294820769533863454 294746759608343157) (.seq (.w4 195274938245649270 352094985456814 137716440787256362 117877243739705458) (.w4 118297145596651446 342913026024868994 223421460712818199 38640452827422078)))))) (.seq (.seq (.seq (.seq (.w4 212731201304592442 28359525190010266 120514487781101678 282255005161562418) (.w4 314485930173335062 357687923832333854 18507433060142254 352094985454366)) (.seq (.w4 492729552798762 118294667394221102 148129644743561322 314523567076218450) (.w4 117451075582499157 72411158158182978 116327159935338594 93662626115423510))) (.seq (.seq (.w4 284510773533908887 152639351697903418 156722109028438274 179514400906084358) (.w4 231584685992902794 137716144329003390 307447178810952834 343338700072101394)) (.seq (.w4 299005407685287831 134061140053923246 357688984866858514 8233437380420130) (.seq (.w4 157562685617405962 118294379520659274 284545614374047850 102247505510601861) (.w4 137152300999449534 152630190838588002 179514401204408578 156575624910274698))))) (.seq (.seq (.seq (.w4 37647293186249066 147848341584026038 337671384619492882 306318727675971666) (.w4 126177646055719690 234967303590187226 21745653529258398 127868703584489274)) (.seq (.w4 17104773950150998 59892483680699174 38215706612141462 47359021716668650) (.w4 4856008155268294 37225080702697474 157562685617538090 137712996153626986))) (.seq (.seq (.w4 112663844879800962 148129816733754898 152635941785112682 33674883570411446) (.w4 131667928524193794 117307228438204210 310118352174648438 136307519786388158)) (.seq (.w4 118293409054527190 103797220154084690 57494332800173650 115478607776777822) (.seq (.w4 209039952786825914 284539992195402718 9359491816695321 78196594507934) (.w4 288727658 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1780,314466089270703599997801570321),(1868,234135371903655332740462051263188541235245),(1456,236865108943178632002730141209733357625373),(215,3488814639399380709375179879718941),(1125,2832522708806774216081819435575129962495615035),(1819,2308404821391065771638760523345201944030715933),(2423,2292152468854480491728233482674192),(2193,1967616584942640860693018716643339),(18,341694725063135004185120088075),(8,234135538057154805552530241893026412765195),(2005,85837312207801879512719386),(1787,42041703687281030725767960767060230172),(2094,42041277709629774530017082651361656860),(1693,42014858186530581735923757),(1865,15769918772466666731606674822376410764565932610767425961705482),(1621,23203780699208709590656461139737819855025181286407),(800,9372085520560123379809),(2234,12706349804686699427557406706611318987995625810577522944327711),(2021,2821372338700196849062665028087435364158357550),(2202,14218183923990290126492558249483363346151826929849395494403523599306686468)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20768406974833257 2045209876959346 130367559339148090 106896501825707926) (.w4 326271854018366946 234970627879536598 159114702391289374 152635941785112886)) (.seq (.w4 56931636301866934 210723782131779150 309978894514725418 312790015202895386) (.w4 118300336854731986 159114702391282966 152635941785112886 108863885650503606))) (.seq (.seq (.w4 337745613198657106 127441955461735489 54863351888029214 122656614579639581) (.w4 227505678419563970 17663575054287038 70817585234878 117590687789161826)) (.seq (.w4 343334301964372746 29062353955523714 44975009936507498 317686609733031506) (.w4 74389334187643326 180891286911781550 61150445239075274 184296185638093322)))) (.seq (.seq (.seq (.w4 126601799766580214 362191351596125738 126737061141095022 108862334992717250) (.w4 114632434518133546 2042529999426282 152633326179124026 44975009905839070)) (.seq (.w4 56931481879512598 357695298479392334 276242970144476290 33707953502232877) (.w4 322640694215770630 343333911205583406 147989981201894690 25552609549788115))) (.seq (.seq (.w4 292532419437202686 69457728169518034 276207287546481878 44972540388770662) (.w4 153194428984788498 117590829715886194 56367741409101718 112670837159822910)) (.seq (.w4 56789313962320878 115345287701407586 342907777475739706 118154461403390498) (.seq (.w4 182188262945656538 326592326158322806 133635865245190086 29069204219563542) (.w4 117589768698144274 337704802459132450 103803774044284446 359524739521644114)))))) (.seq (.seq (.seq (.seq (.w4 125579938141771346 325598178697485882 56930399335943190 56226346816439886) (.w4 133746783920924514 128285804896129902 326583010493664374 125050878455521258)) (.seq (.w4 28932538360205014 117877522985852254 155027199218754854 117590829600154654) (.w4 103796932157841954 170373555172083282 357687765096146302 231442806245726503))) (.seq (.seq (.w4 205126253157620274 147851859015565830 292523378724376686 148127149258644806) (.w4 178809098719631855 274233896223974258 60026538308341082 342910152600133774)) (.seq (.w4 117871256560275718 154886461707193682 68337433094726686 105907869880616530) (.seq (.w4 57494474533570114 337704802696889950 359517352335974294 226140437320767058) (.w4 133493379683263545 357688984866855194 233525578806791298 342910779588412946))))) (.seq (.seq (.seq (.w4 357687923800352286 184158673779991411 343339567657592346 359524829772844322) (.w4 354730572471929610 337706516269048690 119984844470029442 93522198053819507)) (.seq (.w4 184156672325258870 343339567827977898 119989624592076066 112669741894014546) (.w4 56789313936885470 356565339812603746 319305076713262286 133493379705148117))) (.seq (.seq (.w4 165587398484889886 159107327940565274 112666495124055990 56789313961396810) (.w4 102850832680036194 125611062428115769 61858784343959446 354730572471928958)) (.seq (.w4 325606209343030954 149957625674930458 226520125227865510 334613856452023018) (.seq (.w4 325319435388004330 117597087322412626 56507830403932706 56789313955236886) (.w4 354730555291535878 272401010227979647 75859864128858 21612187657641082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 343337527516401030 325319216334441762 31036054636794098 342907777475739706) (.w4 179906008759468362 106899586605190490 133634404889338030 29062645933870474)) (.seq (.w4 118300336854728762 359518434568513462 56931481679498370 57352281092589134) (.w4 201053047994918754 133462637602210674 155030768220578346 56789313962314774))) (.seq (.seq (.w4 307728949167630178 343337415990906582 155027199218754854 112671275229979678) (.w4 354730572471929878 272438728735919314 20767616716313497 312790015163704858)) (.seq (.w4 118300336854731986 159114702391282966 152635941785112886 108863885650503606) (.w4 337710428826568274 121808693521980991 115337960276697230 195703438398627879)))) (.seq (.seq (.seq (.w4 179972721446168082 233272947483804157 33707661400801286 123920017798923182) (.w4 343339567644217138 9922256206793998 18652276319780882 224835621740809566)) (.seq (.w4 226517651122232566 69740302698089702 86066791821675734 282673777356901494) (.w4 359517524066379830 56226346841870646 76492910217332802 29062353729819370))) (.seq (.seq (.w4 179934727935829522 343332541233831590 56931481720267806 337707916548179534) (.w4 245281173677875746 245238773816430293 343339567800327846 357688984734344222)) (.seq (.w4 56931481683042850 272407714816132686 245097916163332923 125752474251232786) (.seq (.w4 343339039427202546 112666495124055990 56930399335943190 56226346816439886) (.w4 307451508020160354 362615484138298167 96759138576178362 60594968546840034)))))) (.seq (.seq (.seq (.seq (.w4 245240461741988986 155027199218754854 56226346919601182 96197107786647406) (.w4 337705438121887638 56789313921159410 343337415910696802 4264794410126466)) (.seq (.w4 261982836725194258 29062353634533514 292523378528944718 112528105813151858) (.w4 30899925554105734 343339567795601998 201054473942666530 245245379338117666))) (.seq (.seq (.w4 130401243795594039 233526639668962834 121249067906827794 260857877657492602) (.w4 343339567758910606 119989624592076066 337703041716262482 326272163367427646)) (.seq (.w4 234971173340383154 359524829805225502 96197395552998994 56368119360718418) (.seq (.w4 125720933325407806 259738205332120614 30899925587657178 264522060061155466) (.w4 272404892920517530 118300336854738302 359524125426126962 201053430076871082))))) (.seq (.seq (.seq (.w4 108869829932028146 90284831852268206 337745613198132802 119841611544074253) (.w4 209070837018206330 7529810083125978 118300336854737270 359518426004786454)) (.seq (.w4 201053430076870962 103797336116498674 30199016770176594 241333252723385726) (.w4 166144382743285325 44688724727634758 18227134873147970 265790441193013254))) (.seq (.seq (.w4 243124245356810618 16544701727187066 343333078108144206 148137122263141666) (.w4 30189056825954410 265755258213957690 292523103877793258 116464126362590534)) (.seq (.w4 201896253030993418 326303300685858758 241299623077939902 153203233734730734) (.seq (.w4 155033315055308066 357688984734344222 61855842024098946 354730572471929734) (.w4 337700524898452262 241333252544471586 0 0))))))))
def a12 : List (Nat × Nat) := [(2202,1940398961496002990170387804968822081595891741),(2438,2821362808301377164434707075753215833984679982),(389,326707463917430500198738123064237454262302),(1659,12756603317639174557113935837488505751059596728852203734024221),(1606,2676371210858079862153955158532352688821895196),(2057,50058929060167411632316329482062345326996731707421),(1278,39880896781367337918478886392954077213),(1609,1520415184130845506481037019142052679062032010883021144076),(1822,23928679980812678587402417551255412742),(1853,39880896786323329315989058694662176797),(2399,628950012595638523721575030842),(1714,42208120912554097840962654610752790557)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168252691699800261 18226533632508166 265782748915237282 285213447248740834) (.w4 147989989478826354 115335293004090638 112528105839886394 359524391801130374)) (.seq (.w4 307451349351861378 123891539239310930 17950861177853970 18226022605066402) (.w4 73223022379274 11618850882788058 118300336822354134 28363120199405682))) (.seq (.seq (.w4 285204582536512346 357686162861925906 16966063836929315 70925151840670) (.w4 28363124407606626 154323832716231514 360926531053226018 262408936196613186)) (.seq (.w4 56226346842130094 92677523772737098 356569252266182226 97891627044506830) (.w4 2048074609396322 357694804547144994 60026675825253667 262409026606403110)))) (.seq (.seq (.seq (.w4 61857714910464610 354730572471928958 136308915471591318 342910500299676378) (.w4 136307210375734814 2049397557107418 201047112355358226 241339914036257314)) (.seq (.w4 195984372238057769 20766826362511482 343339567651950066 117590692083731746) (.w4 103803773967469826 359524739521644114 235673219151013814 119280903612075246))) (.seq (.seq (.w4 119840125515929194 209075496938312518 93670675022154462 148129816733748410) (.w4 155027070369730666 357688984734344222 103795613553986690 30199016770176594)) (.seq (.w4 119423122877261182 70508485975331 2604019615211642 1900615507972210) (.seq (.w4 17948593322631247 21603344065961490 270889001437429814 105908630335594097) (.w4 57494474533570114 285493113262016094 212453157091512426 270860396790484774)))))) (.seq (.seq (.seq (.seq (.w4 148130886133285346 154886461730399526 56930399388509214 343334301902505550) (.w4 33428725022795702 21606792934130622 17108793146713618 70925245159982)) (.seq (.w4 153333831016718258 359524125398601986 152639734082507178 170363651243967270) (.w4 293228539448862238 136444997446706075 120263604756487446 159668529675308662))) (.seq (.seq (.w4 293236343177941450 97179894988611662 155032821113097606 117597087367504926) (.w4 28360938314992770 307451349114365458 262410881862802122 56789313921159410)) (.seq (.w4 293094758699345762 126454748674695303 116469151678406790 119844132724084030) (.w4 93389281510232902 320673354624472886 343339567641861410 359518426004786466)))) (.seq (.seq (.seq (.w4 201053430076870962 56226347065479410 354730572471929734 241303806455776090) (.w4 264658472700386595 264692694847660598 33433904747979917 131659922527814590)) (.seq (.w4 120269974305054642 182891379303975570 97885876028245974 114638761078361590) (.w4 118294534354314770 155308674195465510 357688984734344222 99434473930689806))) (.seq (.seq (.w4 56368273979541074 261001388578539070 320716029481783074 343339567777123721) (.w4 95775148715187879 326445949475951034 64952466388362046 261006552116956710)) (.seq (.w4 320673354457489062 241302431954834746 337703178895295322 153197414286566930) (.seq (.w4 201054473942666530 56226346837287458 96197107740772206 56789313965852566) (.w4 170092268147550050 33113685784070086 122371643683054270 170930560986190562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 314056489215526726 211884482774762750 120263609163776058 356562277295655222) (.w4 307733571650524982 153203220887440350 155027199218754854 117590829600154654)) (.seq (.w4 56648554954957346 56931249751262790 357687314135189070 112663643058277054) (.w4 299282170229007902 16537567807868418 280843812004364878 119989173621957690))) (.seq (.seq (.w4 103803280160269342 136737295455159890 112663643158291998 357687923877417066) (.w4 264349322162408738 301389685893997190 154324386822456150 61014891830118434)) (.seq (.w4 127861840039584834 152633326179131766 56226346841869602 92677523772737098) (.w4 354730572471928958 357687180767595230 343333288308707118 308998549919606290)))) (.seq (.seq (.seq (.w4 233272947564024010 70375454343730 175008095446044250 117871256445590498) (.w4 21744807496329142 343333297197745406 175015839360918095 326587825091053994)) (.seq (.w4 308993057722402474 120264378032521946 98730953794986910 126173312406986698) (.w4 93529194387802146 159114702391283970 117590829715886398 56930399338957234))) (.seq (.seq (.w4 56226346821158478 201048014206084962 357687313914989846 112663643058277054) (.w4 362188791827473950 254350492250481186 263680628955350506 115619486684087122)) (.seq (.w4 119425716912856878 147989989570448674 201053430076870962 56931481911234802) (.seq (.w4 112664532319536718 122371905739752230 342917368050682290 6127373520839202) (.w4 9221893963717842 119847434229877966 119276445203631450 130815776856023474)))))) (.seq (.seq (.seq (.seq (.w4 217087810124319926 34130032791721574 5840638015898954 43987584028573838) (.w4 633342320377894 18789019622375426 224835488501137938 241436280384979426)) (.seq (.w4 1909914102203646 291962584734302822 96768076451742502 76493893775462190) (.w4 57493533984753690 354730572472321618 357687936894838290 359518426004786514))) (.seq (.seq (.w4 112669741894014546 184862309648468979 56371344914318194 130260171282521622) (.w4 118294534176712222 129660436245842534 112528244389514074 359524391632180714)) (.seq (.w4 114211910063825950 156575238574508590 37506551391781182 148130409266223542) (.seq (.w4 118297145596645482 342913026024868850 170372820952847851 102253196366122198) (.w4 1904914873779894 133493225120531046 193876805978629662 4860221645328586))))) (.seq (.seq (.seq (.w4 157562685617537038 238343448530849610 362233575452514946 129691440303121425) (.w4 197395380621483870 152639734273091102 238768422626863030 201052884571852066)) (.seq (.w4 180499759968396818 295206676511788726 8800738137019810 276910128718615126) (.w4 149678878053827386 293227791973289458 307583161858069226 72410101382193718))) (.seq (.seq (.w4 343333176746249846 359518769573990662 18507432879393966 494026506437830) (.w4 8233437305701422 37506551433987210 231584673107607710 147849252098609534)) (.seq (.w4 342910500520139382 131625985079183014 29062645757450238 136870516814973950) (.seq (.w4 336436391202326158 130396545252008606 343338648436543190 159114702391283026) (.w4 33992761632821558 157562685617405962 238343448530849610 3071))))))))
def a13 : List (Nat × Nat) := [(2026,425889759750034932807258841105),(1718,3488888922753540964368202898710540),(2067,2921008692762919170122518303596561),(1924,5753826388284622330051301984158293891727106054),(2028,18963829438350751277118),(2081,6125718541823929102567196630065156),(1880,172882219688611375807951179565841797840912),(2278,39881383628526698998919018169613426747),(1208,3335114393451705860992494289539918298843308080936623276062),(1878,18776907346952363517615372175648481296),(2141,1538905242281022817899298244363228440082751504),(65,131654627852911917603063002983188639020592101600390748955627036678),(764,9372085520560123379850),(1402,628950013407380846753159831610),(290,23204014886981299935713772273306084214306935152698),(767,6985376193922845902837669687311125692198125953192468342474325960308400159)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 342910500398373505 40887193490361054 307444481533744618 90144458410006098) (.w4 127447745266780858 97885721446780538 289151786340751359 95352674229228510)) (.seq (.w4 96618005974288086 91695149039035038 93523013893293734 65382328151086047) (.w4 178951588471574078 194859326896016650 165155711162191062 29070741709979902))) (.seq (.seq (.w4 359517511181470926 9641082775339014 59884937314107550 8239102423010014) (.w4 45250587907129354 54683903856414878 37647293207479618 148130409266223542)) (.seq (.w4 216103076983672938 197387765577747454 107597419990030966 342916273053575094) (.w4 112246987218982482 361910267647300574 117872304528760430 151228347661625322)))) (.seq (.seq (.seq (.w4 49329840468722130 97886421436661762 242143390685399650 493893365859858) (.w4 137716440787256366 21745305740710002 112661607217043454 118297145596646890)) (.seq (.w4 307451521218055154 103059569037092370 164595436927256162 129693454647108658) (.w4 108022617277141126 40887227607091810 359518769573996062 238349852274527362))) (.seq (.seq (.w4 307444326924884610 40925448750306898 342911050278440325 13025893953807902) (.w4 21603262685846262 117878124389666186 193875272703223734 156714803426037962)) (.seq (.w4 107598012619886946 40890264246095986 158683238310255811 149683443814311258) (.seq (.w4 242144820980288874 21745610832681678 108019009552587970 152640283877901450) (.w4 44687591008970678 37647293211542726 148130409266223542 118297145596645482)))))) (.seq (.seq (.seq (.seq (.w4 342913026024868850 309696371633198571 62280171965974158 92396912341226630) (.w4 270991754059781570 130260171345169242 118294534176712222 59887299631451414)) (.seq (.w4 214803777727433318 99580687294342258 57211573643184478 103656332059543114) (.w4 116747654485582790 149257859770551534 324896131948288310 104359834855345278))) (.seq (.seq (.w4 147990144188746342 152639734082643946 44686950828936462 37647293208658446) (.w4 148130409266223542 28362179685847146 238767172702380578 59894266093180498)) (.seq (.w4 280534915003124722 331755114145056006 61996592398142222 33393008962504410) (.w4 227089392854959570 168252111996918242 170225546371339502 59041530383898534)))) (.seq (.seq (.seq (.w4 44687741317746166 148130409265566054 17100526132071682 59887299865413138) (.w4 152490929625991778 86492981565264906 204424756188614330 280425512196317398)) (.seq (.w4 213009708353399242 136308236850498146 343332601149465618 159107327763484934) (.w4 44687591008970678 37647293208658446 37365809623270342 238340089729057414))) (.seq (.seq (.w4 50455225053807378 37506551410262822 148130409266223542 117164480922456170) (.w4 118297145558500882 342913026024868850 343338292038763931 21603262620148079)) (.seq (.w4 112528105749841142 50463578833489290 197385192870184466 307452015125931538) (.seq (.w4 493146219809922 137716440787256366 147848341575240690 289148903410210386) (.w4 237924272588787334 90146546801255134 326027014011948158 91695131874889442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 231584685992902794 148129490124738942 97889058649607458 343332541147975470) (.w4 75514464089253814 331755749805598698 187824265027062802 126173312573705534)) (.seq (.w4 21755381781434514 60449605324705594 169383320466165142 136729457211804930) (.w4 18507596087760362 157562685617537038 137712996153626986 114214388203199106))) (.seq (.seq (.w4 359523296464669682 342913025876496490 201089602257233438 307479339491596365) (.w4 128572554007085997 178248158909372694 102529096445660198 120124301881577734)) (.seq (.w4 110410829604260586 29064041598094254 135179021424332266 134204110902862370) (.w4 56931636388894198 158826986702702158 153194471966706182 112706008808100082)))) (.seq (.seq (.seq (.w4 109709749208812193 82974501182051286 65515132695814274 303082061756572018) (.w4 56087327503486574 134197019827572482 135041685447713322 117871256737359378)) (.seq (.w4 106611647575690578 68330986308045090 57493628475475994 358674220171986526) (.w4 90287945936867626 152634481245619778 354730572471929734 133598500349482578))) (.seq (.seq (.w4 306288895911728630 244676042663855426 134625116660766998 109569574558960986) (.w4 102529096515783718 118294538648882410 106611647575691690 105204341402568770)) (.seq (.w4 57212681730328162 314056815651653206 357687494479782018 206114726916198710) (.seq (.w4 152631522013284870 201045235187911702 115623931114006046 127016762289625266) (.w4 314059302484254930 69877994951838707 311526302643856330 292522919038881478)))))) (.seq (.seq (.seq (.seq (.w4 292674569958529642 292805717057805098 118300336854736662 68331372830330198) (.w4 57352281092589594 206111793358899846 307445761667830070 56226346816442786)) (.seq (.w4 56931481720262914 357690462346217038 231556898732707954 634454755841970) (.w4 33144707184263170 225962788670472938 178247699309208402 60167907041283114))) (.seq (.seq (.w4 159107340648516450 106611647575690578 57494474584033346 29065879928243806) (.w4 307726355854599698 343335392923816246 56368119455752738 103798555696760382)) (.seq (.w4 357690462068737618 159810710209075123 319546870511373358 301254862489717046) (.seq (.w4 204988040962836294 125755459435957882 343339567655100970 106611647575690530) (.w4 68330986308045090 57493628475475994 155027061636925022 56368119455752738))))) (.seq (.seq (.seq (.w4 103798555696760382 201054327633544786 213472130405312438 184577239631070105) (.w4 29062697462602598 21747530533765178 314057077540849210 78746204666238079)) (.seq (.w4 251433791559238574 124492944997816498 225959670519893498 109428837068639482) (.w4 116322663065389458 117871256560412190 357687326801596842 82263332021144534))) (.seq (.seq (.w4 57494474584033174 21747530506765918 307732102560687634 108865122462667062) (.w4 90289388812437074 109463239512753730 260721125852779645 2041580504294862)) (.seq (.w4 36382352304580126 340559121986684158 218361744440623637 301257521021783302) (.seq (.w4 124348831684565170 307725857898565078 68331373086844446 206111784768702490) (.w4 109463102165815594 0 0 0))))))))
def a14 : List (Nat × Nat) := [(767,4868332962466638061374438877274119),(741,180358530273700654254047231183040225908014149318066183),(388,344185718485554569052300992557),(707,545855124276692449315677566964477216251932),(1513,670740159477505537921378826614792345807760311928073595323719748989770445772709916),(2139,408376062745915949429616632866149180604458),(1339,742816011329421638677226168337),(536,4888617853694057470058597708816461),(1428,1144053408271499436),(2184,149916210611234821780398225),(800,626463855946498648389855051834),(2080,691496143857766418958326834846249137995834),(1989,626463855946498648389854953530),(1516,5131991907913716927609695000862778),(2419,272254474494523561197680651239022504919069),(777,30898145758965548148361956181312983208350665632790175043758968813044689131093153787924176866157772828)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 56084552819739685 314066169994609674 112668904464655822 56368119455747378) (.w4 152634481523623486 109462191675608406 292534373722956477 131948656099922710)) (.seq (.w4 285914158374392238 322362139912382430 64952457766176426 125053330885257266) (.w4 44975212066180134 342913403715913274 120123056374097438 108862334980262634))) (.seq (.seq (.w4 100559269808245422 56648778294167138 57070797520569926 118857539966539490) (.w4 90287945936866490 152634481245619778 354730572471929734 112664880214644306)) (.seq (.w4 133462869504888078 358679966907048254 56368119455748394 152634481523623486) (.w4 134166557019018834 152640283818137078 127025004523856191 133070999729677310)))) (.seq (.seq (.seq (.w4 117308297982708154 278595959380705338 101967701448398890 118300336854737026) (.w4 103797151432903402 148134751442111554 158826986794324074 56368119499788546)) (.seq (.w4 56931636339082814 277364540867413582 292523271146380649 144189261231227978) (.w4 117871256737358034 44969271947241398 153197603089752382 56226346816444130))) (.seq (.seq (.w4 56789313967034610 264906576971241042 1900357945852526 83531399563513314) (.w4 111402696551637962 342915353652694146 159107327763621406 57494332859033526)) (.seq (.w4 57070797520569950 158826986794327830 56368119499788546 56931636339082814) (.seq (.w4 299460326539200078 204571017015922385 110411559969169726 154611076735370834) (.w4 56226346816442786 201048160150300514 7396257158899638 228777731851493498)))))) (.seq (.seq (.seq (.seq (.w4 118012350611000862 199923690434267542 1762330411734282 339811088804941570) (.w4 133211741719167590 117871256737359378 357690462107405654 56931683538242582)) (.seq (.w4 118857540014507598 56226346816442786 292498056588890370 308576364342352474) (.w4 118300336854737514 237393479269551382 4997205186905037 195699341054378682))) (.seq (.seq (.w4 13306936262331922 117590829732668946 294360386699627786 237359162263539158) (.w4 117307228537294062 199499004032518550 189230055167694206 101967701467796746)) (.seq (.w4 98308801480566302 110411727486260818 94788448660032298 339815186140169818) (.w4 155031734630162750 56931636339610018 56368119499785806 237393616705750590)))) (.seq (.seq (.seq (.w4 86351380788089629 325177856106892190 308712368807545142 292532707428601650) (.w4 29065158348047926 21603262654653438 237357495817536526 159107340825470482)) (.seq (.w4 94366712969103650 57352281071094570 118854550578596486 357690462159841234) (.w4 299429376812191858 158826986802061078 56789313967034626 56226346816444130))) (.seq (.seq (.w4 124590742558025570 124341994082215438 56093473646252954 118300336821963386) (.w4 56789313967033686 358673116317816546 56368119455748394 201048160150292030)) (.seq (.w4 299429376784017334 42540787035086614 243124168102707222 125054679564883110) (.seq (.w4 118433562235309318 111121346147458798 120123043456551762 108866582702918378) (.w4 100558668502207554 57212681730328162 13867373701432918 118853923762020474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56226346816442786 1904468098093314 94368186076702646 339815186406385182) (.w4 308753690805346622 18792034566738685 158118592126720806 340521566703128034)) (.seq (.w4 292532290681767482 21603262457521150 147847611405763598 343339567847116914) (.w4 120130362080431394 155027061636929106 56368119455747378 152634481523623486))) (.seq (.seq (.w4 259846959427165974 284504434222899338 189509116372789334 312511752663796822) (.w4 148135597460098546 339814786779385222 343339567791415614 108863447389375766)) (.seq (.w4 56789313968475014 154611076826863330 56226346816442786 201048160150300514) (.w4 150103842699847606 7537262003300842 60030145027866958 21048060730607554)))) (.seq (.seq (.seq (.w4 307449626930253422 103797494807340562 117167586299676566 111403559799168790) (.w4 100558668502207510 155028633456412258 56226346816442786 57070797520572674)) (.seq (.w4 354737813811564010 159108410064311890 377568155097049014 101970888137447465) (.w4 193164326960013631 209634821960567710 85786278810293890 36814228544235706))) (.seq (.seq (.w4 377532021496286978 322361766284299754 343339567634391206 159107327730979078) (.w4 106619563180100946 68331218236282450 100558668502207554 56648778294167138)) (.seq (.w4 57070797520569926 90287945794918114 153203581592208962 268151622273274098) (.seq (.w4 7529599759746494 223534552555528374 279723963645625790 269868014505234030) (.w4 117445857203519538 118433562235833582 199923510138965374 101967701394006298)))))) (.seq (.seq (.seq (.seq (.w4 98308797185986306 108866582702925750 56789313968475014 94788448660032298) (.w4 155028633456150106 56368119455747378 28363279305868862 343333761086459622)) (.seq (.w4 268429811658596118 30058524388433406 364862602160049362 270182504827005370) (.w4 128573709599185153 356141654069677830 60173520580053414 13311162480790370))) (.seq (.seq (.w4 106611647611997474 71568382299805266 291964646258050658 56930541241044226) (.w4 90287945794520654 153203581592208962 364865647317680746 117879167872343542)) (.seq (.w4 152640284013438902 333062982441278927 132223941936612746 225954039702159382) (.w4 33707661432789370 118290776276018386 129972906690151018 28362733538583350)))) (.seq (.seq (.seq (.w4 117878781313484346 357688984866858514 224161741468116179 317155896719904286) (.w4 110975514751206106 97190284812945738 364865647515471338 134194060834047546)) (.seq (.w4 117878124389673450 108862717320308662 100558668502206358 57212681730328162) (.w4 155027061636925014 56226346816442786 280001891117639522 309446911439186411))) (.seq (.seq (.w4 127439928212919397 130397979625071194 281273708209965382 343333206940000422) (.w4 120123107919073542 57494332810923030 57070797520569950 117168690106275554)) (.seq (.w4 158831638316654358 153194471966706182 56789313962316018 269910234140059490) (.seq (.w4 123360327736563841 120267079495000030 178247677684418486 321665440375187338) (.w4 60173859882346590 118300336643705698 357687326801596842 7631))))))))
def a15 : List (Nat × Nat) := [(1989,9335038899578133889082),(1817,15894945475278009529114991202706081702104581529629),(2127,694258445827094052407214683728418342183101),(1919,153823748563323083537430335288884896981021),(1592,125133231155976247786578065),(2682,76472638665344072819679308),(2198,386266611549233136293673951261),(1917,5131991907913716927609695000862784),(1907,68141024572951308131436553852000972421223384836701485405706814059346997355749543147733022)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74385898055867853 57352281065589826 291961661255649926 56930541241044226) (.w4 90287945794520654 153203581592208962 268500179361272050 69877994951877577)) (.seq (.w4 129834192139651462 21047699986490579 38634616204502226 117871256737349690) (.w4 68331372940961718 57494332800173650 57070797520569950 90287945794918114))) (.seq (.seq (.w4 153203581592208962 44966738039345394 333100915604397558 235243457108705957) (.w4 41736196759289878 254281969216978946 159246338593592429 12177557466973802)) (.seq (.w4 46941838855965910 22307645938925570 128426542397459678 21464715604592690) (.w4 98308732761476334 291962855272548062 36384139128408090 377537802562766078)))) (.seq (.seq (.seq (.w4 60168405263916534 134626456493166222 125188961867205714 56789313967039738) (.w4 206111801949096746 57070797520572726 90287945794527034 153203581592208962)) (.seq (.w4 280000808976322802 16227042820298322 306315626633168262 128424278850732446) (.w4 356138454319041758 73855547124688402 254242846282293233 246787800789352470))) (.seq (.seq (.w4 44966737916271410 279125100265808518 211812759967854 148126651308377402) (.w4 65800390423711850 199074940510996174 123357115185170514 24706904704614746)) (.seq (.w4 117448077707903610 131101078754232370 322362797011045458 281267690942048306) (.seq (.w4 342910440263714478 159107327730984478 357690462107405654 96197395517343454) (.w4 57352281065589546 206111793358899846 280000808915112246 154601864030652442)))))) (.seq (.seq (.seq (.seq (.w4 56226346816442786 114635342300129122 377537802553590794 83536672814374390) (.w4 152640283814991206 119989624630481158 51731950214944338 293376221742964546)) (.seq (.w4 21040759389356926 342916380323022898 357687923800352286 36385161453709154) (.w4 230925198410718710 18796368173407077 322362797045127230 147848328642897970))) (.seq (.seq (.w4 1619123255575562 148129816635580538 69877994943061827 125195322529354006) (.w4 230888042605911874 342916272985154810 106612309221910046 68331218236282450)) (.seq (.w4 57494332800173650 57070797520569950 158826986659452642 354730555291535878) (.seq (.w4 269910839685353730 18507656450212465 70384005750218 8941445461639446) (.w4 28640437517099586 148129726221583434 298117484390191210 246118786719222474))))) (.seq (.seq (.seq (.w4 9788765270778765 343339567638973282 159107327730979078 357690462107405654) (.w4 56789313968475158 94788448660032298 155028633456150106 56226346816442786)) (.seq (.w4 280001891117639522 9783507327232490 117871256737359378 377536857680979894) (.w4 28649520542096842 278734273322257614 246082898129783110 343339567780530226))) (.seq (.seq (.w4 119989624630481158 56789313967035986 94788448660032298 155028633456150106) (.w4 56226346816442786 280001891117639522 217623531049658858 120123550270826590)) (.seq (.w4 333057879978714363 110412225517521762 57494332800173650 57070797520569950) (.seq (.w4 130402420777985275 159108410272321130 106619563180100946 56931683538245202) (.w4 56368119455745614 230919692053710398 265369461522372437 13168049773944970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 265396592829858830 121389805574496421 119983564426257950 201046755886435050) (.w4 56789313968475014 56226346816442786 278704550074454274 246082898129783110)) (.seq (.w4 333062312365596022 153343971455213002 357687326801465770 56931636384173014) (.w4 57352281092589134 206111793358899846 56368119455748406 152634481523623486))) (.seq (.seq (.w4 268359441872920342 309555784367546865 118300336854730730 154606266418400594) (.w4 56226346816442786 280001891117639522 309595478616123882 44974593289558717)) (.seq (.w4 111400500581204782 152640283807126970 16931035072236502 60596750044988490) (.w4 363640963229100126 102538356394632077 98308801518964998 76493095144461906)))) (.seq (.seq (.seq (.w4 57352281092590658 291961661255649926 56930541241044226 90287945794520654) (.w4 153203581592208962 281549165093163250 342910594907970934 108866582936757790)) (.seq (.w4 57494332800173650 57070797520569950 158826986659452642 354730555291535878) (.w4 377536857492754690 268319666117486686 243973402382147062 2041211237237334))) (.seq (.seq (.w4 342908262761965086 192748496597588759 322361766251272982 363603893351817382) (.w4 268319665863074398 117872326184214006 201047163908329898 100558668502207510)) (.seq (.w4 57212681730328162 158826986707420758 354730555291535878 377536857492754690) (.seq (.w4 131660704392191479 322361770547945142 342910728021551154 201047163908335134) (.w4 100558668502207510 57212681730328162 155027061636925014 56226346816442786)))))) (.seq (.seq (.seq (.seq (.w4 219378148561195266 287354368387915749 116469039884736049 111121346125040330) (.w4 9360071865473114 12605430513598594 357687936894436182 56931481679500882)) (.seq (.w4 57352281092589134 206111793358899846 56368119455748406 152634481523623486) (.w4 308891838519254806 78889003806429673 356138454177220290 127440448147629070))) (.seq (.seq (.w4 159108405943928494 103796725967293162 102531978391259030 225391106937625915) (.w4 298012656214541262 126317868068963010 75087034268715422 193591057509584110)) (.seq (.w4 152640283797558834 28362192486732086 102537724956576974 86909069210984727) (.seq (.w4 298015353300261130 120129923979484474 201046755886435050 57493448086850438) (.w4 57070797520569950 56930541089398890 90287945794520654 153203581592208962))))) (.seq (.seq (.seq (.w4 13300871905743090 377536548373726046 185395552522407202 80859143983531814) (.w4 292251103421733046 86773163648426854 218923071066936578 130397142084291670)) (.seq (.w4 343332622596776214 120124301881970950 76493992558791402 56789313968474466) (.w4 105907869900277758 57493448082000026 155027070226859614 158826973964603710))) (.seq (.seq (.w4 354730555291535878 357690462158000386 28362192700378370 308858883144359414) (.w4 97181887967437079 106611647741499434 60596749841042274 263252119934667174)) (.seq (.w4 357694804336118626 76494147147601490 57493448077675586 57070797520569950) (.seq (.w4 117172869109847778 56789313933614870 56368119455748394 152634481523623486) (.w4 186125330519727419 25157592715956882 0 0))))))))
def a16 : List (Nat × Nat) := [(1740,613409549701653177034971981560829148369267809451172978518065559109663),(164,11693362447552658138445685429670042971151641313304),(69,15712391575082837848080855693189269955149664870429),(524,29319292189980328315838493),(1885,29319292189980328315822097),(120,4138037444674003889132251224711185),(1711,84743416770243765538172198335606407184),(2172,4138037444674188356572988320227345),(1733,272254807734590105405885811540766889566237),(1917,76472638665344072819679296),(2194,626463855946498644539819696159),(2117,626463855946498644539819696157),(616,25613689472034486148556432435638245282904834136953694196056092),(1870,42041277709635214807034475697502666780),(178,9642609153253824557479153843369198326849797798288452491591696)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 115056403795477193 263680126314548922 83675165227943814 60026645492868042) (.w4 329258320019392310 307444880984182394 118294538649275578 201046502261984534)) (.seq (.w4 68331218236286902 57494332800173650 56507830358181470 206111793358899846) (.w4 90287945794916650 153203581592208962 279998098870440178 308857513034196498))) (.seq (.seq (.w4 185394504482360590 292246851493234470 84097441858397030 97185448453415762) (.w4 193591057575911150 153336605370425626 106611647575691690 84515196168768534)) (.seq (.w4 71988958366075970 100560167481575590 57493448082000026 57070797520569950) (.w4 155308549450831586 90287945794529234 153203581592208962 117174874902434034)))) (.seq (.seq (.seq (.w4 342915435241613802 117595597104160058 322329808608632310 13873103086357850) (.w4 189225274800017018 308857513034194246 201054417885144606 100558668502207510)) (.seq (.w4 57212681730328162 158826986707420758 354730555291535878 117597692912800002) (.w4 261571691600518646 36382352312303974 124483470444502283 225957879670050202))) (.seq (.seq (.w4 178247677684418486 86915215509628810 159107340648385998 110410829604260586) (.w4 125926703899938026 15834408447836621 126313216514925058 356138454319041758)) (.seq (.w4 15871701922293266 22306894319788013 250868440642821098 25685074918050206) (.seq (.w4 83672300253679146 97190284721464266 117878124126342650 68331372822991274) (.w4 57352281065589546 206111793358899846 72975963544424758 158826973683451474)))))) (.seq (.seq (.seq (.seq (.w4 354730555291535878 36382352422015234 152633416153242734 28368029229587722) (.w4 280008754584036882 357690462111337706 86907248325463547 1205194784738146)) (.seq (.w4 125893546868151738 201054417885144606 117172869036705858 154601864030652442) (.w4 56226346816442786 148130864528697186 261562333764062478 342907756101304938))) (.seq (.seq (.w4 125933412894973430 1627365497444413 29913977094479994 21747586257064050) (.w4 189821059695183418 171919988265393393 60026645670334050 117597087500012730)) (.seq (.w4 342907554061419302 13870599239667299 129549641975136310 110975458938916478) (.w4 64960188576502894 124626905057273906 256079842376488210 21745653529249022)))) (.seq (.seq (.seq (.w4 377536548139377226 117871256737359378 357690462107405654 68330986308044510) (.w4 100558668502206590 57212681730328162 155027061636925014 56368119455747378)) (.seq (.w4 152634481523623486 293093818154458902 297457608730945238 87609144785178098) (.w4 121811261956361454 199923510138969838 101967701394006298 120123043665743650))) (.seq (.seq (.w4 103797219918547690 100558668502207554 57212681730328162 118857540014507606) (.w4 135042132078042902 158826973964610026 354730555291535878 343340018689446146)) (.seq (.w4 151231825682731250 233272947565600758 70375448052394 251147076646280170) (.seq (.w4 131522569576841946 280985361254261706 114632520644627954 56789313967032386) (.w4 94788448660032298 155028633456150106 117871312389872410 21744807428689186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204148271724832274 377532433823894850 90287945794529234 153203581592208962) (.w4 102536359297230366 292491008738530898 342910607772549194 343335332818653298)) (.seq (.w4 1626531220263154 16543915797192826 30056028767456886 358673610232630562) (.w4 56368119455748394 201048177517856318 119421988745979830 152641327690883354))) (.seq (.seq (.w4 161323669577604886 60871371211870498 324762622863018030 126596022973965238) (.w4 159108405765933922 76492910214056002 23298858924346434 115900910137056466)) (.seq (.w4 221455532863360206 285913333807255222 12746425815207194 115345253038099670) (.w4 56930648418092766 117587544093296206 121811790169841806 33847973701689482)))) (.seq (.seq (.seq (.w4 271271515291190486 147563812738898446 29910291837295946 9922656781013194) (.w4 300826950443270310 130253050269474938 342910534847628070 300866223943388926)) (.seq (.w4 183038284388176577 3448504422433730 263820700744482822 151223820932153390) (.w4 16545813927369322 108869396106776182 204143315330990698 135042140807695682))) (.seq (.seq (.w4 280000808915118570 158826973741262802 72975143000410758 56930034227676762) (.w4 56789292444223062 152640284013438818 98308732761477378 312333414048667218)) (.seq (.w4 85078339575547922 134195198844013654 152640283818135298 106612313295497142) (.seq (.w4 199463099158959698 249883471518960694 152640283797561642 102530513796141314) (.w4 312342618163582546 133634349114919218 102530926163600926 298726264887484183)))))) (.seq (.seq (.seq (.seq (.w4 106611647559311126 152639734273087058 94791218988656566 57494100006110806) (.w4 307443901710015954 257481672463525843 152492622748125670 159531962465583650)) (.seq (.w4 312369602113113406 85078339314715138 274793925402756938 358678424877469422) (.w4 120129924203349670 238763947353246678 155027199218754854 156581371596842014))) (.seq (.seq (.w4 37647293186249066 148130409266223542 94791210380625494 85078339589934115) (.w4 121249067920329554 137718558251224098 342909783176194026 120130362112812574)) (.seq (.w4 115476850992024534 85641061772855943 111115358868676906 179654764783509803) (.seq (.w4 59886659666779602 362020550418567426 83532417504842042 121538097748186334) (.w4 111121363245670166 343339567656537830 98309991219400946 57075186988165046))))) (.seq (.seq (.seq (.w4 59894746289769094 83537132494883374 298719006332357986 343332494053543290) (.w4 106611647575560450 226950115935327826 152631547868548938 73817110243943954)) (.seq (.w4 121960400407953687 226944936027037314 94797974981906250 118294517174445586) (.w4 201047168203296022 88318667800151638 68760135191827838 90426995455760674))) (.seq (.seq (.w4 56648559281376034 222157490578197582 101967701246282118 343333228283891230) (.w4 357689182258270450 57075186988158290 307164647247354027 37647293171967518)) (.seq (.w4 148130409266223542 307199264680904278 125048958813015653 275221691236550962) (.seq (.w4 343339567816712490 106611647575691522 492729531443178 137716440787256366) (.w4 101968822286749810 57073709723101138 8731 0))))))))
def a17 : List (Nat × Nat) := [(1858,279803768170712951201047379999),(899,588079381216763826811908344915954653978768),(1348,28580694061848475236533748730369007661),(1996,39881383628526698998968557766386868255),(405,1139531115671158922),(2122,2843689420111241918973388244700837168087949451),(1989,348491517758009625566642313057041827061872),(2548,631425893485996653746941206667),(69,1918016549692729229502057579735018305004757021),(673,626463855946498630245161631775),(1578,626463855946498630243752345630),(2182,2843689418615414173562248303160437302826057758)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 307205668653045329 125188648124880425 314197557448740458 343339567659814266) (.w4 492729484905194 137716440787256366 101968822286749810 152639734272298070)) (.seq (.w4 314242542971979350 193587771852262269 198796781209197246 342914176831394102) (.w4 37647293184671882 148130409266223542 111115358898031906 57073709723101138))) (.seq (.seq (.w4 307204126806840914 83566545248395857 83531378237707621 358679077866250778) (.w4 98309811007851606 152639734125497302 231584673107617718 57073572109422974)) (.seq (.w4 123893763850702114 209775950285055402 117305218585008334 56368677953544322) (.w4 183734872022910538 38637519465940930 60308008889679930 134483056165849414)))) (.seq (.seq (.seq (.w4 18507656185062114 492591951184294 157562685617538090 137721843784811766) (.w4 147996440802564738 94793478151147626 118294517174445586 201047168203297194)) (.seq (.w4 108722468285548118 358677686166555206 91695148791171686 350506858904721579) (.w4 252420263835140102 29071536471085946 256607329753170534 153195722085436474))) (.seq (.seq (.w4 161753256281443666 17105259509646478 3314475658846634 127156322876720818) (.w4 252423334945297274 125327620573298738 121527480798740874 342911015797332138)) (.seq (.w4 117871256559756830 57075187000616886 158692372901759622 199498754903312026) (.seq (.w4 224022382511851530 121252181961936233 98308732758861026 115193696590826030) (.w4 111122943784853334 492729552807454 357690462222746670 37506551393095922)))))) (.seq (.seq (.seq (.seq (.w4 148130409266223542 94791210380625494 120371091985737406 86907458559215366) (.w4 223424450230163574 198792224298175726 175435251568805554 29063470576766154)) (.seq (.w4 222164822097199162 152640283789036630 357690462107406594 238762512784755886) (.w4 18507432983859554 352094985454142 492729552798762 118294667394221102))) (.seq (.seq (.w4 57073572109422698 175474928383108798 25691014856907745 217377741812600090) (.w4 117445749808105482 276627679072947834 147855209409351002 12599529366425418)) (.seq (.w4 313213133785310303 57219983190723150 199498754953512522 155025893309352338) (.w4 133640241871922206 8658879664302538 115334756108665930 59884688214925142)))) (.seq (.seq (.seq (.w4 492729552801162 175439757126992942 33989239456727198 231584681697805482) (.w4 118294379543990654 91693366648967274 119984844275254870 325740895017084854)) (.seq (.w4 33259173719254546 133634263163273946 117307250014232246 59050425494873434) (.w4 325737086566730442 201046502261981542 159114702391282958 357688984850075958))) (.seq (.seq (.w4 121950178269004742 492729552802682 118294667394221102 57073572109422698) (.w4 343339567618926270 361352677665308831 102537166814122222 116469022916548814)) (.seq (.w4 195279331750253262 29063470576772378 117872325971869754 147988954558827242) (.seq (.w4 44688810747832298 14852591908362882 8233437292855822 121950861203406858) (.w4 37647293171962862 147848341584026038 94797347916681034 127439791051187730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57079529264185502 69042078293460215 251572098146175690 59883971065087222) (.w4 20201307973160330 231584685992902794 137716410652889470 94797347916681322)) (.seq (.w4 201047112355358226 94832798491937326 89195104164186593 78470901556519761) (.w4 207669161415477734 90989983927305802 56375193190861082 82833072341452818))) (.seq (.seq (.w4 153337558810823026 120123108104016298 134196594666572758 77235832415523058) (.w4 14570927947453593 55662331667350238 135323100230392474 208645871451442482)) (.seq (.w4 338695741815854818 90427068442019910 56367110074469154 109989720949720650) (.w4 156573584781020222 31177556417253038 378665561980470142 342908717958234326)))) (.seq (.seq (.seq (.w4 120123107880668450 57074967944825578 125327092117736070 201047597470656234) (.w4 378694055003891638 312370401011247469 74000180388086 295339622995134770)) (.seq (.w4 377675503313944706 342907249360178558 120123107880668450 94788440122919894) (.w4 134196594939858410 152640284027197010 70924959132171 238491006395811054))) (.seq (.seq (.w4 371204039870056058 102531226688750038 118856187009895742 68614372497363242) (.w4 183734588559788562 69879738555369050 342910388700513954 119982305968197890)) (.seq (.w4 114211725329632598 350510539505601070 65383479056600158 378658093002851926) (.seq (.w4 201053979830456038 378380208759277715 74335181145278 4577513934489618) (.w4 13165408473653494 65374919243803118 350510539769974302 343339567655619678)))))) (.seq (.seq (.seq (.seq (.w4 357687923800346866 201046755665186130 132199242709272150 343338626963678318) (.w4 312120949309116658 74947727030036441 218543088140558 33854369124916198)) (.seq (.w4 114212081846395558 121528648723663406 29062675798108290 56093138442718050) (.w4 117871308309858950 201048160327378450 71435142972024758 110552490464577606))) (.seq (.seq (.w4 312088767175400434 151083049108443442 102529470107815222 153202005407902122) (.w4 120123107919072546 118718206887791338 364865647321220666 342909783148014090)) (.seq (.w4 152633871369054134 158796596453778974 56368119408825550 125329699391080762) (.seq (.w4 152640283818140326 106612309221904642 375989521584723538 343332627154150626) (.w4 364863650158808354 94797614176479754 26248552260019730 21747530515816506))))) (.seq (.seq (.seq (.w4 152640283820107282 375280144396623931 116322663076792402 83142498806730006) (.w4 33713442450637741 371342938984219886 118300061794504522 56084552791559446)) (.seq (.w4 125327139574186810 159113456649840158 108478077184583606 356981444584345013) (.w4 16827409418093486 21747530502442214 343332927538269726 223246961863102706))) (.seq (.seq (.w4 46373004591432410 45536001551966658 334325212997423514 118294534331370802) (.w4 117597087328439574 342907777340736106 152640283810791802 90567818659144991)) (.seq (.w4 72695759888913098 153203220906577206 127167236473818402 152640283810795210) (.seq (.w4 129973190373843383 135327953531767098 56086687372348706 117878781313484454) (.w4 303647266567817026 299000618706338170 108105418 0))))))))
def a18 : List (Nat × Nat) := [(593,5192928284427501869355361948115021),(1578,5172640919436915598568627069132939),(1793,128718835254715202677983785658987199393958723064143889),(2490,633902378470154036786811699357),(1591,12857067688862423816786864582158900494144349642844651673182220),(2314,39880896786323328135262329988429635591),(673,9335038899578133676129),(633,1109271653573455062324326047808),(2690,76472638665344070068043840),(2217,76472638665344070068043807),(2062,337593342174456017023572949591463089897504),(2157,2620635681414959816578470956545989343036309534),(824,852710345629944197655453318916652200223301373261437036132296808570910)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 357694804335857181 378654876283113714 116074985449654918 57212063268153225) (.w4 199503071395646366 343333069340608522 110973337224941810 117033501694793255)) (.seq (.w4 152640283724945354 45539964828749070 304063345780523486 110977597998039998) (.w4 303650857188134218 299000618706338170 118294534158616982 98308801482527146))) (.seq (.seq (.w4 57072537081285590 121528532759547182 357687924042836098 312089261250251398) (.w4 132196953545582110 33150217704380266 154885194522371614 40327978951217470)) (.seq (.w4 640755471287474 34276581589975042 118293486262092734 118715071574248786) (.w4 312087122092950122 74948848005481254 56084295334039150 378665347235914166)))) (.seq (.seq (.seq (.w4 342909783371353366 360048219888625182 158824469749238274 153195043344425826) (.w4 364865647318602154 375843429136141154 117870539210293626 342916157122357174)) (.seq (.w4 152640283984727582 40327978951218770 151089130523133106 229480053233221650) (.w4 336856207055069634 214281684502514770 13311162480789926 119982305968196814))) (.seq (.seq (.w4 106619563180100950 56084552792610386 343338627051227782 378663478838366450) (.w4 25688595807708690 66650498773754678 56376430172900974 360501183430075806)) (.seq (.w4 214276650779870862 312089261213680422 56095023925495462 152640284013439498) (.seq (.w4 91696609115835670 378692289785693782 12886836816060101 306185691077873258) (.w4 111401249166661194 36384285130165594 156856713358935294 42011585565229058)))))) (.seq (.seq (.seq (.seq (.w4 22730244683399854 220610649449365522 238762297899025414 37506551414719390) (.w4 343334031455492534 314064400745568874 148130409266220374 313216608359842727)) (.seq (.w4 17944302604192982 322080016350383366 153898172294171138 199639492441869390) (.w4 106611647559306282 357688984850081770 115334665929688318 220610662335053882))) (.seq (.seq (.w4 238762297899025414 343335238315479534 114214431386835562 231584681697804522) (.w4 57073572109422974 378663796749701226 108729537856768646 126459017833285522)) (.seq (.w4 59888497962847846 137718893332735518 32871788069851250 357688984850075954) (.w4 201045243813112330 102534094776929570 226802149826955074 343338687092953366)))) (.seq (.seq (.seq (.w4 119418557227928298 357688984850075954 492729615981162 118294667394221102) (.w4 148130409207763050 342906952762197590 22307614563215882 59885796484784822)) (.seq (.w4 128426722708358506 369792150968536602 120263583469475402 119419381817091614) (.w4 325319443863644138 156715808559141106 37225068039049578 211842858550594))) (.seq (.seq (.w4 21466021201118246 120121621977568786 152355149610423890 18514266164500606) (.w4 147986617909838246 28643598694286590 352137962128294 137716440787256362)) (.seq (.w4 147848341490438258 218260215995891770 85648199957423529 343332979168447902) (.seq (.w4 339286029048156402 68752829369616257 56649590068159426 86908742794153038) (.w4 120122575510898498 59889936755264234 88850893949830742 85781631679277350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129834192155119014 201048177507247530 71287113633834986 116747813252041966) (.w4 220610662507157622 14848370032051206 44970143722700814 32863077664230022)) (.seq (.w4 37506551393092682 148130409266223542 2045205554464342 218255319766476306) (.w4 120402916365115713 218220397169020266 71284412085901430 38639173056660390))) (.seq (.seq (.w4 98315613296328762 119419382007535186 44966738000941166 36240468053531242) (.w4 247347280393601298 231584685992902794 94791210380628350 378658733001352722)) (.seq (.w4 188943953260283478 125015841152116254 111396271387248946 161505263792231674) (.w4 357688984866857694 359520049463758166 57073572109425258 378657105190659602)))) (.seq (.seq (.seq (.w4 24700156305572114 337422159187739258 128424686970669118 362056537122605386) (.w4 144189377318816458 343339567634386002 119418557139978986 159114702391280650)) (.seq (.w4 156715851478667574 37647293211545962 231584677402706606 57073572109422974) (.w4 188940372459982114 102530153279988358 236905868411213394 22307619923231422))) (.seq (.seq (.w4 124492605750707062 124765529521457222 109567714617527366 120545479229514414) (.w4 343332232016111338 357687326801596658 44976599210724310 18511766605729994)) (.seq (.w4 37365809645945518 37647293171964790 94791210417199542 17099899178389322) (.seq (.w4 57080607359964410 83498282353495330 48523211333897310 125188961631282589) (.w4 119418557174976026 9641997744539318 57073572109425258 378657105190659602)))))) (.seq (.seq (.seq (.seq (.w4 24182141530871378 75226320034538897 120545453481985602 111396271176098390) (.w4 48487193798050478 98308801690534162 359520049463764918 492729615981162)) (.seq (.w4 118294667394221102 137722097131786346 9677444286320754 188976974318084793) (.w4 72413236727194633 117871462691840042 69042077214803638 97181037761465878))) (.seq (.seq (.w4 60449549511364066 121254471190482403 152640283810535726 151233402919004086) (.w4 49329569868094058 4862991787950082 151932851151898170 238762594362530754)) (.seq (.w4 188941227021239302 37506551415767314 148130409266223542 378658724393322070) (.seq (.w4 225920359961528966 124345382861349794 126314161604562399 356709504423104018) (.w4 106613326912359114 226800457775877599 233135177789803998 311100770022130510))))) (.seq (.seq (.seq (.w4 117164824689836806 201046502298428958 36391612344371758 42995867494581502) (.w4 634012360967386 119276732945859634 188946565806756058 37506551391781830)) (.seq (.w4 9648148103239806 36247189707623746 157562685617537038 147848341575241546) (.w4 114218936576453130 37824941937854134 110977967161808425 37792944144321866))) (.seq (.seq (.w4 325317957862630942 237917834646851826 37225067853055146 119423388989982266) (.w4 284924194079573314 352880964474106 94791210486137898 157561753686451730)) (.seq (.w4 57080607275552586 90144458574761250 226239096771387030 59885908003067806) (.seq (.w4 120826993055698390 220611779188563874 250024780327096542 33988354923757842) (.w4 36276193621771038 0 0 0))))))))
def a19 : List (Nat × Nat) := [(2690,9335038899578133553228),(344,347130055537084201525813447242808891392028),(257,974624736497541394176892676654789102893520003313999327324355713691222458482376711)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 492591951184901 237923791468430378 147852018057548158 94790343039717490) (.w4 357687936894838290 94823624495011410 11471065245619337 125612411209974246)) (.seq (.w4 133493225272577654 83532219929664130 299140922582835498 218641931171991294) (.w4 153197414286566930 98308801480559906 57075186988165046 111261605808540294))) (.seq (.seq (.w4 152640283819839178 94788440203798454 111115642506486059 133463445089488218) (.w4 101968387589775670 298865185661853534 11189667568749834 14848369850385730)) (.seq (.w4 37648422744293386 156715971581516214 238770694687890202 298719839624963102) (.w4 152640283704894690 98308801480559906 94788440349677138 350480647626233526)))) (.seq (.seq (.seq (.w4 343333223980665946 94792834101219570 136313755909268155 329511144109313114) (.w4 350510548119521890 256779075831407246 148130718660104010 152640283972281018)) (.seq (.w4 201046502262115618 204564832038102966 281969278143602987 96760418476825726) (.w4 152640283819839006 106612309221904642 298718211747812946 136315697396097723))) (.seq (.seq (.w4 343339567634123866 204564832172189622 37647293184678530 148130409266223542) (.w4 312793579843028566 65375490623839363 282538339864348226 152640283972668094)) (.seq (.w4 106612309221904642 298718211747812946 195697781925781343 152640283876593190) (.seq (.w4 374863416390789046 169384853664896238 493197776199518 118294667394221102) (.w4 137716419242561642 204563681225019506 104361006400120338 325317597313573230)))))) (.seq (.seq (.seq (.seq (.w4 17100492079042802 169378132246210974 20195892095164254 157562685617537038) (.w4 156856709060824354 57078597230858058 95888854980564662 96764855379756610)) (.seq (.w4 256781528307149214 153197414286164026 201046755665061814 299809289371715158) (.w4 21746907881612702 299141365030651558 111115642328780578 91696609344038418))) (.seq (.seq (.w4 298721561857435574 493197682875010 137716440787256366 147848341490438258) (.w4 192708197980250810 169385931796718762 282534341247440110 20199083120207594)) (.seq (.w4 231584685992903182 137716410652889470 148130718691957378 94792941420487354) (.w4 343339567717877334 201089602257228018 232432452407203781 343610936490796594)))) (.seq (.seq (.seq (.w4 29626424669703470 234265101313738238 316030160017229198 135186996892077194) (.w4 294493595964614258 115345287476350242 53983291499676750 152640283881312010)) (.seq (.w4 345582249249774083 121533205787779178 68338966365673986 154601864030652442) (.w4 56368119455747378 53977502186538558 201047636341624350 152640284013432098))) (.seq (.seq (.w4 133209564053019139 316174393370676426 229201670859853422 134196650460390182) (.w4 118722987196881410 56931790843350222 90287945761228366 153203581592208962)) (.seq (.w4 135611056311436798 342910500485009162 81670077807142430 326724774581439822) (.seq (.w4 193594059761846366 135186996892079386 294493595964614258 209208275826576766) (.w4 115345287476350666 103796408098030670 56789313933608854 158825882853249322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 354730555291535878 343614458372755714 118295994449596174 234262207579235858) (.w4 121537994678114819 291963886036522754 117874795579778654 56930541049554870)) (.seq (.w4 90287945794520654 153203581592208962 135611056311436798 342910500485009162) (.w4 133179998545192478 115195633694999954 316595974636512026 127163469827080570))) (.seq (.seq (.w4 118293997213918758 135460736965741846 118863273923647058 56226346816442786) (.w4 234297391774246754 150520064544540021 243690884540076218 318144701298582290)) (.seq (.w4 298296652173741382 121529950273085242 366132705609191022 87195513488743518) (.w4 153337163716955238 115339227277495586 201047636049200206 110410829824337438)))) (.seq (.seq (.seq (.w4 57494474534094418 158825882852853342 354730555291535878 98308801512935682) (.w4 87222417371109890 201469840134704749 29626424672067878 152640283881312010)) (.seq (.w4 56789313968481810 234260549513979746 255546755224381366 135182066303838561) (.w4 342910019435173682 74390678364949794 343333168247540614 56930541218242666))) (.seq (.seq (.w4 90287945794520654 153203581592208962 193588539669713138 129978876707668566) (.w4 87194671673317170 117871256737359378 56789313962321846 90287945761231158)) (.seq (.w4 153203581592208962 367540075163521266 342913275124714878 201047636131384610) (.seq (.w4 56789313968474006 357691475719694178 152640283775274526 35259321562605775) (.w4 257760716704521282 21048026359733742 281266003050432386 135330289999087274)))))) (.seq (.seq (.seq (.seq (.w4 120263600550121218 29626424672062754 68338515471568650 158826973683451474) (.w4 354730555291535878 85790414903513346 133215181782584862 364344650694731982)) (.seq (.w4 44552338075100961 165303969269481474 116460673195122142 341928305822731646) (.w4 117871256512566454 135460736668739510 115345253326198354 56789313962313438))) (.seq (.seq (.w4 56368119455747378 234262224769713726 367540016107687454 267869060728819954) (.w4 35262972359671850 215029685230658 115201852889832606 16537297216538726)) (.seq (.w4 69880129557825410 366835972158332730 364309423356708386 127158938853904074) (.seq (.w4 117871256542579118 135460736668732622 89730613834094162 56789313944356758) (.w4 90287945761231146 153203581592208962 357691475719688434 178389746550475183))))) (.seq (.seq (.seq (.w4 135322743739586034 86207151471531238 129972399834598242 315888563479707654) (.w4 118722536239604494 357687326801595458 201047636073319694 150523341700671006)) (.seq (.w4 249880069965521679 375843588239199854 29634877309518678 154883339007370770) (.w4 229198436574239234 117870307242222374 343335238329771958 90287945761230114))) (.seq (.seq (.w4 153203581592208962 40327979045720306 40782310093816998 203023467247114569) (.w4 212680372847810 229198436816585862 87188568413119270 118859958001011434)) (.seq (.w4 56226346816442786 117871256560281442 135460736668739510 342911548589545042) (.seq (.w4 172616155160812035 45951303392101618 135184651960919674 53984077564284078) (.w4 90428683282877718 97607669697154382 192122158 0))))))))
def a20 : List (Nat × Nat) := [(2125,5172569112265102285213514930389050),(2211,2865992888066478751624022245000947453269368860),(1428,139102919393452),(2441,41873258042758843351840733606850060317),(289,707824211868895454896377921142851042017310),(1664,66196068096225439856033821),(1465,8226866851584971120161791500736569366006843928609941228327719043473388150891588460573)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 357689001834387173 135470318823081794 343339567640811090 68189041921954034) (.w4 114357620100536834 195284472974216814 51439554148900394 206254433506231722)) (.seq (.w4 203861879245180238 90426767674380706 209208357404608130 115337994654781130) (.w4 91693959057048654 117869293960891774 127158316074469042 118295994449602086))) (.seq (.seq (.w4 234262207579235858 154609913008920295 97604727529871010 68189041916709546) (.w4 117174505469057258 118716746564703974 53984077564284110 98453022138502422)) (.seq (.w4 135463971063008798 343339567640811090 135149468874641650 243695231187495338) (.w4 350798955355639406 134193601316067698 127160029494187750 135602217470339310)))) (.seq (.seq (.seq (.w4 135463429687289362 91695131875284562 74496567785757186 298580691239766926) (.w4 114360162632043242 55243173147510874 72412811581529962 118293408809421666)) (.seq (.w4 135460736740035862 342911548589545042 65664954062539950 283280630433257986) (.w4 135186903580745493 104121472812394014 121529997434363361 11760224020407954))) (.seq (.seq (.w4 357687923800352274 152640283881312010 283280630465894914 96056314552194525) (.w4 115624480825381122 338268160619908478 196963843741125694 65662682057868978)) (.seq (.w4 201047636131390994 115337994654262814 368664850999609902 119004263685400502) (.seq (.w4 207799187172039166 101968019019343506 7531141527571342 117871256761598286) (.w4 135460736740042678 120126595603699282 152638449867106542 783102467876382)))))) (.seq (.seq (.seq (.seq (.w4 169947923869536846 351180405092977870 26956268417551670 782236104589598) (.w4 52153957802645934 243405505455260874 169944719961297282 254109942688845238)) (.seq (.w4 118294534155602014 135460736668732694 283238260613518930 7533336209852082) (.w4 1759620288154450 234261193907965310 152640284027201774 44551636863919634))) (.seq (.seq (.w4 161785531915899086 1764404792853074 119424303820112246 38776698100714774) (.w4 342913025864696650 133219283507026434 13204617248186226 118012977491018909)) (.seq (.w4 267340804266070398 42295581669004926 239049768666858466 492600569300098) (.w4 51441139032850434 203866856961279402 154603758147668694 90707392304580170)))) (.seq (.seq (.seq (.w4 59745196311387798 55240832468192638 65375181135875842 133208262627493554) (.w4 117871256560279410 29626424669703470 152640283881312010 120126595369739794)) (.seq (.w4 283280295689915114 10347806995711001 174022211449989378 778658281363542) (.w4 41870539031386550 343751321750406174 137716445097303462 13309354391971594))) (.seq (.seq (.w4 98313779362858538 29632390615207254 118300323757884494 201047636354731286) (.w4 38811985361053214 154604613078948297 344852591143750962 346012068302889030)) (.seq (.w4 53976449847993842 345835674777879670 277896729976184978 40182200155973106) (.seq (.w4 10210336950551446 22588983231455766 53550620762112010 15129909260649974) (.w4 170648239872353542 341781362100610558 166704540777909566 76071470877838474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114640560608318674 89723745971807762 135461479805945566 103799698076145234) (.w4 90287945703425618 153203581592208962 135188796601730166 38777003043393226)) (.seq (.w4 170689866717794062 48343509786238853 335026864596517778 40184176049723254) (.w4 152640283807252834 70168549392684919 115901451468475830 102251693086149770))) (.seq (.seq (.w4 129973370763020650 71567282802463146 155027070088316514 103799698092395826) (.w4 127167146246997586 121530916570211834 344992989421577758 252283112880014826)) (.seq (.w4 32299337348884058 170647913346704686 135188796601730166 357687923800352274) (.w4 158823438989200686 354730555291535878 135463970793263362 152633901496735314)))) (.seq (.seq (.seq (.w4 81279362501551646 89722444671424062 148516712502332582 34693361020116694) (.w4 316870457320342926 32300647314041230 40181920983746046 277465339167933335)) (.seq (.w4 36803233649853038 32303220085951870 125330356518456598 118854541988398158) (.w4 56226346816442786 134197333398065410 135470297271569730 32339096161424978))) (.seq (.seq (.w4 292671503475479893 127162181406754734 134195718599017366 72974472995481526) (.w4 158826973683451474 354730555291535878 125330798627721474 170684047214707790)) (.seq (.w4 282855797974573105 253823983724594102 69033806188193654 127159325114570874) (.seq (.w4 129971704032601838 153336992115395174 125330356518456598 68331218192499790) (.w4 56648778293642834 90287945794520646 153203581592208962 342907781692982782)))))) (.seq (.seq (.seq (.seq (.w4 343333228346150666 304205091534246130 128567464470708250 98447932877244162) (.w4 129974951122241210 117446376806744934 121527480797430154 117871256543496070)) (.seq (.w4 56789313929291702 158825882775914094 354730555291535878 65235964103954690) (.w4 117587354901089994 135470297388745534 67804943226967634 129974074890065193))) (.seq (.seq (.w4 81598217915934 21753178391257314 29205096971707830 117878111309468402) (.w4 38777002820839350 118854541988398998 56226346816442786 135602217292998498)) (.seq (.w4 152640283881312010 344182824571146995 118716166857887262 56930399282466282) (.seq (.w4 345584869389174350 201047636071879410 118293997496765718 304666136128988690) (.w4 261143398468753717 71457558168802 323629979830919578 303788459433069950))))) (.seq (.seq (.seq (.w4 345584869342511962 53978034478842674 117871256736960270 343335238329771958) (.w4 154601864030653318 56368119455747378 152634481523623486 18789509156344563)) (.seq (.w4 25831563302733170 128567700709901126 318140741338732198 44830321305128710) (.w4 135181907451250210 85084923592122494 159108410271930150 72974898307862282))) (.seq (.seq (.w4 105203005617933378 158826973683975778 354730555291535878 357687326801596674) (.w4 133210023604587494 152640283730185706 249457204569347879 315604850713239806)) (.seq (.w4 360643737387598766 135328803847340426 169527408072920446 159108410073614738) (.seq (.w4 56789313968475014 57494474548250222 56368119455745630 120124121713542718) (.w4 29207094120090346 297206486337398290 0 0))))))))
def a21 : List (Nat × Nat) := [(785,631422265896781977129401573515),(1989,42374030968638980146715046911178530928),(739,5172556727121795153309725346365516),(1399,737774545738682117343329336321573238571147),(2495,178105441719185925521982222305138423301476552746057773),(275,8080574718774767878173),(2428,31583789857309398991143601347149010668904601146217456863961170753942996746345706191814672),(809,6110749953157732614444867163195740304324952128),(2009,29322804019528159307200237164836033664140261580845),(1212,76774870120247730113355852),(1481,542278190619195199325158867002),(2111,104913019240472359778261174666202877079895791137452677625675202606)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201047636215800061 152640283819969362 127130206587261682 114633542845540078) (.w4 135181980479989266 315438597903296030 249607566243634790 318142841554800054)) (.seq (.w4 86348219560300294 337136655757676062 20769480556609930 153337618974187774) (.w4 110410644969557270 57494474534094418 98308801701152350 65237033600362422))) (.seq (.seq (.w4 29204212213944010 208506684301452818 152640283881312010 117448563091480831) (.w4 127164466472357486 364870977433051470 55530008090837610 107177960501609278)) (.seq (.w4 135463429896474314 38777002820834898 56930399388509726 98308801701152334) (.w4 4545148400374514 12464259482846698 267791779991323518 267756952163390817)))) (.seq (.seq (.seq (.w4 129974624694766874 215545263951910166 117878111280370870 343330286223042486) (.w4 56789313929284486 90287945794916658 153203581592208962 155063890948460786)) (.seq (.w4 4720020930109009 365988218847039690 121530701732053614 125337649301755218) (.w4 56789313929282638 56368119455748394 170648880033105470 342913253398613250))) (.seq (.seq (.w4 135464563574375970 281303713062000210 146864068245783037 45530113165302382) (.w4 284085687760525742 35115139403291126 16537297273028610 55240832388501102)) (.seq (.w4 117871256561979138 90287945761236918 153203581592208962 135470297424003890) (.seq (.w4 155062186007270994 34840682590447697 211121265247206 34129878486679554) (.w4 28787669020378050 224582270117414442 26106832290519297 68893292030004806)))))) (.seq (.seq (.seq (.seq (.w4 60597399454943278 21603627725950494 342910856937934206 38777002820046114) (.w4 291963546789677122 56930541174459650 90287945794520654 153203581592208962)) (.seq (.w4 135464563573458474 101968968525223506 135289085376533234 220468679393356250) (.w4 121530701901661866 29907139341525042 169518938581696982 38777002820045650))) (.seq (.seq (.w4 56789313929284486 56226346816442786 170647204808173410 342913253398620086) (.w4 135464563573458474 169558147307869778 374724242446819001 12605327462308214)) (.seq (.w4 118293825573686814 56930399282466282 21745310056908366 357687924029984126) (.w4 135187593892529126 342913253398614738 56368119455747378 55525614558447166)))) (.seq (.seq (.seq (.w4 343333236893224678 267582358644396274 114490043629244514 253687622796513658) (.w4 375839967339420150 27796957631679722 364871174888423518 55526112570180202)) (.seq (.w4 208503467463610086 56368119455747378 153203221092959806 201047636354731286) (.w4 71676930154898974 319551053718038478 129975165867206694 71745674327696926))) (.seq (.seq (.w4 150518746237836045 185285814719156618 40180933096833630 321940631822601758) (.w4 214559148142040402 71990384305968474 101552347871118958 100277820614183434)) (.seq (.w4 56367110097012366 74531454448502346 75369063284410426 342910264261020506) (.seq (.w4 135463429687283970 193869375685989970 38777002770893358 208504799092213430) (.w4 152633901493717354 61718449375520286 335880970326839734 125330231686269018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84796546551057582 165898972610629230 75327536959305 29488143982729606) (.w4 114355482210673846 115616261263271842 91693959139632446 60447934628824890)) (.seq (.w4 21885802614949898 121535181467093742 55245827283297810 343335238329765634) (.w4 135575624119685362 93945900889476070 107314368625714018 180356811573367058))) (.seq (.seq (.w4 21888560255273710 165862838986146838 84800446450959906 342910856836352010) (.w4 135464688112308482 357687124936824402 38777002904454970 343333760859836106)) (.seq (.w4 298434460577994299 302233762685980230 333480160914769398 190780108801778238) (.w4 40190983264865718 112945474508361478 116183884220928274 191623253856428222)))) (.seq (.seq (.seq (.w4 355716744251770766 100277249391266630 56648593609656170 61715284929218046) (.w4 76071470934724366 59885603130902482 118294534353915066 114214607287291158)) (.seq (.w4 208504575753914926 125330798691944750 200203735397237838 18936331671145794) (.w4 4433352489017482 114352866726314106 116178953457964038 346152900281171990))) (.seq (.seq (.w4 90428683282877746 193305021220456066 60309018154305902 135602217472036382) (.w4 135463429687283970 91696390087317074 125333096435099574 119419854244873294)) (.seq (.w4 343334933374108242 345485814414512370 31881170917854893 137718837504050718) (.seq (.w4 2744761451353234 185149990779031070 196123980150674994 90426995315378082) (.w4 90145975599958302 110841704971830850 298577998295010358 20910059109550930)))))) (.seq (.seq (.seq (.seq (.w4 342910534835441022 201047636131778818 208505387205725674 152633901496739766) (.w4 290382454527436318 231865035815977494 318710605963403498 84945968515188754)) (.seq (.w4 373307581697821422 117871256560275214 65093886641901994 135461518425001674) (.w4 191055265778046546 357686154483013178 134195344972121742 152640283730185706))) (.seq (.seq (.w4 196119436004066579 296719099062460874 633664450270634 180254153321291270) (.w4 333206425601124505 180250180446786562 204005687475112217 29488272766470370)) (.seq (.w4 6837113464493986 365854537715614602 180218556611238390 65094573840076066) (.seq (.w4 135461200540535086 191055265778046546 85079082647754298 59040770365394226) (.w4 91694538975020710 343330286223038246 152634481526378922 77618479394760863))))) (.seq (.seq (.seq (.w4 190772124392556406 82687932620541586 221315750023304495 47784507160464486) (.w4 45536078681671074 234118407503806922 70392366695614 17663111004357130)) (.seq (.w4 208506199055470682 135178999704651298 135460732670773994 342911548589545042) (.w4 137711634720915959 190770565277755718 117878811276414390 135461200540534586))) (.seq (.seq (.w4 191055265778046546 107173747333076538 155308553745795442 59040770365394226) (.w4 91694538975020710 343330286223038246 152634481526378922 228351190116903071)) (.seq (.w4 55243941820964926 190773433438405882 6837113539593030 157562754528903170) (.seq (.w4 117871256630267722 125333096435099574 135461200540533838 21044912720909906) (.w4 212706834 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1945,10425351676686150163223301595586577),(1902,196018761858695355760966570842615284228113),(1595,15712536529926628297128799795316364897097074597905),(1481,8080574718777519513676),(1422,542278189844094144170229710894),(1357,596753295003649495399836155962),(324,5152274317517368598011099847589946),(2162,23295247241031843592428429952471034371870293065867),(1280,784722283428204203896965451976745678821929095770308427781),(1355,22290130306545184021266857996803577825133253460020),(125,12806820218334096307302935697083680509844121639605011604578309),(2599,4442342931204590211055787555897375),(1622,100386776704974835557875411272332267640403028660001242515276906528)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118009837996939665 18377106350866438 17671417631277590 65097004791566410) (.w4 21046389996062242 154884202342589970 155167820518857050 159106528812671434)) (.seq (.w4 59041526138873782 135179540945508134 132192164657047070 131237903502344910) (.w4 14004280172809414 6826200175673406 243686963374915654 137716414948514294))) (.seq (.seq (.w4 118434099209506890 66641707181876538 56367092864845538 337842421816821338) (.w4 127164144275883682 155167820518860958 107174193973760298 59041526038727402)) (.seq (.w4 118294534141314726 193869375723605270 208504575753914926 125330798691944750) (.w4 135461200540533838 191055265778046546 342913000110892574 263534561387775251)))) (.seq (.seq (.seq (.w4 119280074667003222 158825122643645374 90426767671233390 68470516861699674) (.w4 84940973423527822 115619727243021038 121533364832633878 55240832146146578)) (.seq (.w4 200202627153858306 118294534353915622 201047636169788694 65102004109118766) (.w4 133209216108533542 58447353024024818 114638310256739906 208505387205726466))) (.seq (.seq (.w4 152640283815126966 135601517395747075 349139182449272338 362339549426817209) (.w4 98307122123966750 103234290343447526 92538263992212946 86204217783814206)) (.seq (.w4 349103005711535078 117870767068220798 38777002897510154 60452860963654190) (.seq (.w4 357688984866852462 102534266723997478 110271294699015142 117446381125570318) (.w4 135186717990659402 117878111197143750 208503772372477878 200200771659566794)))))) (.seq (.seq (.seq (.seq (.w4 343333069432360714 318564464513487090 303224573092498714 60450236617785478) (.w4 315893000163464339 34833668909768274 13868296927642122 102254858521739878)) (.seq (.w4 357687124936429826 38777002904454970 55531403871194826 129977205983090234) (.w4 152640283985776158 59041483378958595 297312069806525822 313215160929421710))) (.seq (.seq (.w4 342910856836352010 357687124932627734 38777002904454970 200209554900324042) (.w4 121529679621432007 266919429457124378 357687923800342886 29209391863893294)) (.seq (.w4 343335238329763370 342916448846811378 346154423846803002 24849785382176786) (.w4 117032445129462654 350796820493566342 118715668572996462 55521830471405258)))) (.seq (.seq (.seq (.w4 313211914029698826 208504429578364434 357687185062563138 127157504109250474) (.w4 13761747698523554 135603205290006333 153197435505934726 133210830935625194)) (.seq (.w4 127159325252847282 357688984866856354 29212304129687943 20763437744197386) (.w4 68896426481526290 372048580751068442 244814220366914930 37232210428496722))) (.seq (.seq (.w4 337147358561242894 118290277835145610 65093886646095126 29207094056390122) (.w4 135465942184699410 208504429683611218 343337248366725870 163572566007156978)) (.seq (.w4 147145538989788442 371337952655378010 69035876239349030 121537384948762254) (.seq (.w4 118998157094224350 135189818727278722 127158161214210438 313214830144593314) (.w4 200202665657828906 117871256736960202 125332868867368886 208507247210202190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135611073491277371 118300323747405334 343335238329765142 208505387280175346) (.w4 104114201477064630 123498307826024625 79870996521356974 117027879779240194)) (.seq (.w4 179654764783503619 21330721109777874 5137139591351878 296470436266054142) (.w4 135611288201006190 118294534355091810 38777002820832534 200199955591665030))) (.seq (.seq (.w4 60452886735562258 357687447060027174 129974246737643614 226697567580131046) (.w4 229754063559531369 150659505053964894 180079618843551294 28784301845191202)) (.seq (.w4 63123174245500306 71217190604462 131247464074642870 13584936661100466) (.w4 356702709842383870 175994473355480370 319408577023648662 105203697180937990)))) (.seq (.seq (.seq (.w4 89440948101515814 118010744154688494 57494934146976906 177823545313789530) (.w4 68048665185295414 192038413916899218 121533738358082286 119418879233428366)) (.seq (.w4 117871256560275718 125328719888191914 200199955615384654 134199330633754130) (.w4 152640283815118518 366659518933968822 342911028616177938 114219387569507618))) (.seq (.seq (.w4 135461518503122726 369968330725856850 174446936565024469 18758595115816070) (.w4 148271894161982422 50322128442397187 137719056352612706 235391916981948930)) (.seq (.w4 132223821807553818 28784439283755046 342908258376291898 98308659824103178) (.seq (.w4 72559901311306982 65092933132560346 38777002765256794 369931617132022318) (.w4 159110093899501166 31213196077508534 184865273094670913 277751324032537735)))))) (.seq (.seq (.seq (.seq (.w4 137719056348025214 277468908412147050 128569337162045986 200199955616433014) (.w4 135470297271567906 118856354503136850 85649716045882210 59041672085702326)) (.seq (.w4 114211270007655914 129975196156758882 357689182309787166 184824459133784322) (.w4 289396785171338078 81032080880240234 104645531715571373 48205998052672942))) (.seq (.seq (.w4 778185993684430 227928994553987074 163612314539590166 147145538896860818) (.w4 38776800956583202 200199955700452526 201047636063356450 357687455630298454)) (.seq (.w4 152640283815119234 147186693155392818 243686967568700081 157562574054695374) (.seq (.w4 21466957490759978 174447718221942342 31173725195406774 116181010989780274) (.w4 98308264579639258 118294534379081046 114212094753443094 357686171404143150))))) (.seq (.seq (.seq (.w4 342911015735592482 208504390924439306 75225370906134482 369968330725854830) (.w4 42720972614865705 118436624485515266 135610351865112474 38777002820046114)) (.seq (.w4 117170322135256238 135470297271572026 118856088443360850 153203671882343266) (.w4 118441481155875058 51194822657117518 148559725600244857 281405898617590350))) (.seq (.seq (.w4 40609910085845986 52143241583591442 47781938565154246 197528730765299462) (.w4 162064932372680338 118013252399867862 71427902594287310 318709837107496662)) (.seq (.w4 72551904024004186 68048665423056102 192038912385943442 75235476965886702) (.seq (.w4 153336991868979154 159107327730979074 65093886641900846 200199955542380010) (.w4 357688293113663206 344561446 0 0))))))))
def a23 : List (Nat × Nat) := [(2480,345760118980452067932849014354401391009809),(583,10993697420795567331936419942850618),(2396,343037860045119231915343273630232435892228),(1422,8080574718774767878202),(576,381149485566308845285155817840535364952072),(739,596753295003649495399836155950),(1313,323985703604870214426550683429962890985612),(1239,2654090883931096796582303825883589903368962187),(575,277703646022321268564556646471550658248728),(1403,737774379220094318695562529043645356146730),(2628,103678840489186686075052729395121283584617164598379318370407661613)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135179725563832593 201047636340968334 197501171072050718 93945904887964718) (.w4 73244277545470 192047648069453714 115626105428445934 303360324135758146)) (.seq (.w4 369932197101372438 104079498006299898 117871256538646198 65102004109118766) (.w4 28781999748880166 201047636340971066 104121034725723878 12462249335656265))) (.seq (.seq (.w4 280000942110081618 342917393749577486 135470748311162146 200205440290068050) (.w4 116330011840548582 345546679394569102 19070051326854654 639806250353418)) (.seq (.w4 18647964193592106 114359480874237954 292104314287630242 128574529769645738) (.w4 73115893392149578 57211543581166874 68617280328893010 185143277748431154)))) (.seq (.seq (.seq (.w4 69175892433897862 31458709206534894 114213147015056706 208504575506191750) (.w4 28784391965052394 135601074797350630 135465942229919326 118300774731814482)) (.seq (.w4 16582316968715794 77513469139865 135179725531980546 118300323747398102) (.w4 201047636354731286 208506074506536478 92402357073581626 121534446996489794))) (.seq (.seq (.w4 342917393929408270 135463429687283970 200201875467212370 343333069301418894) (.w4 119422122196668658 371476606994261559 176982204142656102 350092209793470282)) (.seq (.w4 18789504847250870 774058336911506 351784070511139326 98456595510526346) (.seq (.w4 119418879483776542 38784093811051810 342912999995545382 201047636118537770) (.w4 344213370356829806 77513533102405 118293997210375770 200199955700450382)))))) (.seq (.seq (.seq (.seq (.w4 201047636063356458 364862602275792414 342917806146915214 153762271127971587) (.w4 66783406513789310 56648559250966266 86907480034445214 351354805529155810)) (.seq (.w4 305474599069878186 364865647615608462 153196722797612802 118722987196878114) (.w4 38777002904454970 342912999995542786 135463008722029838 28820658952541778))) (.seq (.seq (.w4 44554786039998233 20770249570713958 200202253365478194 117878111221520166) (.w4 343335238329771958 291265123843543282 29213802788094302 123506047468216407)) (.seq (.w4 115617974904751022 26256430131516714 120263626335653638 135604278843082838) (.w4 102255661841192498 117871290864310190 29206617612028638 342908073767016094)))) (.seq (.seq (.seq (.w4 103804375422013194 56789313960347542 154601881211046698 56226346816442786) (.w4 291718287023220578 330107842875432841 117871256638522226 35114666958858166)) (.seq (.w4 29212265160967358 135463957909677586 38777836059694750 128529459541779998) (.w4 135328803851674322 102529891212137410 60166223438482406 203722369997671610))) (.seq (.seq (.w4 343330286232079070 56931683510855606 57352281096914510 56368119455747378) (.w4 330139621344216638 286895712976439497 71146805535642614 135327953447617262)) (.seq (.w4 135604605251951782 353040365458359138 117033295526434950 357687313914600418) (.seq (.w4 56789313968472894 57493688574740478 158826995249645150 153194471966706182) (.w4 21750077437838886 152633927332204290 154927255314695246 117024001371213457))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69314224594820326 127162138369918910 55380865516114226 97886988609326850) (.w4 203718405709572022 135470297265934078 56930399566108242 158824632931780174)) (.seq (.w4 354730555291535878 33398871647916290 128567825506566890 75087120192176986) (.w4 293936345557437678 119418608778939226 29206617421063710 56931417250276882))) (.seq (.seq (.w4 57352281092589134 12315476228804906 201047636073195278 135043837167993450) (.w4 342917367986589938 128573778314962703 125335506021451734 93526480191164686)) (.seq (.w4 29206016093260986 56931142368306706 135180047723726414 33435888881435478) (.w4 135461015931262622 118861710568920658 56226346816442786 343333760877537122)))) (.seq (.seq (.seq (.w4 229481144412572311 12321271389033402 351781639372344702 117871256525144918) (.w4 10907818961734366 302655970893431782 55383829087060798 158831156959842050)) (.seq (.w4 153194471966706182 203721648633489250 343330286248464126 17100941681595986) (.w4 237219627493429798 118293997191759250 35678321578282262 302655970896577726))) (.seq (.seq (.w4 135461522930991934 38777836059694750 324717913446098462 127157663024220102) (.w4 291960939773756546 154603758329859330 72974722111050146 56226363964721218)) (.seq (.w4 357689002057336398 203721103026753290 343330286248464126 127158436308355199) (.seq (.w4 128567825248100438 158685188275244814 199921311102470230 158831054123240626) (.w4 355717160999259210 59464348440660806 56648559250967330 102248609317194322)))))) (.seq (.seq (.seq (.seq (.w4 342910534744483638 201047636131385602 38777299154179742 91693959171614238) (.w4 72411441694181046 353043697256466558 152640284013438150 135319896184759495)) (.seq (.w4 313499178600826962 129975208792623714 158655902004094494 59472444436450482) (.w4 71152376062346826 30478876909440582 313496464221471070 135603840743442834))) (.seq (.seq (.w4 97886520420148422 60449549526172478 76493034742949814 55390666375897314) (.w4 129975135769267970 135461015931262622 114254133887309394 98730365384461461)) (.seq (.w4 113647796314771894 57212295200967426 68048665174148674 96899876067018642) (.seq (.w4 86064683184360938 21747427435291842 72412274710611494 117878111309465418) (.w4 117589158857871114 60447934637872798 343333069578242174 358110362782241010))))) (.seq (.seq (.seq (.w4 111826678657515890 158828356723216682 90427115572239294 92537718292416066) (.w4 119418608909224794 117871256560281106 97889140303531786 76493623128428286)) (.seq (.w4 357688984866852462 234092406868610306 201328857595324886 50184053879281798) (.w4 29206638880031578 331933075010553082 201047636147504678 72413404232357534))) (.seq (.seq (.w4 357687923726290686 152640284013438774 220894263567614811 55381092901519710) (.w4 3448212628472663 1767085091389446 21745632047735202 152495633786110571)) (.seq (.w4 320953562400104882 371059106133771866 96899876309376662 159108405800406506) (.seq (.w4 60447642563840734 86907394167213314 331933075018288670 135189273334449702) (.w4 80979766 0 0 0))))))))
def a24 : List (Nat × Nat) := [(2455,21104029974473567271490421631970828333),(275,986398281100435532),(543,8080574720429068992588),(514,8080574718773358444590),(2509,8892317041809104142382),(214,9371932387725552484398),(213,234137366313613423653677929087245400399889),(154,882823701251981913089885439039692539961213295399153147921),(617,104913571545735305407065979059536284098223544662270925324650127388)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203719848790001673 201047636057722622 152640283815126546 13018880199721818) (.w4 331933075018285914 72420216105141798 342910856851293878 135470748311162146)) (.seq (.w4 152633927332206162 172442575403156558 29206617604562974 168086417438737262) (.w4 326162735010752198 96899751620316934 121530590145352678 97883298971976010))) (.seq (.seq (.w4 201047636048809230 203727979203199566 357687176458471278 152640283730185982) (.w4 79032778460374 135320123712406878 339393923073904198 85923743816158894)) (.seq (.w4 153341802338780842 99432923270679262 56507830358181782 127158320143993438) (.w4 342910487738515806 30898014180935170 203728430252363534 56932280478142206)))) (.seq (.seq (.seq (.w4 343333760858916430 258754473105333819 13444254921329346 272260380105703794) (.w4 115616222611965766 135601512826087122 117878111272376238 97889140303531786)) (.seq (.w4 129981986191642366 99432854494053954 133218858246276690 135292220689289458) (.w4 317577099673802274 19636704300174550 30757817966207070 116320425664514782))) (.seq (.seq (.w4 129971704055406818 38777299252749842 343333760922095370 96899876246297571) (.w4 318421125232397518 81422471835224202 65522494287324226 16819519514283550)) (.seq (.w4 107180267038775726 35115307148974582 302655970869838386 272260796591047930) (.seq (.w4 357687313914597066 201047636048809230 135043837361455694 82263104520389710) (.w4 84514947056600734 57352281071093494 158826973903129906 153194471966706182)))))) (.seq (.seq (.seq (.seq (.w4 56789313933611250 154639281841055586 45536164680243821 253684126896817558) (.w4 302655970895404594 213291788970165498 154610857667006222 56368119455747378)) (.seq (.w4 118294534364923454 135460724080839958 129971704112158290 152633927332210194) (.w4 229722316551947342 346147479973861882 90568231021253026 12318238988380202))) (.seq (.seq (.w4 349666114816249046 118294534160853442 135460723838881046 193876354916619858) (.w4 133218948474670314 152633927332201322 376160088723752014 90426918231024645)) (.seq (.w4 92537718292416066 91693460869029330 353294478257752670 376096536866006774) (.w4 121535018266199554 117871256736966458 129977287648546570 357687176477084906)))) (.seq (.seq (.seq (.w4 152633871344013054 233983085180200478 135329658846388090 164595935159454698) (.w4 115618804050502846 350929870284983786 331094160616394510 353325345300219570)) (.seq (.w4 118294534158616394 135460723838881046 342910856799393362 119419308745365150) (.w4 38777299396135518 347799522916247070 59892131497446614 332220739131608246))) (.seq (.seq (.w4 302096130755333662 352340440409377898 93381327453356882 117871256560274754) (.w4 97889058638074282 342910856799397814 38777836059694750 135568236551153182)) (.seq (.w4 119841246346946366 20769695301569826 38777299252743790 93383448881597674) (.seq (.w4 343335238329771538 93531100193591538 214980338244324566 118290797616765062) (.w4 193866781748300510 135180047910767850 342910856799390302 135461015931262622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 152633871349651026 119004109078636062 368417250231134438 68155649642932701) (.w4 69319026586749970 368384514078477802 127158161430875518 342910955606057186)) (.seq (.w4 129974057755675938 55391117435537966 201047636108578562 38777836059694750) (.w4 53276433356138014 118998157098688922 135180047720326942 129971704112155230))) (.seq (.seq (.w4 38777299252740926 152640284013432586 201054417884744994 129137681608118027) (.w4 341228488045298578 325325169032763698 201047490325844210 341257358829626910)) (.seq (.w4 26530178344485041 114920875993796182 67487154046838214 341221938261333602) (.w4 120263630659325758 122235974256234310 323628154605081782 359517524034915162)))) (.seq (.seq (.seq (.w4 357688984673264670 56931417217239942 57352281092589134 201047490071701346) (.w4 264947286627296798 115615904686343242 60593641619394046 314059603039425874)) (.seq (.w4 133915910038296086 342911058769022594 201054417884745970 56789313929285386) (.w4 136631394597283682 80580967432394561 192462267100366810 71642249893922))) (.seq (.seq (.w4 40184193031805522 187536695679323274 129695396055156850 342916766742285930) (.w4 152639734048433694 359524829850312658 56789313960348550 100558651321813158)) (.seq (.w4 119426584387978850 77937518209991750 148132556888547449 219483803734606966) (.seq (.w4 358535256492418930 115617987807615474 159108405977359890 357688984850075966) (.w4 71566728720615022 135461007268972130 335735374321649966 233700447095165202)))))) (.seq (.seq (.seq (.seq (.w4 208084055233595694 293933691251264910 75370725534402602 120826838241315674) (.w4 159114195387485558 152633940330358762 74381804936308662 56931417250269474)) (.seq (.w4 57352281092589134 122410075096553542 80439065977231237 129271998122366890) (.w4 230458863503477930 236096128233968734 12464250854907802 153196490582851638))) (.seq (.seq (.w4 155308338962959650 56376279887848478 45116842794223166 122410564438926866) (.w4 98308836008594809 298304112719069303 129834394018974818 183454870357349758)) (.seq (.w4 12464250863427766 101964437048983606 77904034631715562 159108410272327186) (.seq (.w4 286616553230635122 59613298145564242 56789313968475014 56226346799400558) (.w4 354730589652323246 77937518209991750 343338979294776937 152633940330358762))))) (.seq (.seq (.seq (.w4 103795613553993654 119426584387454546 130817795506869459 4716284476165527) (.w4 12462193562558586 122371372860506166 53978734620251346 148136684139253082)) (.seq (.w4 286616553230635114 103804869489137234 354730572471929922 136586907441759490) (.w4 209210134467153674 103803774060269158 354730572471928726 235387106486422767))) (.seq (.seq (.w4 118013243769033454 293941628430781654 98451733648447074 195698597922018586) (.w4 153196456301628794 325325676014538018 103796833605325042 56931417244632982)) (.seq (.w4 57352281092589134 342908267234531398 183138358036595782 360639970796438110) (.seq (.w4 123367255755784214 115617949295516518 86066791725338086 255652651988092602) (.w4 153337610410200602 147849252157590818 125674526 0))))))))
def a25 : List (Nat × Nat) := [(2484,42205565041699329405896663572807000096),(1908,42374030983497887506296936789368250507),(819,1550076034646628910704852741164064690929901585),(962,120409946423372),(970,542278189844278818143230967854),(29,694218402549683104445283087987023630778384),(1332,5192893611829831278052288605192238),(869,628946385117099796948461289518),(553,40047435715951795003183819849095036959),(827,2687558337110193425576728053744958025211691038),(861,289609796737910578263719248574509498050449965580533776),(958,237441243615040356951723952402559111368272415978329664595438167901417734440693795860472054593908904173580)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 68338966398045945 71988992725681746 56648778293118530 36531856004548166) (.seq (.w4 56551750760726582 346989439507566121 225817807805159298 71629350702366) (.w4 151222588221367814 246792113135222806 117871256737356502 56368596112838762))) (.seq (.w4 36522552943773246 342911411068928054 286614195170905226 56931481912940114) (.seq (.w4 152633940330350158 82685998590437302 190632671157102514 319406961892983170) (.w4 293932488655704498 102248373078136190 359522660852764934 101684920612620790)))) (.seq (.seq (.w4 57493448082000682 103795622268438110 357694254524859986 343335775216671842) (.seq (.w4 342911024421738066 126463072321315703 152640271047271286 135464353182328758) (.w4 354730564148729926 235387106486428535 126174686784979786 192042455549810338))) (.seq (.w4 127863128738302702 190075725573983638 201047112178271814 357688984850081770) (.seq (.w4 97744270966065838 100558668502207306 218646513678485090 38502167795017246) (.w4 129657395202032654 291963980602873602 135470804369090078 56789313933609026))))) (.seq (.seq (.seq (.w4 38069680742049634 123365125180424946 257904975833796162 60593306333030410) (.seq (.w4 127025292139628358 298580369180003946 98308247419818478 153337193768488278) (.w4 152639734086438178 56789313968474006 56226346799400558 354730589652323246))) (.seq (.w4 135470804144426794 77901135734581174 101967581033039871 193589343821695722) (.seq (.w4 96196270278641150 152639734258010278 359524829850312658 56931683538243338) (.w4 77937552772892238 7394857844021797 115476485870256970 128845821457760467)))) (.seq (.seq (.w4 88598026677327786 155307415577888714 57924392259757086 135470310228164662) (.seq (.w4 335735374248650258 155305834970419474 7392551457720622 118294517079810170) (.w4 56371499780215210 89721899079239230 56789313942259566 342906948636838250))) (.seq (.seq (.w4 135464353269222746 7434380287085958 125619119798553065 115616209619324350) (.w4 89731064634081490 57493448036910674 121817373663888990 261809098097367110)) (.seq (.w4 241720568565269086 115626229803582282 293232417658965490 118013248163481586) (.w4 293932488552287370 75368642486539646 190069098619013482 77907277339365074)))))) (.seq (.seq (.seq (.seq (.w4 286616553230635122 74390734422873682 101684920640013982 57494332800173650) (.seq (.w4 343335775404885598 135470297357026562 246365781854292779 308574457459840814) (.w4 113931182465549130 218640208800320802 135461007534916866 115520771265596626))) (.seq (.w4 183881016855953933 212021930299821338 147849389741379062 57915209530541790) (.seq (.w4 45117190535317058 343333039216207378 147846722420641899 73545046731327674) (.w4 102532944821816550 120122446445745942 74384618199125202 56789313968474402)))) (.seq (.seq (.w4 354730589652323246 84798994816241450 75235103241342678 135469412587998958) (.seq (.w4 115520771234014738 342212954759039253 215822929187245222 12174151487917558) (.w4 89726284294851798 77477720411932962 218646513678485090 133632833053333162))) (.seq (.seq (.w4 313918947189000282 343332171916316426 137151682624522395 318103556360832510) (.w4 102538296358802370 183455501636930534 284648775116719222 36521436221874350)) (.seq (.w4 84795983926201738 313919045973249658 325319224934600966 56789313968482230) (.w4 354730589652323246 38502167795013702 152640283787728554 125152562919051050))))) (.seq (.seq (.seq (.w4 264800588847712170 134478632354778650 135470748521145874 66509314539818695) (.seq (.w4 65234349211588106 60167572038421966 127441654948765030 357694804547147578) (.w4 66922563434647306 62700284134623126 114632400157345390 126876192345328827))) (.seq (.w4 357688387653410922 72974473045026794 136596557966804562 152640283787728554) (.seq (.w4 1906996724729438 343339567655882106 264803444935659247 343339567644218810) (.w4 121988352271126770 38499294560721301 29632617955394631 201617664188816482)))) (.seq (.seq (.w4 230743001343133370 152633527744528438 201054417884744994 218639057625485426) (.seq (.w4 134485134853350942 1906996659982090 343339567652081002 1906997816102523) (.w4 134478649524290818 100563165333359802 152640284013432618 56789313929285386))) (.seq (.seq (.w4 226949646470850402 117449632475054434 127724963828403602 102255661637637002) (.w4 134760133154379522 325320840013882898 103796167885394162 72974473027985514)) (.seq (.w4 359524739521644114 7779391696342794 130817026619548134 120268578417478974) (.w4 120950378 0 0 0)))))))
def a26 : List (Nat × Nat) := [(945,37819031253481524700582585326273268369238570418206),(866,4616580963559756435653372891981327620521574416),(273,11693418215753860780916308450630776865828177543174),(926,4868273533486734535642097472086062),(485,66196068096225437641293870),(848,4888602992669896850989433005539374),(922,7528318148955858278767496332811135021371718087280906047627751507474237236468269817887)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f38fc31ec23bb05910b13151e2a1c53e8a7914f029a05318a58133825bc44608110e3e1ac4353854d0a7814ec275838806d80b3c15582600328057809d012d01b4029c048808a0094006000b0014 else (if page < 2 then 0x287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe else 0x28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e)) else (if page < 5 then (if page < 4 then 0x297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e else 0x29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be) else (if page < 6 then 0x2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe else 0x2afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e))) else (if page < 10 then (if page < 8 then 0x2b8056fcadf15bd2b7856ecadd15b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac09580 else (if page < 9 then 0x2c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c1 else 0x2c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b019602)) else (if page < 12 then (if page < 11 then 0x2d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b221643 else 0x2d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b421683) else (if page < 13 then 0x2e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c4 else 0x2e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170c2e165c28b8497082e0e5c18b829704)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba31745 else (if page < 16 then 0x2f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc39786 else 0x300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c7)) else (if page < 19 then (if page < 18 then 0x308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807 else 0x3110621cc4318853108620cc411881310061fcc3f187d30f861ecc3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848) else (if page < 20 then 0x31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc451889 else 0x32146420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca))) else (if page < 24 then (if page < 22 then 0x32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c98992f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b else (if page < 23 then 0x33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c else 0x3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a1333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c)) else (if page < 26 then (if page < 25 then 0x341c6834d061a0b34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a26740ce799ce else 0x349e6938d269a4c34966928d249a48348e6918d229a4434866908d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f) else (if page < 27 then 0x35226a40d479a8e351a6a30d459a8a35126a20d439a8535086a0cd411a81350069fcd3f1a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50 else 0x35a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4b9a96352a6a50d499a92))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x36266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad4 else (if page < 30 then 0x36a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b14 else 0x37266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b54)) else (if page < 33 then (if page < 32 then 0x37aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb137606ebcdd71bad37586eacdd51ba937506e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b94 else 0x382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd6) else (if page < 34 then 0x38aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16 else 0x392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c56))) else (if page < 38 then (if page < 36 then 0x39ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cab395472a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96 else (if page < 37 then 0x3a327460e8b9d163a2a7450e899d123a227440e879d0d3a18742ce851d093a10741ce831d053a087408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd8 else 0x3ab47564eac1d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a)) else (if page < 40 then (if page < 39 then 0x3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b else 0x3bb8776ceed1dd93bb0775ceea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b) else (if page < 41 then 0x3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd else 0x3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e else (if page < 44 then 0x3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f519ea23d427a80f4f9e9e else 0x3e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf)) else (if page < 47 then (if page < 46 then 0x3ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f20 else 0x3f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f60) else (if page < 48 then 0x3fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa0 else 0x40448085010201f403c807500e201b4034806500c2017402c805500a201240228041007a00e401a8031005a0094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe1))) else (if page < 52 then (if page < 50 then 0x40c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c80950122023 else (if page < 51 then 0x41468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc81950322063 else 0x41c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a4)) else (if page < 54 then (if page < 53 then 0x424e8499092a12442468489090a11f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507720ed41d883ad07520e941ce8399072a0e4 else 0x42ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128) else (if page < 55 then 0x435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550c9a192432286410c7a18e431a86310c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217042de85b90b6a16c42d685a90b4a168 else 0x43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e721cd4398872d0e521c94390871d0e321c5438687050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee else (if page < 58 then 0x44de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a48945128224f449c8935126224b449489251242247448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222e else 0x455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a270)) else (if page < 61 then (if page < 60 then 0x45e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b445668ac9158a2b0 else 0x46608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f1) else (if page < 62 then 0x46ee8dd91ba237346e28dc11b7a36e46da8db11b5236946d08d991b2a36446c68d891b0a36046be8d791aea35c46b48d651ac235746ac8d551a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd1992331 else 0x47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca378))) else (if page < 66 then (if page < 64 then 0x47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba else (if page < 65 then 0x487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a9214a428484e9099212a42448469089210a420483e907920ea41c4836906920ca418482e905920aa41448249045208240f481c9035206240b48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa else 0x48fe91f923ea47c48f691e923ca47848ee91d923aa47348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748aa9151229a45248a09139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c)) else (if page < 68 then (if page < 67 then 0x497e92f925ea4bc497692e925ca4b8496e92d925aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a480 else 0x4a0093fd27f24fd49f893e927ca4f849ee93d927aa4f449e693c9278a4f049de93b9276a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d849ae935926aa4d449a69349268a4d0499e9339266a4cc49969329264a4c8498e9319262a4c449869309260a4c0) else (if page < 69 then 0x4a84950529fa53e4a7a94f129da53a4a7294e129ba5354a6894cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a28944d28925114a20943d287250d4a18942d28525094a10941d28325054a08940d2812501 else 0x4b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a22543)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dca5b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696852d0259f4b3c96752ce259b4b3496612cba5964b2a964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c32585 else (if page < 72 then 0x4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca97912f1a5e24bc297812efa5de4bba97712eda5da4bb297612eba5d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c9 else 0x4c989929323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a)) else (if page < 75 then (if page < 74 then 0x4d229a41347268d4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933a26734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc999533226634cc4998532fa65e4cba997132da65a4cb2996132ba6564caa994d32926514ca0993d327264d else 0x4daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b1136126c14d809afd35f26bc4d769ae935ca6b84d6c9ad535a26b34d649ac535826af4d5c9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3a9a7134da69a4d329a6134ba6964d2a9a51349a692) else (if page < 76 then 0x4e2c9c5538a27134e249c45388270f4e1c9c35386270b4e149c2538427074e0c9c1538227034e049c0538026ff4dfc9bf537e26fb4df49be537c26f74dec9bd537a26f34de49bc537826ef4ddc9bb537626eb4dd49ba537426e74dcc9b95371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d6 else 0x4eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a527494e909d1d3a327454e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca717))) else (if page < 80 then (if page < 78 then 0x4f329e613cba7964f2a9e513c9a7924f229e413c7a78e4f1a9e313c5a78a4f129e213c3a7864f0a9e113c1a7824f029e013bfa77e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624ec29d813afa75e4eba9d6d3ad2759 else (if page < 79 then 0x4fb49f653ec27d74fac9f553e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f929f213e3a7c64f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa4f529ea13d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e713cda79a else 0x5034a06540c2817502ca05540a28135024a045408280f501ca035406280b5014a0254042807500ca01540228035004a00540027ff4ffc9ff53fe27fb4ff49fe53fc27f74fec9fd53fa27f34fe49fc53f827ef4fdc9fb53f627eb4fd49fa53f427e74fcc9f953f227e34fc49f853f027df4fbc9f753ee27db)) else (if page < 82 then (if page < 81 then 0x50b6a16942ca85850aea15942aa85450a6a149428a850509ea139426a84c5096a129424a848508ea119422a8445086a109420a840507ea0f941ea83c5076a0e941ca838506ea0d941aa8345066a0c9418a830505ea0b9416a82c5056a0a9414a828504ea099412a8245046a089410281f503ca07540e281b else 0x5136a26944ca898512ea25944aa8945126a249448a890511ea239446a88c5116a229444a888510ea219442a8845106a209440a88050fea1f943ea87c50f6a1e943ca87850eea1d943aa87450e6a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a86050bea17942ea85c) else (if page < 83 then 0x51b6a36946ca8d851aea35946aa8d451a6a349468a8d0519ea339466a8cc5196a329464a8c8518ea319462a8c45186a309460a8c0517ea2f945ea8bc5176a2e945ca8b8516ea2d945aa8b45166a2c9458a8b0515ea2b9456a8ac5156a2a9454a8a8514ea299452a8a45146a289450a8a0513ea27944ea89c else 0x5238a46d48d29195230a45d48b29155228a44d48929115220a43d487290d5218a42d48529095210a41d48329055208a40d48129015200a3fd47f28fd51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3bd476a8ec51d6a3a9474a8e851cea399472a8e451c6a389470a8e051bea37946ea8dc))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x52baa5714ada95a52b2a55d4ab295552a8a54d4a9295152a0a53d4a7294d5298a52d4a529495290a51d4a329455288a50d4a129415280a4fd49f293d5278a4ed49d29395270a4dd49b29355268a4cd49929315260a4bd497292d5258a4ad49529295250a49d49329255248a48d49129215240a47d48f291d else (if page < 86 then 0x533aa6714cda99a5332a6614cba996532aa6514c9a9925322a6414c7a98e531aa6314c5a98a5312a6214c3a986530aa6114c1a9825302a6014bfa97e52faa5f14bda97a52f2a5e14bba97652eaa5d14b9a97252e2a5c14b7a96e52daa5b14b5a96a52d2a5a14b3a96652caa5914b1a96252c2a5814afa95e else 0x53bca7754ee29db53b4a7654ec29d753aca7554ea29d353a4a7454e829cf539ca7354e629cb5394a7254e429c7538ca7154e229c35384a7054e029bf537ca6f54de29bb5374a6e54dc29b7536ca6d54da29b35364a6c54d829af535ca6b54d629ab5354a6a14d3a9a6534aa6914d1a9a25342a6814cfa99e)) else (if page < 89 then (if page < 88 then 0x543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea839506aa0c5416a829504aa08540ea819502aa045406a809500aa0053fea7f94fea9fc53f6a7e94fca9f853eea7d94faa9f353e4a7c54f829ef53dca7b54f629eb53d4a7a54f429e753cca7954f229e353c4a7854f029df else 0x54cea999532aa6454c6a989530aa6054bea97952eaa5c54b6a96952caa5854aea95952aaa5454a6a949528aa50549ea939526aa4c5496a929524aa48548ea919522aa445486a909520aa40547ea8f951eaa3b5470a8dd51b2a355468a8cd5192a2f545ca8b55162a2b5454a8a55142a27544ca8955122a22) else (if page < 90 then 0x554eaa99552aaa45546aa89550aaa0553eaa7954eaa9c5536aa6954caa98552eaa5954aaa945526aa49548aa90551eaa39546aa8c5516aa29544aa88550eaa19542aa845506aa09540aa8054fea9f953eaa7c54f6a9e953caa7854eea9d953aaa7454e6a9c9538aa7054dea9b9536aa6c54d6a9a9534aa68 else 0x55daabb15752ae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad855aeab5956aaad455a6ab49568aad0559eab39566aacc5596ab29564aac8558eab19562aac35584ab055602abf557caaf555e2aba5572aadd55b2ab55568aacd5592ab15560aabd5572aad5558aaad5552aa8))) else (if page < 94 then (if page < 92 then 0x5660acbd5972b2d5658acad5952b295650ac9d5932b255648ac8d5912b215640ac7d58f2b1d5638ac6958cab18562eac5958aab145626ac49588ab10561eac39586ab0c5616ac255842b07560cac155822b035604ac055802aff55fcabf557e2afb55f4abe157baaf655eaabd1579aaf255e2abc1577aaee else (if page < 93 then 0x56e0adbd5b72b6d56d8adad5b52b6956d0ad9d5b32b6556c8ad8d5b12b6156c0ad7d5af2b5d56b8ad6d5ad2b5956b0ad5d5ab2b5556a8ad4d5a92b5156a0ad3d5a72b4d5698ad2d5a52b495690ad1d5a32b455688ad0d5a12b415680acfd59f2b3d5678aced59d2b395670acdd59b2b355668accd5992b31 else 0x5762aec15d7abae575aaeb15d5abaa5752aea15d3aba6574aae915d1aba25742ae815cfab9e573aae715cdab9a5732ae615cbab96572aae515c9ab925722ae415c7ab8e571aae315c5ab8a5712ae215c3ab86570aae115c1ab815700adfd5bf2b7d56f8aded5bd2b7956f0addd5bb2b7556e8adcd5b92b71)) else (if page < 96 then (if page < 95 then 0x57e2afc15f7abee57daafb15f5abea57d2afa15f3abe657caaf915f1abe257c2af815efabde57baaf715edabda57b2af615ebabd657aaaf515e9abd257a2af415e7abce579aaf315e5abca5792af215e3abc6578aaf115e1abc25782af015dfabbe577aaef15ddabba5772aee15dbabb6576aaed15d9abb2 else 0x5866b0c9618ac30585eb0b9616ac2c5856b0a9614ac28584eb099612ac245846b0896102c1f583cb07560e2c1b5834b06560c2c17582cb05560a2c135824b0456082c0f581cb0356062c0b5814b021603ac06580ab011601ac025802b0015ffabfe57faaff15fdabfa57f2afe15fbabf657eaafd15f9abf2) else (if page < 97 then 0x58eeb1d963a2c7358e4b1c56382c6f58dcb1b56362c6b58d4b1a56342c6758ccb1956322c6358c4b1856302c5f58bcb17162cac5858aeb15962aac5458a6b149628ac50589eb139626ac4c5896b129624ac48588eb119622ac445886b109620ac40587eb0f961eac3c5876b0e961cac38586eb0d961aac34 else 0x5978b2ed65d2cb95970b2dd65b2cb55968b2cd6592cb15960b2bd6572cad5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9d5938b26d64d2c995930b25d64b2c955928b24d6492c915920b23d6472c8d5918b22d644ac88590cb215641ac815900b1fd63f2c7c58f6b1e963cac78)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x5a00b3fd67eacfc59f4b3e567c2cf759ecb3d567a2cf359e4b3c56782cef59dcb3b56762ceb59d4b3a1673ace659cab391671ace259c2b38166facde59bab37166dacda59b2b36166bacd659aab351669acd259a2b341667acce599ab331665acca5992b321663acc6598ab311661acc25982b30165f2cbd else (if page < 100 then 0x5a8eb5196a2ad445a86b5096a0ad405a7eb4f969ead3a5a72b4e169bad365a6ab4d1699ad325a62b4c1697ad2e5a5ab4b1695ad2a5a52b4a1693ad265a4ab491691ad215a40b47d68ead1c5a36b46968cad185a2eb45968aad145a26b449688ad105a1cb435685ad0a5a12b421683ad065a0ab40d6812d01 else 0x5b0eb6196c2ad845b06b6096c0ad805afeb5f96bead7c5af6b5e96bcad785aeeb5d96baad745ae6b5c96b8ad705adeb5b96b6ad6c5ad6b5a96b4ad685aceb5996b2ad645ac6b5896b0ad605abeb5796aead5c5ab6b5696acad585aaeb5596aaad545aa6b5496a8ad505a9eb5396a6ad4c5a96b5296a4ad48)) else (if page < 103 then (if page < 102 then 0x5b90b71d6e32dc55b88b70d6e12dc15b80b6fd6df2dbd5b78b6ed6dd2db95b70b6dd6db2db55b68b6cd6d92db15b60b6bd6d72dad5b58b6ad6d52da95b50b69d6d32da55b48b68d6d12da15b40b67d6cf2d9d5b38b66d6cd2d995b30b65d6cb2d955b28b64d6c92d905b1eb6396c6ad8c5b16b6296c4ad88 else 0x5c16b829704ae085c0eb819702ae045c06b809700ae005bfeb7f96feadfb5bf4b7e56fc2df75beab7d16f9adf25be2b7c16f7adee5bdab7b16f5adea5bd2b7a16f3ade65bcab7916f1ade25bc2b7816efadde5bbab7716edadda5bb2b7616ebadd65baab7516e9add15ba0b73d6e72dcd5b98b72d6e52dc9) else (if page < 104 then 0x5c98b92d7252e495c90b91d7232e455c88b90d7212e415c80b8fd71f2e3d5c78b8ed71d2e395c70b8dd71b2e355c68b8cd7192e315c60b8bd7172e2d5c58b8ad7152e295c50b89d7132e255c48b88d7112e215c40b87d70f2e1d5c38b86d70d2e195c2eb85970aae145c26b849708ae105c1eb839706ae0c else 0x5d1eba39746ae8c5d16ba29744ae885d0eba19742ae845d06ba09740ae805cfeb9f973eae7c5cf6b9e973cae785ceeb9d573a2e735ce4b9c57382e6f5cdcb9b1735ae6a5cd2b9a1733ae665cc8b98d7312e615cc0b97d72f2e5d5cb8b96d72d2e595cb0b95d72b2e555ca8b94d7292e515ca0b93d7272e4d))) else (if page < 109 then (if page < 107 then (if page < 106 then 0x5da8bb4d7692ed15da0bb3d7672ecd5d98bb2d7652ec95d90bb1d7632ec55d86bb09760aec05d7ebaf975eaebc5d74bae575c2eb75d6cbad1759aeb25d62bac1757aeae5d5abab1755aeaa5d52baa1753aea65d4aba91751aea25d42ba7d74f2e9d5d38ba6d74d2e995d30ba5d74b2e955d26ba49748ae90 else 0x5e34bc6578c2f175e2cbc5578a2f135e24bc457882f0f5e16bc29784af085e0ebc19782af045e06bc057802eff5dfcbbf577e2efa5df2bbe177baef65deabbd1779aef25de2bbc1777aeee5ddabbb1775aeea5dd2bb9d7732ee55dc8bb8d7712ee15dc0bb7d76f2edd5db8bb6d76d2ed95db0bb5d76b2ed5) else (if page < 108 then 0x5eb6bd697acaf585eaebd597aaaf545ea6bd497a8af505e9ebd397a6af4c5e96bd297a4af485e8ebd197a2af445e86bd097a0af405e7ebcf979eaf3c5e76bce979caf385e6ebcd979aaf345e66bcc9798af305e5ebcb9796af2c5e56bca9794af285e4ebc99792af245e46bc857902f1f5e3cbc7578e2f1b else 0x688ee3d97d1af9f5f3cbe757ce2f9a5f32be5d7cb2f955f26be497c8af8f5f1cbe357c5af8a5f12be217c3af865f0abe117c1af825f02be017bfaf7e5efabdf17bdaf7a5ef2bde17bbaf765eeabdd17b9af715ee0bdbd7b72f6d5ed8bdad7b52f695ed0bd9d7b32f655ec8bd8d7b12f615ebebd797aeaf5c)) else (if page < 111 then (if page < 110 then 0x6998d189c5437fc631ae5f5c34b5e460b2d39da7830556ed8e601861b5186dc4e109a9a3024707ed3c5b5c32cc6cb8de41ceb385774e8e991a4bb6446404d761cdf3874712ad27dd303a89733ede71d30b24474cee379b44b1446ccce7e1a8334be6df2c6cdc63b6f368ced749c91b96068ace5cdd4233a7 else 0x65e0cc2982638686ec2d30dc78b7637058dfddbc7b81e6d82dfd5ba437296ca8d425c0a36516d0cc641cc8b8a5718ad981baa36a86fc0c04d80eb9826e4cd1c187137576dfed51dc4735836c9ad859bfdb7586f6cd97d919b7a96bbed5d1bb137c47188c815a05b3e46c24ce65853b6b372d2d959acdb682) else (if page < 112 then 0x6a7ec0a19e6b33e6efee6fd852b0e07344c929a71352c6496e59d92939bb6a16d919bbcb7a46fc8ccd1ce535826fa0cc7189639946b3ee2b9c2c31637032ca11c8ab9c56e18d8d582839ff6faed53d9c7374d64e6db41c43b0836ed0c85d857b6d77142d90dbc5397e7056e24d911b54670ccd7d1967318f else 0x33a566b6c7c19d4b11c66dacef19a33370)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12299 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12299)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 64, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg112 : ∀ i : Fin 9, wantedMask (7168+i.val)=outRhs (7168+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7177) : wantedMask i=outRhs i := by
  by_cases he0_56 : i<3584
  · by_cases he0_28 : i<1792
    · by_cases he0_14 : i<896
      · by_cases he0_7 : i<448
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
          · by_cases he3_5 : i<320
            · by_cases he3_4 : i<256
              · have h := outPg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
            · by_cases he5_6 : i<384
              · have h := outPg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := outPg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
        · by_cases he7_10 : i<640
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
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
      · by_cases he14_21 : i<1344
        · by_cases he14_17 : i<1088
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
          · by_cases he17_19 : i<1216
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
              · have h := outPg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
        · by_cases he21_24 : i<1536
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
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
    · by_cases he28_42 : i<2688
      · by_cases he28_35 : i<2240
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
              · have h := outPg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
        · by_cases he35_38 : i<2432
          · by_cases he35_36 : i<2304
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · by_cases he36_37 : i<2368
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
          · by_cases he38_40 : i<2560
            · by_cases he38_39 : i<2496
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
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
      · by_cases he42_49 : i<3136
        · by_cases he42_45 : i<2880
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
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
        · by_cases he49_52 : i<3328
          · by_cases he49_50 : i<3200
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
          · by_cases he52_54 : i<3456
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
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
  · by_cases he56_84 : i<5376
    · by_cases he56_70 : i<4480
      · by_cases he56_63 : i<4032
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
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
          · by_cases he66_68 : i<4352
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
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_77 : i<4928
        · by_cases he70_73 : i<4672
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
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
        · by_cases he77_80 : i<5120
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
          · by_cases he80_82 : i<5248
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
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
    · by_cases he84_98 : i<6272
      · by_cases he84_91 : i<5824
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
      · by_cases he98_105 : i<6720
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
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := outPg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1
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
