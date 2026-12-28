import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4dc13604d413404cc13204c413004bc12e04b412c04a812904881170458115043410c042c10a0424108041810504000fa03e40d203440ce03300c6024808e022407f01e406e01b006b01a40670190063017c05e01580550150051013c04b012802f00a0027006c01a00640180058014 else 0x7d81f407cc1f207b01ea07941e307881df07641d607241c8071c1c607001bf06f41b806b81a506901a30680195064c191063418b05d017305c816c05ac16a059016105681570548151054014f053814d053014b0524148051c14605101430508141050013e04f413c04ec13a04e4138) else (if page < 3 then 0xb582d50b4c2d20b442cf0b382cc0b202c50b102b60ad42b40abc2ac0aac2a90a982a20a842a00a7c29e0a742990a602960a5029309bc26c09a8268099c2660990262098425e096c25a0960256094c250093823d08ec23a08e423808d023208c020d082c20908041ff07f01fb07e41f8 else 0x10cc42c106c416103040b102840910203fc0fec3fa0fe03f60fd43e80f7c3d60f4c3d00f3c3c90f083c10ee43b60e7439b0e643960db436b0da83680d9c3660d943510d4034f0d3834d0cfc33e0cf432f0ca43270c903170c503130c183030c083010c002fd0bc02e10b7c2db0b642d7)) else (if page < 6 then (if page < 5 then 0x1428509142050514104ff13f04ee13b04eb13a84e913a04e613944e4138c4e213604d613544cb13244bd12ec4b912d84b512d04b212c04ac12ac4a71298496124c48f123848d120c47d11f047b11e847911e047611d447411c845a1148451113c44d113044b112844910ec43910e0435 else 0x17905df17785dd17645d817445cf17285c817085c016ec5b316b45ac16a85a916a05a0167459a166459716585901624585160458015fc57815d056d15b056b15a854d151854014fc53e14f453c14ec53a14e453814dc520147851d147051b146851714505131448511144050f143050b) else (if page < 7 then 0x1b706d71b446cc1b1c6c51b0c6c11af86bb1ae46b71ac46ab1aa86a81a906a21a746951a2c6891a0c68219f0653193064b1928649191c6461914644190864118fc63018a862918a0627189462318886211860617185460d1828606180860017f45fa17e45f217b45ec17a85e917a05e5 else 0x1eb07a91e7c79e1e707971e587941e4c7911e4078f1e3878a1e247881e187841e0877b1de47781dd47651d7c75b1d547431cec73a1ce07311ca87281c9c7261c947241c887211c7c71e1c6c7191c607131c3070b1c247081c187021c047001bf06ef1ba46e81b9c6e61b946e41b8c6de))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x214084f2118834209c8242088821208081f20648172054813204480e201c8041ff47fc1fec7fa1fe47f51fd07f31fc87f11fc07ef1fb87ed1fb07eb1fa87e61f807dc1f687d91f607d71f587d51f507d31f447d01f347cc1f2c7ca1f247c51f007be1ef47bc1eec7ba1ee07b31ec87af else 0x257895d257095925609562554950253493d24b891a24589152450913244890b24148fa23d88f323c48ef23b48ec23ac8e823908de23748db23688d923608d723588d523508d223388cb22ec8b922d88ab2264895224c890223c88e223488c222c88a2224888221c88321c886f2154852) else (if page < 11 then 0x2944a4e2934a48291ca462910a432904a4028f8a3d28f0a3b28e8a3828c4a2c28a8a2928a0a272888a1b2858a0f2828a092820a0728189ed27a09e727909e327889e127789dd27509d026f89b926c89aa26709962654994262497c25cc97225c497025bc96e25b496c25ac9662588961 else 0x2ad8ab42ac8ab02ab8aac2aa8aa82a98aa42a88aa02a78a9c2a68a982a50a922a40a8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca822a04a8029fca7e29f0a7929e0a7729d8a7529d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca662990a632988a602974a5c296ca5a)) else (if page < 14 then (if page < 13 then 0x2f80bde2f70bd82f58bd42f48bd02f30bca2f20bc62f10bc22ef8bbb2ee4ba22e80b9e2e70b9a2e60b962e50b922e40b8e2e30b8a2e20b862e10b802df8b7c2de8b782dd8b742dc8b702db8b6c2da8b682d98b642d88b5f2d74b5b2d60b562d50b522d40b4e2d30b4a2d18b442d00b3e else 0x31f0c7831d8c7431c8c7031b0c6a3198c643188c603178c5c3168c583158c543138c4c3128c483118c443108c3e30f0c3a30e0c3630d0c3230c0c2b30a4c273094c233084c1d306cc163050c123040c0e3030c083018c042ff8bfc2fe8bf82fd8bf42fc8bf02fb0bea2fa0be62f90be2) else (if page < 15 then 0x454514f451514344ed13544cd128449911b446510f443510643fd0fe43d50f443c90ee43a10e743990e243750db43650d343450cf43290c8431d0c543050be42f10b742d90b042bd0ad42a90a942990a54280c9e3270c9a3260c963250c923240c8e3230c8a3220c863210c823200c7e else 0x490524048ed23a48e523848dd225488d221487d21d4859215484d212483d20d4821205480d1ff47f91fc47d91f247c11ee47b11e347851df47751d5474d1d1473d1c9471d1c5470d1bc46e91b846dd1b546bd1a9469d1a5466d199465d18e463118b462518545f517b45b916c458115e)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x4bdd2ef4ba92e94ba12e74b992e44b752d84b5d2d64b552d44b4d2d04b2d2c84b192c44b092c04ae52b64ad12b14abd2ad4a9d2a44a8d2a24a8529a4a612974a592934a352874a1528349dd27649d527449cd27249a9265498d26249812584951253494924f493924c4919244490d242 else 0x4e713974e513934e3538a4e213824dfd37d4ded3744dcd3724dbd36a4d993654d913634d8935c4d613564d513524d2d34a4d253474d193454cfd33d4ced3394ce13374cd93344cc132e4cb132a4ca13274c893204c7d31e4c753184c593144c4930a4c213064c112fd4bed2fa4be52f8) else (if page < 19 then 0x527d49e527549c526d49a5265498525d496524d490523548c522d48a5225488521d486521148351ed47a51e547851dd4765165457513d44e513544c512d445510943150c142e50ad4275095423507d41e5065418504d4105039409502140750193f74fd53f34fc13ba4ed93b14ead3a4 else 0x547951d547151b54655165455508541d506541550453fd4fe53f54fc53ed4fa53d94f553d14f353c94f153b14e9539d4de53714d053394ca53254c8531d4c653114c153014bf52f94bd52f14ba52e54b852dd4b652d54b452cd4b252c54b052bd4ac52a54a652954a4528d4a252854a0)) else (if page < 22 then (if page < 21 then 0x5821604580d5ff57d95f357c95f157a55de57455cf57355cc56f95ae566159655f157b55e957955e157755c156e55b1565558d5605551553554954f553954d5531549551d546550553f54f153a54e553854d953554d153354c953154c152f54b952d54b152a54a5528549d5265485520 else 0x5c257075c0d6fe5bf56fb5be56f65bd16f05bb96ec5b8d6e25b796d85b496cf5b396cc5b2d6ca5b1d6c25b056ba5ae16b55ac96b15ab16a95a9d6a15a8169f5a7969a5a516905a3966f59a5668599d65f5969657591d63f58f963d58d162d58b162b58a96275895624588961a585560c) else (if page < 23 then 0x60b1827608d81f606d80a601d8015ff17fb5fe97f95fd57f45fcd7f25fc57ee5fad7e55f7d7de5f757db5f617d65f517d35f297c95f217c65f117c15ef97b75ecd7b05eb97aa5e997a45e6d7945e4178f5e317865e1577f5de57765d9d75f5d657545d4174f5d357405cdd7315cb9711 else 0x65a9962656d95464f993d64e193064b592b64a1927648d922647d91d646d91a64659186459913644990c64158f963dd8f5639d8d863558d363458cd631d8c562f58bc62dd8ac628d8996259895624988b61f587461b986c61ad86a619d864617d85d61718516119843610183c60ed839))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x6b91ae36b69ad76b39aa86a95a9a6a59a936a45a8f6a29a7d69dda636971a556951a4468fda2f68a9a246885a1e684da126841a0b6821a0367fd9fd67e19f267c19ef67b99e867959e467899d967619d767459c667059bc66ed9ba66d59b166bd9ac666d9986655992662997c65e1973 else 0x70b5c2c70a5c277091c237085c20707dc1d7069c117039c0d7029c087019c046ff1bf86fddbf66fc1bed6f79bd96f4dbd26f39bc96f09b886e1db846e0db7f6d89b586d15b446d0db3b6cc1b2d6cb1b2b6c8db206c65b186c4db116bfdafc6be9af96bcdaf26bc5aee6bb5aec6badae9) else (if page < 27 then 0x72e5cb772d9cb572d1cb272bdcae72b5cac72adca972a1ca77299ca37289ca17281c9f7279c9d7271c9b7269c997261c96724dc917241c8d7231c8b7229c85720dc7e71edc7371c1c6e71a1c677195c4f7139c4d7131c4b7125c487119c457111c437105c3e70f5c3c70e9c3870d1c33 else 0x7481d1f7475d1c746dd1a7465d14744dd10743dd0e7435d097419d057411d027405cff73f9cfc73edcfa73e5cf873d9cf473cdcf273c5cef73b5cea73a5ce77399ce37389ce1737dcde7375cdc7369cd97361cd77359cd4734dcd17341ccf7325cc67315cc37309cc172f9cbd72edcba)) else (if page < 30 then (if page < 29 then 0x7675d9b7669d99765dd957631d8b761dd8675f5d7b75e9d7775d1d7375c5d6f75b9d6d75b1d6b75a5d677599d657589d5d7571d577555d537549d4e7535d4a7509d417501d3f74f9d3c74e9d3974e1d3574cdd3274c5d3074bdd2d74b1d2b74a9d2974a1d277499d257491d237489d21 else 0x7861e177855e14784de127845e10783de0e7831e0b7829e097821e067815e04780de0077fddfd77dddf577d1df277bddec77addea77a5de77769dd97751dd27741dca7725dc67715dc176f5dbc76eddba76e5db876dddb676d5db476cddb276c5dac76adda77691da37689da17681d9f) else (if page < 31 then 0x7a09e817a01e7f79f9e7d79ede7a79e5e7879dde7679d1e7379c9e7179c1e6f79b9e6b79a1e657991e627985e5f7979e5d7971e5b7965e557951e4e7935e4c792de4a7919e4378f9e3d78f1e3b78e5e3578b9e2d78b1e2b78a9e2978a1e267895e227881e1f7879e1d7871e1b7869e19 else (if page < 32 then 0x7b6deda7b65ed87b5ded67b55ed47b4ded27b45ed07b3decc7b2deca7b21ec77b19ec57b11ec37b09ec17b01ebe7af5ebb7ae5eb87ad9eb57ad1eb37ac9eb17ac1eaf7ab9ead7ab1eab7aa9ea97aa1ea77a99ea57a91ea37a89e9f7a69e987a5de957a49e8b7a29e877a19e857a11e83 else 0x1f617cb9efb7be9ef97bd9ef57bd1ef37bc9ef17bc1eee7bb5eec7badeea7ba5ee87b9dee67b95ee47b8dee27b85ee07b7dede7b75edc))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2079 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 31, refAt (2048+i.val)<8034 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2079) : refAt i<8034 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2980, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2079) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2980, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 103943558116745337 167273039870759718 48344806948803226 273104152284831794) (.w4 47781839781565454 162907566387827682 292250291763219214 128149753357836411)) (.seq (.w4 105343446946482870 80436532037754546 47359842106411358 47500356215833918) (.w4 125470642789485486 55241270380662274 214139267738047194 48063323377570450))) (.seq (.seq (.w4 100137087437050518 47781839788383826 270576060302854938 99853585261725566) (.w4 99999614142062714 35114014093156470 126176172849435254 103943553759645166)) (.seq (.w4 179797636984017702 181063883505996442 163330916947927134 92536490133359390) (.w4 48486768464823634 128569066635986270 281407724057989654 282926434334870446)))) (.seq (.seq (.seq (.w4 283383692645175862 47922629017935735 128569066635986254 292285476059419158) (.w4 183034264228274209 201330240782408446 167832068536865994 273104152175252126)) (.seq (.w4 96758734877689450 48486768464823634 47500356241524062 105202739321833802) (.w4 175997694805609154 75367963855359558 106890408245108827 182471726537055218))) (.seq (.seq (.w4 274797503273180782 292243694796218398 47923814218145362 128569066635986254) (.w4 96906657850135062 215932572371198002 128569066740456086 231838717299855894)) (.seq (.w4 247630516537068130 47500356420700958 179089912118184602 99576744555778954) (.seq (.w4 207102289088449306 47360623954692894 47500356241524030 162907566387827682) (.w4 259562666766174990 247492373241730082 172760543412160570 86629917876884246)))))) (.seq (.seq (.seq (.seq (.w4 273104152289681246 47781839823112658 88595689925314802 48205143164781922) (.w4 128569066635986262 214135299113423382 96900125383270486 243266713790220947)) (.seq (.w4 283945062021142986 75367366876797822 291262767032770590 96903840331014226) (.w4 57775193798019870 96758837914961282 47642103016523090 48063323377567046))) (.seq (.seq (.w4 162907566387827682 289998182638357262 81841535092498526 9361635240644118) (.w4 273104152129380466 281406066152507858 248762407793265582 180362416510276150)) (.seq (.w4 179097084939018058 99576744555778954 270823031726607922 286479217157931294) (.seq (.w4 240033049957441650 164035046835035038 124772384362400762 273107175798803730) (.w4 179089929298577878 99576744555778954 291546557006159678 179372971943958047))))) (.seq (.seq (.seq (.w4 232993744728820310 258753163120020382 95071070392619834 289428944836958298) (.w4 273104152174987970 47924067663939178 47359842065253710 48486901646820670)) (.seq (.w4 47500356215833950 83673618792647598 175997694578984282 99856286829186630) (.w4 114490232510515855 287464882071604218 47923814426282782 169805296754820430))) (.seq (.seq (.w4 48205143275672570 214137201851827542 48486768588034706 128569066635986270) (.w4 225077330669146646 95358558482532950 74944974008688750 291820983938386014)) (.seq (.w4 96478338010126922 100137680262470842 50457089051270738 54959593463154330) (.seq (.w4 105202713551243850 179938060827694070 180078729669839754 99995460842883542) (.w4 289288808783874202 291539165314090370 289994699524218686 179089920708381002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 167412213943047050 126842452127979038 214135127474249290 280989620981961362) (.w4 109847295649187470 291819489204702326 77483166462577658 172476654663699226)) (.seq (.w4 180080151412806362 179937987881931766 105210169755898514 49618299122556978) (.w4 47924067630384538 48486901646820686 48063323377567070 162907566387827682))) (.seq (.seq (.w4 284615236942498574 355256169464910 99291369853491614 110411954792897178) (.w4 163753060608966862 103937768560205394 244112653821119330 48628244812864582)) (.seq (.w4 99151130559972798 30047636477909242 9923064624250890 112663720462975698) (.w4 163190115094695066 47366499308868198 47781839781561662 162907566387827682)))) (.seq (.seq (.seq (.w4 102536110309051150 82123457904708362 111822894687360543 358911125684322) (.w4 51581361234052454 176982801341285822 6969806525633590 9086465126501466)) (.seq (.w4 79170916734140622 163190115094825810 47218872854055710 47781839809086922) (.w4 162907566387827682 167838304905923342 82125579445930762 290696454126902158))) (.seq (.seq (.w4 91556407336340322 291538534012196659 228038813860561142 67483636510032974) (.w4 112806498003256294 113508222702523934 47923608208089182 128569066635986254)) (.seq (.w4 289998182635999766 291575397884300130 111817994127743413 269025329058879826) (.seq (.w4 23856187801537618 177266178798059530 110411954887136166 273104152030806274) (.w4 73536928995018050 172195351441638738 634367831935882 239042793655703854)))))) (.seq (.seq (.seq (.seq (.w4 171210055940377658 103236507713344262 179096788319412318 167838304905923342) (.w4 82122800602090338 162907566387828518 112343806650815262 95111692246909174)) (.seq (.w4 16115552682967481 110275271747505258 239607057929929702 110411954887133662) (.w4 8655632651588294 79593129239315898 182190234375621454 82123225977258082))) (.seq (.seq (.w4 172195488911660838 273104152293482550 89018052714104130 175997694578722130) (.w4 281407646807559750 3486467712426034 91447578394823777 64530850780482169)) (.seq (.w4 51728833144751926 52151573912946890 99433923935537634 7529667256486794) (.seq (.w4 121809307636531958 163753060716452418 43845836353149706 176422209215463438) (.w4 228945819528927594 100418042694010541 101684723035736098 245940330803960170))))) (.seq (.seq (.seq (.w4 100137804665525618 65655629678059090 60307471946287146 175997694579246434) (.w4 281407646807559750 278454375696113714 124068709652400163 22032328660064942)) (.seq (.w4 35115259658667939 176982801341285430 255791963580466870 50455981115116318) (.w4 75407443269847818 74981223537773601 79448560758883857 273104152115483174))) (.seq (.seq (.w4 184122081566066134 101685096705233738 75370819949369706 52144680441285406) (.w4 281406066152507434 218779597579817630 47500356241527582 162907566387827682)) (.seq (.w4 25410450338679566 8235430398206002 102534692962109990 124909904888629343) (.seq (.w4 168819747722954846 278316399875134146 169807117822396722 100140987404719830) (.w4 4779 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2013,495224983039720270449546854419),(2070,42374274322889786840585635331864231955),(676,42374274310508269683835862512558899219),(2073,11196514083751165500666618091143187),(2060,94568872640531),(1415,154914517250920824297601523822060469237852421933482003),(1484,1143927628882880460034210652305),(2071,166139032569114082087257753499332353970326312833523731),(675,9371657643955940237331),(24,2865991525109282008856677836265811298835243027),(649,927851484870311955),(429,326705303921905149062884336267427991248915),(488,113643749982281690096525353),(532,927851484601843731),(526,6021551049769919207885770814162671480692998163),(1194,306882216946130860762808982248855666213083537738411894566320608035894953175387773318478327692322991775763)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47500356322926161 47781839785232850 179089920708381002 99576744555778954) (.w4 167697567253339966 10736364902484834 35117046329311570 239608153133094102)) (.seq (.w4 100138118240474026 109885967416630866 37090966053913677 124626222174248054) (.w4 204281948329938382 109009295868758766 105345139027938762 244113031576914770))) (.seq (.seq (.w4 118856148465550694 68753962333998338 114883961826643162 37935717509431822) (.w4 206393229698603370 220046239333287270 84515870473655982 71552045751202)) (.seq (.w4 239606645551726602 182327716284142510 99577143916168630 52151573912949294) (.w4 81559086124960210 105345139073812822 99434207432870962 81141537959773506)))) (.seq (.seq (.seq (.w4 79166295385901330 88877929554282591 103937351795804790 281126866458347778) (.w4 228068704703188230 24840872231935798 104928711862324466 99577143919974122)) (.seq (.w4 56086464095130158 116179344352518251 205413350284006590 76211585571951678) (.w4 100137731681099882 169521519551251786 47923608089073458 169098508272993614))) (.seq (.seq (.w4 109853944053041246 47218872692312350 38773906203939750 71616464879626) (.w4 93136204975637470 90567286095808857 254668215475833462 93101424218021686)) (.seq (.w4 352760718628150 165723372776129510 105345139000543582 81700588233493350) (.seq (.w4 168960515218277714 109853944053041246 47361199322761502 217513302696887614) (.w4 36380651668571214 124630869318636606 98448198897569230 118434387007179506)))))) (.seq (.seq (.seq (.seq (.w4 75370085504191734 47642695772473546 169521519602500934 47923608089073458) (.w4 109853944053040462 47361199322761502 101403461742986558 48630843311458215)) (.seq (.w4 69455790947370486 175997694579246434 93136071760219718 120120646766232101) (.w4 228913057488635782 173601261759432918 100139724606477998 81559618670894674))) (.seq (.seq (.w4 81138376912472930 98589615041087774 71009047634086518 88877920846940102) (.w4 93100084235011486 291968498878060266 19774791825556134 262546856121270282)) (.seq (.w4 177266178789016322 124345150927999910 84374579097176862 179089912118184418) (.w4 102536110142065422 208505065143864242 172197288547128202 73297634939833074)))) (.seq (.seq (.seq (.w4 18508549574560961 228206994970053434 239606645519615054 273104152187573166) (.w4 41166897601022730 115195736807906422 54255940336293370 48344806930974386)) (.seq (.w4 162907566387827682 188348814775749390 14707593693828930 115200272126640130) (.w4 37091198029727606 72272314601505538 173324515531098954 163190115132705678))) (.seq (.seq (.w4 273104152176955938 81559086124959178 99577238401779026 103937669640298302) (.w4 208505095207454978 172197288547128202 114914326127875907 206394238962173950)) (.seq (.w4 36387600822109238 80439809072368278 81138278118525278 493313666257830) (.seq (.w4 35114014118190146 219166364752222874 101686338057997094 37090365030072830) (.w4 14991452458386178 352576029000782 239613341406003214 163330835415765934))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47218872644207954 162907566387827682 167838304905923342 211592726416266) (.w4 88878797130498490 265783878499371638 118431371726488322 169097636388474102)) (.seq (.w4 99292533760264962 89021514565622174 103937850028924978 81700588233493350) (.w4 47923814250649710 84098983769605454 172198680073278110 281407616682759302))) (.seq (.seq (.w4 179089894937790938 99576744555778954 39336508117911587 115758815470882134) (.w4 51582340403239274 70972225161814 118997431226015014 163893793910099206)) (.seq (.w4 73536929205390110 175997694578722130 281407646807559750 101686050212356146) (.w4 17950298376931927 284647271875939130 239606645519615054 273104152187573166)))) (.seq (.seq (.seq (.w4 211463094023457546 38632447010865974 51582340436400166 36381467537512702) (.w4 116745360921789138 55805440024057022 174027189559429386 73257043282039626)) (.seq (.w4 98448568401467206 165441914834848498 47647974285578854 84374823704528198) (.w4 92959677377611322 102532377765414242 82123676835187634 47218872692312970))) (.seq (.seq (.w4 47923608089073458 172198680066983246 281413457749807786 162907566387827682) (.w4 73681543789382414 284221919732238570 89160018610690978 126456363529210382)) (.seq (.w4 38492431274549046 262546856121270282 176982796988258970 124204409144544294) (.seq (.w4 163466844050491426 92537353421785886 88737552702178774 167834572587338582) (.w4 109850783047551842 99431140846536990 208926242469125950 168113406049457958)))))) (.seq (.seq (.seq (.seq (.w4 179089912118184210 99576744555778954 256071870836017247 176982801196844006) (.w4 113508261357227142 81560074083436638 179089912118184210 3451197610461966)) (.seq (.w4 175997359720958210 75405364430573126 79167167451432377 47218872854055710) (.w4 99432493709067722 206820805506862002 47218872662559206 167830913049757130))) (.seq (.seq (.w4 65204238364379914 37932380305819358 248898107218402374 191059719753369802) (.w4 352760718623822 239605825213238310 117167435996664750 182187309512986058)) (.seq (.w4 100139780440787038 47781839794150994 102671212633727026 172198680073276466) (.seq (.w4 99431140846539434 179089894937796414 99576744555778954 127579716669966431) (.w4 210475922460314942 127020984327144422 75368522165721782 179093708981212966))))) (.seq (.seq (.seq (.w4 99576744555778954 105347132052545342 71542500589666 177262489632971090) (.w4 60413868069557158 240311561432014126 290836212472645303 120966201326372778)) (.seq (.w4 41315032093494670 254527271711736490 47923118462145430 48344806930974030) (.w4 69068943363083094 28930133289538113 38632442701218462 18508064233686086))) (.seq (.seq (.w4 69035524159243290 47642103198454366 103658131718079814 60449833111454730) (.w4 124589969492350030 233104177893413782 47360009584314202 128569066635986238)) (.seq (.w4 289998182635999766 183178338782745250 176418295369143374 74950424219291102) (.seq (.w4 25403367995542254 278456553375861286 3453198990644006 48486768674671538) (.w4 128569066635986270 289998182635999766 196082612046992034 5131504912738))))))))
def a1 : List (Nat × Nat) := [(780,49328122474666539803609300665797713310228695638032),(2075,6369270882986878359718880862265363),(489,132386453901671256282153110),(513,299337460169443246947954965993049208081988406701793299),(535,34231150347683657181951880446037303315),(1795,1117005970708299795),(429,12053451526205994888069127681961832938884178075396036180041747),(24,349852481092441651471762431184791418314771),(1194,64306597192184829351438339800133009427)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168154448689828521 118858738275915541 38776908433394294 35114735636913974) (.w4 177266634255040526 124204409151624102 89018052924476190 207977995325868318)) (.seq (.w4 101122215460669245 110978469598006342 23995752763819086 239606684174451686) (.w4 111821335584775234 182190234318998618 273107442239209718 179089912118183754))) (.seq (.seq (.w4 99576744555778954 103937107174170430 92536958275979179 47360623744845138) (.w4 47500356241524030 45811446294288867 103238187087202299 114067904234720058)) (.seq (.w4 113508145276589598 289997929207105450 95072048582592766 201330107647854506) (.w4 179093953714263766 99576744555778954 3453190369386302 104358907138049963)))) (.seq (.seq (.seq (.w4 124909904774466107 92120019828410038 182893951893839698 82830847505666778) (.w4 8655607013378130 278456553237054162 273104152025958314 47781839819180498)) (.seq (.w4 83669886423075062 175997694578984282 281407646807559750 3486381876650034) (.w4 188946144831801361 174730563337524106 115864245138428778 66218562388297062))) (.seq (.seq (.w4 73679745240203814 69033264970270746 254526850804941374 163893793980619826) (.w4 102107291970767646 215967012540844810 25408088192521098 273101347511274762)) (.seq (.w4 198793942195012159 162907566387827962 188978365765849958 51582726926698941) (.seq (.w4 50034197963543234 273104152198714770 88455755600300270 215964182087273302) (.w4 126598342320001930 91133998597834247 127162898534308794 54258040766537086)))))) (.seq (.seq (.seq (.seq (.w4 109711420035105342 102670503876300302 128004162481233986 215965474889206958) (.w4 163047414657258274 92536490133361182 93382031545140562 175997694578197826)) (.seq (.w4 281407646807559750 111780856522154034 20239348435189998 106468732463940165) (.w4 107735112222836394 100421199583316934 244390904182375943 37931839106647558))) (.seq (.seq (.w4 493764492591678 239606645552119818 273109731350090670 237072416222972726) (.w4 177405004994904594 112663720338853034 55804744203177114 264944620490922682)) (.seq (.w4 104080670642344762 81000658773805962 273106093539530330 50456101198432074) (.seq (.w4 167697567231576334 49618385024127650 128569161002976594 105347380983304726) (.w4 281413376233900786 282958104343515963 8377176063056650 54297820623867002))))) (.seq (.seq (.seq (.w4 179094731188146857 99576744555778954 102533558912619166 173212769070555110) (.w4 107597295221410925 3491587224048442 228206909000844365 36386041826319002)) (.seq (.w4 117167818199600434 35115259658670907 177266178799245654 111256396999365542) (.w4 218640973125323842 91275586340719498 273106600345671258 179089912118184210))) (.seq (.seq (.w4 99576744555778954 105347131938644018 249782445336627922 249741462675856049) (.w4 249782445336632914 355286173292885 36387965882144838 205693983267029990)) (.seq (.w4 114073135398458374 113508222706719370 47781839809092538 162907566387827682) (.seq (.w4 167834572587338510 3451042827668322 290556407191543614 3456656342719418) (.w4 6966727096703931 249324034888764242 93804708037069490 201327762602133762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102673501832287958 81706446526812714 179089912118184638 99576744555778954) (.w4 105204401585590942 88033878252230727 240452526658492638 100141395281641718)) (.seq (.w4 47781839815384658 179089920708381002 99576744555778954 46802135368831646) (.w4 114068780141708210 233131660304128942 35121328567946122 180357597632337498))) (.seq (.seq (.w4 110134379804300290 165585014582221578 175997694788571750 281407646807559750) (.w4 102532382171537458 198834508096670638 104217284843869061 214977623711880702)) (.seq (.w4 250027804064815058 126596482581596566 239470245955572986 111962425365960754) (.w4 215965474889206958 163052001864258338 96759267619050014 47361014586869074)))) (.seq (.seq (.seq (.w4 128569066635986238 289998182635999766 254073973349878702 124485892700706094) (.w4 88033878324220706 97604083213076930 249747428644951786 100137851851705262)) (.seq (.w4 47924067657391698 48063323377567054 162907566387827682 38456625255615246) (.w4 36388653213876226 176982801234726186 38919783761941046 6122516683101778))) (.seq (.seq (.w4 27092505788356174 164312132229201962 249742454915534286 165582639511442026) (.w4 200946567110656722 254140531533876721 102670512639514189 98589825630276382)) (.seq (.w4 31039129761781267 36384422488899626 198800066974520214 25408101112154866) (.seq (.w4 124312454567894766 200904158460711478 200905949575812687 82408171196978162) (.w4 88461845908622182 198793143307536626 47781839781568350 196401782990607951)))))) (.seq (.seq (.seq (.seq (.w4 33147460400907166 207103578793776022 99579527759992398 273104152174464582) (.w4 86063639238870474 47360623744845138 47500356241524030 105062001833478474)) (.seq (.w4 282539125981124550 39339779976437818 76639755099244590 214827879564498) (.w4 72269879437623702 83812999027169622 125189614503658506 164034930879435694))) (.seq (.seq (.w4 73536929103155818 179089912118183666 99576744555778954 200946798877286206) (.w4 14286042827920977 17662741634154510 1486314278164910 251154653047358478)) (.seq (.w4 163049442065714626 92537598134784546 25404557653772530 102676615614766830) (.seq (.w4 47922706264692114 170790158452983118 289992801117083782 179096788409456070) (.w4 99576744555778954 214140676410640678 194291287623112083 87896727063694206))))) (.seq (.seq (.seq (.w4 273104152099490198 47923814215910722 128569066635986254 281407586619036182) (.w4 31039128607498078 36522372514520878 176422179152399822 194294422974176110)) (.seq (.w4 88458495895344658 47360623744845138 47500356241524030 179089920708381002) (.w4 175998596676788030 274794917558160142 282398620424536786 198826992171032414))) (.seq (.seq (.w4 198800462040473449 10731339790753410 77083936361234 118999823743650194) (.w4 100138302938877470 47781839815384658 179089894937790806 99576744555778954)) (.seq (.w4 167697567417568086 232539582946413410 273104152197534778 175997694578197826) (.seq (.w4 99434074364120646 194326441776583682 493644450699957 10766772205191170) (.w4 177124195917433618 99436157541616470 47922706273470750 198832257697383758))))))))
def a2 : List (Nat × Nat) := [(1194,7849926415061624676689250463883283),(1477,225446177829050615322627143336335830032735665788405269623107477523),(1656,7849926414759762134147419016929414),(510,8855446032624139608083),(654,1228113899115955196763739529361),(143,8855139796094808219667),(1466,62267059119437399013818387),(385,9371657643957148434451),(1230,39881383628527304494851013156428054547),(1553,42540468478791787598063782820715946003),(1713,348491517778257370732024092833973929238547),(1774,4868283437005425428644614948364307),(1805,1144026468960944147),(24,7379472337690774700051),(1380,2509133317715518309408415241528620063289704467),(1412,57450358204906763425049786086362193403785881315834643307576181569501754785811)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99576744555779601 103380273238444830 41594694791763475 220048717586697606) (.w4 36383112509983122 265364329007879894 198795501309201886 88458568853424882)) (.seq (.w4 47218872678025566 167691764924746666 52149894563957602 175997694578722130) (.w4 100137761805897286 85365874520301138 196124229226763795 273104152102245906))) (.seq (.seq (.w4 162907566387827682 205658722650753806 126597247229695766 175997694578722130) (.w4 281407646807559750 102671126795067442 73959240253609751 228209150048832278)) (.seq (.w4 38779309379749894 239606645519614630 279718350215777166 57779016252066042) (.w4 167834572587337998 47922706273470750 128569066635986254 273104152115483158)))) (.seq (.seq (.seq (.w4 177264267766990194 72273796459959535 36381467555601478 117452011893361710) (.w4 289994579220174062 47922706273470750 128569066635986254 273104152115483158)) (.seq (.w4 72239270342886770 127579643630652298 188521462806285366 289995940577083650) (.w4 52149894563959458 175997694578722130 100137761805897286 198800290134695506))) (.seq (.seq (.w4 201327698214556911 47781839808960214 162907566387827682 167025336210361102) (.w4 775196542049337 27092179116825486 128001887199236650 215545508700553422)) (.seq (.w4 264659877121036938 289994574922582762 52149894583094114 175997694578722130) (.seq (.w4 100137761805897286 254286044918783570 121809565540884277 17665146988468754) (.w4 118433923094742026 124485871241989582 254248618703651074 289992801003047858)))))) (.seq (.seq (.seq (.seq (.w4 218075867246430998 179089912118183370 99576744555778954 281406105016929054) (.w4 126988158803973650 207977016116708658 41588681782271797 84938250537864582)) (.seq (.w4 273104152098053902 102530466535900778 124488584674248050 124345185193367602) (.w4 207945392262417886 52149894643654706 175997694578722130 100137761805897286))) (.seq (.seq (.w4 198800290134695506 93240233336149231 109708770120503998 9078708398527598) (.w4 174591432212283598 99295862322828126 201333028255636086 67490740526187958)) (.seq (.w4 198799461335894934 88737810401265258 289991035761789534 99434164563020566) (.w4 82125828623764326 47781839781566518 162907566387827682 49055349169130254)))) (.seq (.seq (.seq (.w4 88002182571294818 103374290185554326 118994351824739387 72275664661026031) (.w4 357824498963694 99291369635774722 104082947036746554 103937420609264030)) (.seq (.w4 240030254109231470 163753060792473178 81700601002398310 102532382171537458) (.w4 52149894655445862 281407114316678514 179089912118184402 99576744555778954))) (.seq (.seq (.w4 177264267759258398 42432402145711343 237494573891518870 227079939609004038) (.w4 237214211332443182 36381179970650370 117452011893362190 163190518834468078)) (.seq (.w4 99434164499718194 254243769558571062 47923814434015518 128569066635986254) (.seq (.w4 273104152115483158 99291103523542255 185287945249820038 80997209841535342) (.w4 118436873769257866 163611129358781898 84380458807398958 179089912118184210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99576744555778954 180358224601485982 127157748923536223 289995347962959942) (.w4 198794401925632862 47781839781566518 162907566387827682 49055349169130254)) (.seq (.w4 174479406491705150 97467825545092449 180220420578284382 47922706324720414) (.w4 128569066635986254 49055602571678230 53974395706245218 88314519900719318))) (.seq (.seq (.w4 171071654890510446 169805034677147746 85359814534960138 273104152115481466) (.w4 81560073942664650 84092107478338058 47642103015998786 48063323377567046)) (.seq (.w4 99436157427714838 128569066670327154 76357592018948630 24004321075464246) (.w4 126319663317450766 79630568514327446 121810553247963981 23582113053478182)))) (.seq (.seq (.seq (.w4 31322129190420690 79590861563954202 233521107685673758 115476309656142178) (.w4 177405009453321550 31322751104422806 233557673824683034 71144950060882958)) (.seq (.w4 9079855143127878 219628188723773646 80439809202914314 102530466504443218) (.w4 34551295057305322 26678333246997166 244075044820947498 176418157881297426))) (.seq (.seq (.w4 34980608135073166 101964522921328646 84941205529370698 224546905497212106) (.w4 244250132239943762 264659877189852142 79590234446039350 273104152175252010)) (.seq (.w4 57774330299221314 47923023944943434 48344806948799822 289998182636000226) (.seq (.w4 215961781153632930 278454092255400842 1625732168783378 70375188529606) (.w4 237214211332446518 163190089189103954 233594455973889330 200908019760832585)))))) (.seq (.seq (.seq (.seq (.w4 273104152216930670 47923023959098986 128569066635986254 49055602571678230) (.w4 38780619112616799 35114757111743706 96060648098040742 169807293842790562)) (.seq (.w4 96759688433964234 48205143164257618 80720369283958102 7251191182591306) (.w4 118719499617246802 36387343260260846 278456454629755818 99856376964384114))) (.seq (.seq (.w4 215967059892830306 88599370742306322 175997694579246434 77338288692334150) (.w4 99858631947128110 79588546553645922 240310371820313266 289992800952458986)) (.seq (.w4 128569066635992894 243868949681738262 2604779773170805 234541307318408431) (.seq (.w4 24706217402892866 96060373219871654 169807293842790562 66219348518180042) (.w4 31319844378057478 74950153695597470 240450220054349106 165866463717300322))))) (.seq (.seq (.seq (.w4 80439809133187618 47781839823112626 83669912193665494 281407724010014042) (.w4 167688822872148906 243130601856635554 179089903527987446 162907566316655498)) (.seq (.w4 79590260338138858 244250132456184595 255797813466040470 243830883384630626) (.w4 215969095511378862 52151573912950290 47924067621996978 48344806948799822))) (.seq (.seq (.w4 179089903527987446 99576744555778954 3449565417119550 1619020148938259) (.w4 16117923510682002 166988206167359550 84941205393309706 218073809876229902)) (.seq (.w4 112667792091977430 99432532504284334 52151573912949278 47781839808956010) (.seq (.w4 162907566387827682 99862098030299918 198830015713837154 127578543953748077) (.w4 239611228486173670 126455805200894230 9365187001649518 4747))))))))
def a3 : List (Nat × Nat) := [(1427,1020129091371775352949429215372),(265,215079559924067004806935760172588038512654),(1477,9372026976508981518355),(1806,9736188027182589478650269182197917),(1560,35352881073544690152733830297355803834755819864083),(245,3204935191929342530153628293029902),(56,1337048088879749054376566972584),(1659,1561222323857917111521673484968889522703196176),(1339,2676263667173074470933619342642502400993386515),(1412,61964827727587435978301459),(1186,59685982763317173825460701034827753846969521974634059094471480299872601979618304618291217)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107456953017767561 273104152177085902 47781839811578322 162907566387827682) (.w4 167697567417568014 116148709485515426 284646945360249350 35114014118183250)) (.seq (.w4 230746424433249170 86204883549100142 205693983364679930 81700811631561502) (.w4 47360731119027538 128569066635986238 281407724057989654 81842004288410270))) (.seq (.seq (.w4 107599631876527755 50461736306019594 175997694578722130 99856286829186630) (.w4 203049116630849042 116601823037424265 10772639229089502 23856187550794154)) (.seq (.w4 239608616941977610 103937850138367122 201330962204526994 163190119389927126) (.w4 273104152177087010 47781839811578322 179089894937790806 99576744555778954)))) (.seq (.seq (.seq (.w4 99862098030299990 85360441497293470 100704928193284374 73118930059074202) (.w4 76350995850789882 38495441834281014 128002139603672138 174730928399387634)) (.seq (.w4 203016908593107746 163330835405410874 47781839801487974 162907566387827682) (.w4 99862098030299918 85360441526127458 41594693645336674 185284620736995126))) (.seq (.seq (.w4 18649110999402898 265363796513195018 203017625959861726 47923689772222842) (.w4 128569066635986254 289992801041977878 198794831341748322 106187618439960203)) (.seq (.w4 35122827363680266 176985726214017850 190776242135864238 103940779210509298) (.seq (.w4 167832493716996142 198796798469674774 80255603470565474 105484914402199674) (.w4 281123410113792982 37650553141789198 36389327501067318 176558295394880286)))))) (.seq (.seq (.seq (.seq (.w4 23858086080353190 35114014117266510 289148744475450010 103937429189468187) (.w4 9362325567277926 99577144055503478 1584390982540882 47781839807910762)) (.seq (.w4 162907566387827682 289995940832414478 166991225457287194 167832583932543074) (.w4 106890408136835119 166993364506705966 254213284909094418 100699572369066262))) (.seq (.seq (.w4 89023808173050334 47923023974040986 128569066635986254 80997596474577430) (.w4 106890408136841831 237783316036129642 240030378490139794 172335526329784022)) (.seq (.w4 203013876613972986 273104152177087114 47923689700264174 128569066635986254) (.w4 289998182635999766 102532382171529314 194539490499565074 34554792229144698)))) (.seq (.seq (.seq (.w4 190772815826982894 124485892700704310 98594369633978822 100137761750452602) (.w4 47923814246850130 203051513238193486 118852901274189933 226487140960766954)) (.seq (.w4 76212637841031782 71009061599251178 25127601037182842 105490802782178254) (.w4 9359320101620682 62278595655963498 171353116983102254 273104152246950594))) (.seq (.seq (.w4 50457106196007150 102106957000935698 99862097866071870 89159962953845018) (.w4 205690431458708226 47923603874714402 128569066635986254 177402075918307862)) (.seq (.w4 352335498515366 34832530553504742 102528353432836762 281126385516647074) (.seq (.w4 244256037820238846 35114014104294250 175997694788573850 281407646807559750) (.w4 172341878598606898 167832583780764554 106890408136840043 185288158920810066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 97468035840154282 205690431471555434 35822950049319438 84377181748532874) (.w4 175997694578722130 281407646807559750 167834572320481330 167025718491417442)) (.seq (.w4 114632112343551141 273104152250357410 99574781818607243 113052725346372382) (.w4 80294226838624554 67349886893361898 195273739791697074 57352122190332618))) (.seq (.seq (.w4 88878797003491382 103236176990771502 240734916472537586 89018224543730462) (.w4 62560637591029146 34272750340868950 89159962726695370 167835599029078786)) (.seq (.w4 10488247935109390 174869806100192850 38779373638453530 102534555301511178) (.w4 88462361316363198 205690431288575314 179097041825632926 99576744555778954)))) (.seq (.seq (.seq (.w4 101967383590247107 229050968841849998 243971891388155038 241016030509340234) (.w4 47218872752345646 48486768506505034 81980315060733278 203017308238187022)) (.seq (.w4 239043695566193742 281413457851517886 167835598909934034 179089912118184206) (.w4 84937541832871494 167694088338347734 185288158917790478 97468035840154282))) (.seq (.seq (.w4 114070498347912378 84935084995974794 205693983214733562 113508222578399882) (.w4 165723896694508718 47781839811578322 162907566387827682 3456918506900238)) (.seq (.w4 198794831341884062 239608745932657291 73394581083726 237073473921810542) (.seq (.w4 100136116909317194 47781839786810962 289998182636000226 175998819911142166) (.w4 176982805564821062 203054395165966866 252697886269316169 88179245635274882)))))) (.seq (.seq (.seq (.seq (.w4 203017681776613798 8803431043631482 176417712540155990 96759722885581598) (.w4 48205143164257618 99862098030298454 215967742678728802 47500356241529598)) (.seq (.w4 128566734465864674 166992462633832982 235947560131726178 241049526928344090) (.w4 14145253776364981 252697877746484518 236230431928813718 124907499690330570))) (.seq (.seq (.w4 18650322174548674 2323128491245834 124063358240363422 165866463717299850) (.w4 88461845908623906 83669895013272254 289998182588024154 215967742678728802)) (.seq (.w4 47500356241529598 128566734465864674 166992462633832982 37373513887484770) (.seq (.w4 231024210157833734 236376289023822710 240452286004660978 107180417100742906) (.w4 47500356420700958 83669895013272018 99577238402041178 167688822872153918))))) (.seq (.seq (.seq (.w4 128569066670331410 102532356472377878 121780790316305302 169099904229508054) (.w4 223986863291176698 98593824067491598 244250003391187322 104364525033819102)) (.seq (.w4 215970173700871818 167691846444192394 47500356420700958 47923779894576746) (.w4 48063323377567054 162907566387827682 3456918506900238 242701929766884883))) (.seq (.seq (.w4 245941202684413938 281126854647810170 66217132174935190 45677082652246030) (.w4 273104152174989866 177264271965096790 205652799967137254 97607819941054822)) (.seq (.w4 273104152119019814 179089912118184402 99576744555778954 211593932608139) (.seq (.w4 38492882245189634 233560822141094658 177264267657675254 71003898089145650) (.w4 196512396537432006 13863048494645602 48624804374449358 12944354))))))))
def a4 : List (Nat × Nat) := [(2054,8264916051028869480467),(254,4746648415619888592737069911236627),(11,1188499515036932687518105862301),(1735,8265042144117022515219),(1242,7849891752438293235641495622000659),(1712,2676262308037550227567478656842551246589157390),(1412,7564065884715263180819),(33,4995693629442332470954785846741690768219693075),(1186,5172613679919905256812806147285011),(1442,20771479586606955404648253625383149584),(1787,1044890913512765263395450724486),(98,211876539974664638886035181109951290408297793361541979133926506502)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 239892913692410845 258890262859551730 251575765959379022 66219348416333630) (.w4 203017445509106222 166993652088900638 177262686961339890 163049794218693530)) (.seq (.w4 80439809072370210 47781839791261514 47218872674747930 179089929298577074) (.w4 99576744555778954 3451116014083902 198800088485009350 29449464486106118))) (.seq (.seq (.w4 255227811106717718 88315817023177010 205693115678922862 88458564612199410) (.w4 84093108205585746 289992710798902594 102676499646188310 196120694449049026)) (.seq (.w4 175997694788569886 214135127373712966 38464308952110610 192320928409126142) (.w4 165866652850131930 47366499308868130 128569066635986238 254106549692600854)))) (.seq (.seq (.seq (.w4 84661387106683770 12319780985050586 48486768445555190 48063323377567070) (.w4 162907566387827682 278596392995326734 180360591128600194 198799456907890114)) (.seq (.w4 12174120245502002 220044259284811794 205693089909120078 84093108243469298) (.w4 103374801239737666 118432123373553082 99432493709067722 179096788409456070))) (.seq (.seq (.w4 99576744555778954 65204422964352966 45354544405481182 26670494966546454) (.w4 103232835460210486 202034117161585194 273104152252323418 47923118431208770)) (.seq (.w4 128569066635986254 289998182635999766 102676383938320326 103377752074948034) (.seq (.w4 84661378742979878 255232685886346714 12318144492668762 48344806948800806) (.w4 179089920708381002 99576744555778954 214132193852333886 36524412790576130)))))) (.seq (.seq (.seq (.seq (.w4 254102929201892802 205090082059261458 38497993044854010 37084867235487138) (.w4 165582639514059522 259872692636848702 70375214351202 266916431329952842)) (.seq (.w4 99151044564812302 273104152202642874 255264640402000650 76357593122408249) (.w4 80439809072367670 60307471946286922 175997694579246434 66220027112263238))) (.seq (.seq (.w4 24278090808073295 254949677711693370 118432123549586466 9078532320597730) (.w4 12323152408150222 52151574056338706 175997694578722130 281407646807559750)) (.seq (.w4 102676383682071466 123920473156686854 289995661656916102 72834723330818399) (.w4 205693089916454438 47923023966442482 47218872674747726 162907566387827682)))) (.seq (.seq (.seq (.w4 101688902177458958 281406946579384374 201328003162085091 73963840266769586) (.w4 47922878123412254 128569066635986254 3456656344551958 278590972839008198)) (.seq (.w4 201014609066923538 270287151942272162 165862744433692038 289994647937290778) (.w4 164314151089413870 193133309634088386 169382753567055514 172060274842995458))) (.seq (.seq (.w4 77343030245268670 100980674841216858 46796179199825634 166993652110655746) (.w4 123923153134485854 52151573912944774 47781839791261514 179089894937790706)) (.seq (.w4 99576744555778954 214132194029412158 102674064652443374 84659729242231814) (.seq (.w4 121956354591888994 23995744173884382 244399270676333638 125189262483463234) (.w4 57781073447162422 214132194029412158 4723534421106414 47781839779206674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99576744555779042 234820972852515722 30193983111632578 78299663106538) (.w4 30470119362859998 201044676816994978 109009330374246406 8796662147913618)) (.seq (.w4 36521419059953750 123922620640334398 163190093622083934 273104152176955938) (.w4 278589963519074354 4723534260805250 47781839779206674 99576744555779042))) (.seq (.seq (.w4 46376826019222410 88175758121835594 196405442173408846 282533838711359894) (.w4 125189262483456250 57781073447162422 99862098030299602 274798448100966498)) (.seq (.w4 47922628765360158 162907566390707534 12322284958452494 60026404110439954) (.w4 115197317263591254 12458366558470546 15974295504486842 46379485666411062)))) (.seq (.seq (.seq (.w4 83812823006381150 234823190231325506 172901285185656398 196404647717180202) (.w4 18650695847316506 36521419038589194 123922620640336670 289286283360672842)) (.seq (.w4 165582656691699846 49611727983676190 61292634364774866 179089894937790706) (.w4 99576744555778954 3451116014083902 198800088485009350 98594269597764454))) (.seq (.seq (.w4 47923814215910722 251042554387825998 80292835269217641 206817564032568526) (.w4 179658149384620778 52145694263806750 80573670269454918 104359963658224962)) (.seq (.w4 164032061739305738 231548729765073834 99296609704022850 103937399193015746) (.seq (.w4 167975361532728714 273104152175252010 87329202853840194 179089912118184210) (.w4 99576744555778954 99436539691469670 73957925047339306 12357374940480790)))))) (.seq (.seq (.seq (.seq (.w4 172051955571428745 71616612865010 47360623944860418 278596393262187838) (.w4 254101756479212390 282530785051479070 281404713197575134 162907566387827682)) (.seq (.w4 198800036941859598 194007441707663711 202312920669428814 109142298139624846) (.w4 47781839819182646 214133529538267378 9077789252588550 3448212579884894))) (.seq (.seq (.w4 128569066635992894 273109482169897494 42819757900635190 216525392486401230) (.w4 84232982458731846 100139780440655454 105063109943959122 232992579694988054)) (.seq (.w4 128566734375553142 54966323680055830 47641261202408770 100699568119186758) (.seq (.w4 50035318957049575 56792788552058902 284787854806816778 271558973165079274) (.w4 179657681186132762 92537142762605342 80573670269454066 214133529538267478))))) (.seq (.seq (.seq (.w4 67486810552470374 9080894493755690 32448492987686482 251013932898651586) (.w4 128569066635985030 73960653337334294 118431423235432254 198800088462197086)) (.seq (.w4 70019226256315851 202316127970626390 45253362625876646 120683218989678602) (.w4 163049441947490314 80434530618511906 214133546718661190 45810273713326950))) (.seq (.seq (.w4 9080894687748146 3448212579884894 128569066635992894 273109482169897494) (.w4 198792078226952766 24278090808072299 219906043111216698 12318311983809434)) (.seq (.w4 289992801185891606 251013932884500206 179097041722474630 99576744555778954) (.seq (.w4 77060884130666002 99580446872765970 273104152174464582 54959447388784878) (.w4 284255983111309786 0 0 0))))))))
def a5 : List (Nat × Nat) := [(439,8722025460060431311149985023770670),(33,72543187029738760583757843),(1783,958238436489469791637096079505),(441,128759233648905407815762058),(1538,1109252612807315177629530980505),(87,628936109247610574399320760339),(2019,91830193028571114598805155123172011891784910574693770919268303159226282475539)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47500356215840653 103799401830484822 109006190617201543 221033424678226822) (.w4 97463483312446326 251013932637028702 47366499278457130 47781839819179326)) (.seq (.w4 162907566387827682 274790051502557966 12349858581779986 82267339117237701) (.w4 100143345325771506 47781839815384658 162907566387827682 244217238350138126))) (.seq (.seq (.w4 82264216865935926 3456656256205150 220148761300115074 7810937046637070) (.w4 163612392014545110 33149062401298990 115195766782460127 241013187196420862)) (.seq (.w4 41167095307277206 120683029958034010 191157070594642474 52003066747095810) (.w4 69601695338138950 100700737388873666 99290497811416890 71572724706777202)))) (.seq (.seq (.seq (.w4 76356824163486534 100139694509197366 65655629678059090 47359653082236242) (.w4 33146712997168446 66224321970373658 45361317662100774 41588668732342294)) (.seq (.w4 98839622009422582 283804650798385138 220187517894985850 272258065050568538) (.w4 254107893955494938 99011277886130974 102106505987820082 162907566430686122))) (.seq (.seq (.w4 240310208441029182 208405400495263170 190910838899546153 2612081032500462) (.w4 227927976700611786 73959888971172066 273104152174858858 31038000088419158)) (.seq (.w4 71543667333455 101966670592937254 257905164958368446 97609962990278990) (.seq (.w4 163330856878281322 47781839821146350 247071436345117610 47500356241528574) (.w4 214133529538267378 176697383406340426 176418223406125630 208365062221930094)))))) (.seq (.seq (.seq (.seq (.w4 198800204445581446 179097041989337186 99576744555778954 43840919512324431) (.w4 18508064237618230 119560011811980382 185850379811358690 102113382279092442)) (.seq (.w4 115165282289781674 252695824849765734 97181660315457610 271701012247812014) (.w4 73965420899405190 66219348564183886 188525379767045414 7248257719272346))) (.seq (.seq (.w4 208365062210395998 163330917079122802 65656493145918238 96759911668058546) (.w4 281406285195707730 243132397060688810 80719269846259878 47360623744582986)) (.seq (.w4 48205143319184702 128569066635986262 164316410079023638 274091642428916750) (.w4 289995661656916102 43278149953034019 39623047020086510 252694927000929374)))) (.seq (.seq (.seq (.w4 120685396410696446 76356695314470846 102113382279088182 227964930769227046) (.w4 121809350752147569 164318772260968782 32440933817975822 74951077162323394)) (.seq (.w4 227967881403498754 224724841608059121 118430676137088449 238910049153256274) (.w4 227927573088771234 282530729092914006 163613688975006686 80439809072370222))) (.seq (.seq (.w4 47924067663153586 289992801211319630 274798448100966498 80719269822929662) (.w4 47360623744582986 128569066635986238 123924372963922454 198791846438572950)) (.seq (.w4 87896933277013795 18655072575228630 88456567524362558 247066118993807686) (.seq (.w4 80717921116165886 47360623744582986 48205143319184702 244251025677419862) (.w4 9359135432835958 273109460766624734 101966567499930455 34551291872218502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 273104152053620606 96164827949108054 80157050017614390 73959888914024674) (.w4 80439809072368398 47924067657385578 48063323377567054 15523204826729302)) (.seq (.w4 70903480779202 101966670592937254 257905164958368446 98592548621850902) (.w4 31173446021225302 289289169569513510 123924372905203490 274093798551655318))) (.seq (.seq (.w4 4722125622679294 198798237354106498 163893802538696802 49612419473412642) (.w4 80573670269454978 47642103015998786 48063323377567046 162907566387827682)) (.seq (.w4 289992801211321102 38493075551715427 101121906200745962 127164311558226954) (.w4 177264267600399926 10907174686203155 220050375318242286 204568083353897866)))) (.seq (.seq (.seq (.w4 47923814426282782 47218872678024526 162907566387827682 49894474109487886) (.w4 103374191466713758 261845680346728858 47781839781565970 162907566387827682)) (.seq (.w4 289998182638357262 280424729675399266 264240877218892194 59469923307425294) (.w4 175997694578722130 289992633597234758 167691850557229850 55522739825642338))) (.seq (.seq (.w4 72239875764324770 224975083603564598 254523762728699102 105063591078990374) (.w4 273101265828383006 109708778635232266 205691255996219674 100137057283938082)) (.seq (.w4 47922929457241682 128569066635986254 49900027501810198 261848443055439970) (.seq (.w4 91555020063088690 81706175888170242 175997694578722130 289992633597234758) (.w4 91588049526521954 25403548317057685 284644982660992406 35114014104290382)))))) (.seq (.seq (.seq (.seq (.w4 261285523233770386 201327444631817098 100139724606740150 47781839809093202) (.w4 162907566387827682 167690240034409230 203439386432213666 173180896186138906)) (.seq (.w4 47781839781568082 162907566387827682 173221513835514638 261285656251670425) (.w4 201325752339072010 128004175309376930 163330916859712314 47781839809093202))) (.seq (.seq (.w4 162907566387827682 164175401918204686 289995940655600538 17947531241823506) (.w4 208926375677199718 80856335008467770 204568083284434570 4718290112941318)) (.seq (.w4 100142713945131562 47923608062074450 128569066635986254 100002835349312022) (.seq (.w4 167688822648539914 201297784657089186 239613341470101022 70383809010358) (.w4 99712856255430998 261845144410069458 162907566316655498 281407724219599646))))) (.seq (.seq (.seq (.w4 49894474109493298 261879787726897250 111261095661868833 45671963065392910) (.w4 124910798085492006 124490406850268622 81565708979215634 47781839788378386)) (.seq (.w4 162907566387827682 49900289664158478 261880410497024098 47924067774961169) (.w4 128569066635986254 105204388637118998 261317117033355223 85922721371854773))) (.seq (.seq (.w4 214702655832522910 105063161505717842 102532377816014898 181766050519124254) (.w4 81706085784558858 96765611103556258 175997694578722130 86908437900496454)) (.seq (.w4 41735976574746722 190348516226174362 492583362434094 198230648777147462) (.seq (.w4 104218908382270342 127164303023866890 261285291305405706 164175668367791022) (.w4 81700356262793834 47924067659220722 128569066635986254 7974773264918))))))))
def a6 : List (Nat × Nat) := [(584,4888573283318913086864466589253651),(55,314466996075811825804776726542),(87,23203568814894603956125306971676288741763832922131),(1596,1109271353112901099990665109649),(24,900814494347018259),(1480,1025080548854726601823820701838),(1445,164562509036512271322655281930427100381255834874688234219446181907),(1860,5152326313115856501156328460394515),(1856,104913571637691774102831566805682191484237030334671605406368342035)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167838304741694721 86913986918681518 203127354752572690 265366811464108578) (.w4 82128315485326802 47923608169679714 128569066635986254 102668103074648598)) (.seq (.w4 285493973216697619 285348339467225506 164033363094084538 47781839788377474) (.w4 162907566387827682 49900289664158478 261850599172276322 205693738622164911))) (.seq (.seq (.w4 82408132541485850 285210887704221338 59464082141021642 84092107478338098) (.w4 175997694578197826 281407646807559750 278596393160081506 285247695547473838)) (.seq (.w4 205695817313099313 203579416356655898 81700811425778554 47781839818524314) (.w4 179089894937790806 99576744555778954 261320866342966278 38638550144713937)))) (.seq (.seq (.seq (.w4 178527761213754758 246504736832426966 100139973827695602 47781839786810962) (.w4 179089894937790706 99576744555778954 123920473138732862 90186395486330606)) (.seq (.w4 59047581971320197 86772639524261158 31596556209690074 45678018965872478) (.w4 254110243387149774 59469923307426330 48486768464823634 48063323377567070))) (.seq (.seq (.w4 162907566387827682 100002835518655246 49896943790394214 261850599172276322) (.w4 207525731090735023 47922929491053434 128569066635986254 33961224551469590)) (.seq (.w4 35115019104748494 172054751571155886 285248326825349730 285489716916590929) (.seq (.w4 5567834729027362 165865497578767058 59469923307426338 175997694578722130) (.w4 99997024317541958 214132193805798246 176982779796197942 278590968613508010)))))) (.seq (.seq (.seq (.seq (.w4 285248554567402802 37796702407164973 239888120496325710 230322025833761314) (.w4 46803918680823510 176560580228222438 180217487287718454 77479198087123974)) (.seq (.w4 100136245742471590 47781839788383826 162907566387827682 285353562222824206) (.w4 261850684875413446 17668329485541291 196830077115242926 111259351835287458))) (.seq (.seq (.w4 273104152176955930 88595707105707674 48205143164781922 128569066635986262) (.w4 180217487110378006 214132193805800454 289998096759325710 11329503135702951)) (.seq (.w4 33566941103588274 38492899213639698 246507163481609402 99854933954335398) (.w4 32441419171962790 285208301986579470 86912337832517470 278598566343542938)))) (.seq (.seq (.seq (.w4 99432558332811206 273104152177087074 179089912118183578 99576744555778954) (.w4 100002835518655318 118966353988354146 116152321575027186 285348854784791806)) (.seq (.w4 11188963185852526 105345053110764946 84519577035677034 103374182910726826) (.w4 81560074143206174 84092107478337810 167691768993613122 80859088146729826))) (.seq (.seq (.w4 11892444503673250 103941947364933642 117170180433682351 200202329815092202) (.w4 106189658598211742 286056716859414178 207948343062896638 43700173574971310)) (.seq (.w4 239606645519614806 205693983262837642 273104152177087006 105069122939455130) (.seq (.w4 167834572320481330 47922629004828322 162907566390707534 3843805841525518) (.w4 45676549890441294 18654286361205822 190773082230562758 172336638741515830))))))) (.seq (.seq (.seq (.seq (.seq (.w4 273106076319948718 100002835518655318 167837445745999970 285385843099110242) (.w4 81844576910377277 180217469931031418 101965918961833175 229053605951901046)) (.seq (.w4 127582267677934270 100139724606737390 261391270567288402 106159229648307602) (.w4 215259098901059234 216636749342249894 106049277439181854 285212498254302486))) (.seq (.seq (.w4 38773541141419798 104920869163565734 103940289553308314 80856334958922094) (.w4 273106153669072474 59464163706996034 175997694578722130 281407646807559750)) (.seq (.w4 167834572410396722 215296220255949738 100698113329008025 239612460943611702) (.w4 36381815413474270 107597716238834466 285351826953407754 163330835405410874)))) (.seq (.seq (.seq (.w4 3456918506902118 285383571140053862 263532478348725541 124207067697323370) (.w4 176000950223052450 81700601002395010 86767790701873406 24706195948871331)) (.seq (.w4 118434313842918130 84943052296751450 18650365311387170 205690311018874130) (.w4 265364329013906398 163756775863553270 59464163817361970 175997694578722130))) (.seq (.seq (.w4 281407646807559750 261842202581863338 105597009854010014 55248258391414434) (.w4 33991249506535770 352889581543338 35115019202530006 91275573612448434)) (.seq (.w4 201327444638370698 273106153631717078 47781839823112542 162907566387827682) (.seq (.w4 102671049599552270 105204401585590942 176980044011210906 91697050597823402) (.w4 117448717712694538 47781839823118250 162907566387827682 86913986918681358)))))) (.seq (.seq (.seq (.seq (.w4 55247403528003499 92820164145119530 96342101577108382 106896399585581122) (.w4 285208319297789110 285348468200638886 59469923370339170 92958569244723902)) (.seq (.w4 175997694579246434 281407646807559750 261847601253515362 282397748474453935) (.w4 3877601703170842 50172916748714974 249745907994790710 254384403936516898))) (.seq (.seq (.w4 164034943716101090 273106076319945650 179089912118183578 99576744555778954) (.w4 3451120309051198 278596393235975014 16537128638848942 44687182691762254)) (.seq (.w4 1063680894238830 32589350711527834 33567258931168154 641249604599902) (.seq (.w4 15979157555838978 38492899241427810 255086704273725466 1337974852361634) (.w4 164312132241392146 254386792036764638 163190093622090806 100139780443017762))))) (.seq (.seq (.seq (.w4 289998182638362194 261845230266944282 5250235934121710 5841093248096866) (.w4 70375279099998 237073473844084846 163753043573282466 18653118293676574)) (.seq (.w4 5876565634777138 125329291099706725 172619805840573734 97604779104474098) (.w4 288027888034185490 47923814426282782 47361014617408846 2784571279082814))) (.seq (.seq (.w4 16818647414145801 14285978294486178 55243082901166686 239610824710233350) (.w4 17241182022081186 47922929663019806 128569066635986254 289992710847664662)) (.seq (.w4 105209774632799002 164038130468456602 205693051358184207 282538507432825894) (.seq (.w4 105343438207650482 71543607591998 36381209825575694 176982801234725858) (.w4 88461845908623926 2591422 0 0))))))))
def a7 : List (Nat × Nat) := [(1933,5172613679919905256812806281502739),(1860,72543187029738760583651347),(1333,6021593246279001790463510098183200208895328284),(1857,125131902936369641848823965),(2027,72543187052272152554520595),(1807,76775644915039418751139859),(41,1739654149398918579151876979710099902408318993),(19,558195977409380919479325452058190820332647618419928586149962800171741241509907449590822715411)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 179089912118181965 99576744555778954 261845230356865074 105209980851263430) (.w4 254385662606641306 102391544671600738 30756538081940082 70383804285758)) (.seq (.w4 25411687260684462 163190093571228574 30790107450774114 103374663835653617) (.w4 211739553413895667 166145705311411510 282531498113176134 99295836564428274))) (.seq (.seq (.w4 261421570504988990 165723376999928426 59464288471419678 29907684819272210) (.w4 212443245147390818 124344704294784450 284924035417150515 205694868175393506)) (.seq (.w4 47781839815382066 179089920708381002 99576744555778954 180360591128600382) (.w4 3455831699036102 278589899271635982 124349561848136582 181947096120102338)))) (.seq (.seq (.seq (.w4 55245496630057277 46803837207910102 31737242243894194 2748162857438174) (.w4 214140590657309094 100137856387325870 47922929491058258 128569066635986254)) (.seq (.w4 289998182635999766 15135277090177122 66079280989798510 172476865217238226) (.w4 225675734449723190 13160018178677402 38780412914368522 107179055610659910))) (.seq (.seq (.w4 75368006725213438 163190093622084882 50456393331970594 48486768464823634) (.w4 281407646822630750 128569066670325858 278456454401561110 102532382285438226)) (.seq (.w4 176560189386331030 239291215769965478 34839776348406946 104219044884747158) (.seq (.w4 38492860594457522 96757562483867650 175997694578722130 36383679580933702) (.w4 176418296551642022 24699869461912159 34839840772655946 37929927785382558)))))) (.seq (.seq (.seq (.seq (.w4 96194642471750578 261145837889067654 77483166598630702 176982801188326918) (.w4 96762024886211478 48486768464823634 48063323377567070 243130601764364094)) (.seq (.w4 179089903527987446 162907566316655498 261850594901689354 102532382171537458) (.w4 164451907811444831 162904130277022274 5032140704649822 177541219922942573))) (.seq (.seq (.w4 162909739649012290 36948983058600542 57180702440621330 33990360494443378) (.w4 33003896653684630 11334433772214370 12178811515633978 634201318032338)) (.seq (.w4 199778043725414406 162906677404566006 57781073447162462 105063651100525906) (.w4 102535757893536538 240313073192734150 76492506455770203 236798024783956854)))) (.seq (.seq (.seq (.w4 175995310829674534 273104152174464582 124063147614864794 55105908982254558) (.w4 200201682196567746 235947406614010546 34413930189756966 5001199609516654)) (.seq (.w4 212431256880034 190910405137465762 31455397975884858 36944984446667742) (.w4 163190089327119838 273104152176824866 36383846977439058 176699045773122222))) (.seq (.seq (.w4 97608656239824326 96759722885581598 80720369172284754 162907566268155210) (.w4 99298846313384878 24702824597753222 244960768935527358 28926572681564782)) (.seq (.w4 41869409268597190 263391371245716554 165441889021002230 36383847187286814) (.seq (.w4 16010317406210990 38074569433094553 163330826815472694 39730327774499422) (.w4 166423314821218898 41311471533101698 493798859414682 38633628112060422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 97186947541959750 243412776907115430 15981532616524306 236235212185208114) (.w4 39198601067174430 102529560337388446 165441979336823458 96758838122320482)) (.seq (.w4 48486768464823634 48063323377567070 243130601764364094 179089903527987446) (.w4 162907566316655498 261850594901689354 235811327945187378 103095241804685150))) (.seq (.seq (.w4 77197052871513666 118433630846648850 36951899350047866 273104152174858858) (.w4 31033726509189586 240317625979833794 111253029853631055 232008951490747846)) (.seq (.w4 29625677273825282 165867567739640238 176700969811251738 17663690960475030) (.w4 105343425455888815 261140306086756759 62560057793911930 3456656296314194)))) (.seq (.seq (.seq (.w4 176418223385419498 80578532357906030 83675027498534210 75371700369950042) (.w4 80720940584868526 175997694578459978 289994566300535566 213992345339599279)) (.seq (.w4 352777887358410 166281460636123166 178390193215707162 273104152174858858) (.w4 31037630721229834 178420519946881802 32448613293432325 178385928465746802))) (.seq (.seq (.w4 14291913848062482 123920305690713142 207103578793776022 240310371685963942) (.w4 261848687938838250 47923814324048490 47218872674747726 83669886423075062)) (.seq (.w4 175997694578984282 102108086642871878 3451120309051198 262553749744426259) (.seq (.w4 238345802040279042 25409260852809270 273531260842873538 163474695226989922) (.w4 52151573912949294 179089912118184402 99576744555778954 261842202581868350)))))) (.seq (.seq (.seq (.seq (.w4 265541578055682918 106298992176994681 80294024972797022 67349886893361898) (.w4 12878826755392710 106468728148005994 62278673095132634 105489668944890670)) (.seq (.w4 9922162739450614 100137946533135058 92537615235358290 105063651114288794) (.w4 108021028190232626 99293018980813050 43706942313008074 35114014098260942))) (.seq (.seq (.w4 167835598911249050 205690487292365802 167693697541805590 281404713437038874) (.w4 179089912118184402 99576744555778954 26529722044489082 84234640316105406)) (.seq (.w4 163750659765640514 86767129184113202 73677275696366791 42575424616991734) (.w4 15271918075710186 105485460021517638 170788028066765050 44121977850232990)))) (.seq (.seq (.seq (.w4 107313647081822026 23856337869150586 50173986291908618 90567294861122202) (.w4 201327444631817098 265507342819202774 163190115094303270 88455966259481374)) (.seq (.w4 62560637597845854 47360623744845138 47500356241524030 162907566387827682) (.w4 105069122939456270 164035042386976818 261844599059845790 96337673566454983))) (.seq (.seq (.w4 77478639660112534 96760233823111702 175997694578722130 167691756216454726) (.w4 73677275700434239 98307585999438982 110269877481834466 17105216221938922)) (.seq (.w4 196682248545043194 100699573541996670 111677909291571502 84940290619280506) (.seq (.w4 99149614448053106 17381206551494766 34832539105428430 260582771964183526) (.w4 229475646681057766 205693983257332130 100137804620174638 62314222431182418))))))))
def a8 : List (Nat × Nat) := [(1404,79758852318683097592009440717469638813),(35,86071001615999682572413357834782351379),(1419,500935523523670504522927357251474459828243),(1678,64306576867684357190071414970004258835),(101,40878507489083966822262393936464683027),(1267,2274850255593466702201027511867681717463703569),(1860,1080973873275748371),(1886,345761282724453610331094217748524990357520),(1630,9736153364862006050881481475629215),(305,345761282724453610331094141187331325059088),(1359,631422265454051112159439740947),(442,759795444555376030444049313448497482340242860838656794022004864093304077674931620898991409817905869252326316364139524182963105439752)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92537387610081001 47781839791261338 162907566387827682 100002835351669518) (.w4 177123530169324466 81984708871656366 261847936133171978 196647357463330914)) (.seq (.w4 229053374112007642 118152323395420818 84936760242538842 10063458515487814) (.w4 119278648481349930 260582771918439398 80856335121189770 163893802575795802))) (.seq (.seq (.w4 88461845908623974 47781839788378462 162907566387827682 167691769219713806) (.w4 191333927607931554 62284926387559698 286191939752201231 77201116097091438)) (.seq (.w4 172339632436872594 42998337144949774 47923023966439242 128569066635986254) (.w4 164032675949515286 3456059429556898 86771663481577278 198935736369225038)))) (.seq (.seq (.seq (.w4 88458491597757818 175997694578722130 105063573898333766 191335117393698866) (.w4 43003890482879762 112380282567564667 99149614448052590 35114014085939310)) (.seq (.w4 263678996708002618 86771664612039918 273107373435717882 47923938801945042) (.w4 47218872674747726 179089903527987446 99576744555778954 164034956652257330))) (.seq (.seq (.w4 81984708871656358 281404713437041982 126566234191104946 190776243250731070) (.w4 43003405393923638 3456918506902846 74804059233819922 60732051103092042)) (.seq (.w4 92537714030742250 47360258672624978 92293613870581054 76493081977757133) (.seq (.w4 26529722253413770 268459862174663838 23857819788972862 170367924449771530) (.w4 172054343493163682 80574456356475438 40886750818273150 48768058926242174)))))) (.seq (.seq (.seq (.seq (.w4 4295592257717570 99853602333461266 107032382725363250 49611276806331666) (.w4 175997694578722130 99997024317541958 100143310847017058 163612318982544978)) (.seq (.w4 262545786678612914 192003935066333234 55241330397743242 201611720007551394) (.w4 100560034334709338 11332411010777210 262545786678608202 59466577587014454))) (.seq (.seq (.w4 47218872656790890 102106523168212658 177123542994591794 82549509862660038) (.w4 49900130674477846 261847102969151586 273104152071315262 47781839779202246)) (.seq (.w4 162907566387827682 260860552315636494 271273233445985527 199925563143429174) (.w4 100137989333917598 49611556005551698 179089912118183578 99576744555778954)))) (.seq (.seq (.seq (.w4 164037533468008254 103098530888647878 282530561584070806 163753056574185306) (.w4 229022051971964498 355565422576294 35117110822372826 179658724830943626)) (.seq (.w4 273104152175383086 47218872674748010 289286012811157310 179089912118183298) (.w4 175995268029419078 76498931785435711 201609099967792782 109144737730862630))) (.seq (.seq (.w4 5706841234407722 273104152267259906 47922929494854098 128569066635986254) (.w4 289998182635999766 102675988545080090 99432347834978870 167973006842240246)) (.seq (.w4 10492920885876438 118579251974709202 47366499308869982 47922929491051838) (.seq (.w4 128569066635986254 3456656344551958 43001837638065426 179623193709579018) (.w4 282537523946528294 92537598234921758 47360623744845138 128569066635986238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 90852583618843158 79311438636484762 47781839786808498 79342200065951258) (.w4 205696126422161725 67349169641559026 286612215112342254 90848413193805082)) (.seq (.w4 289292880430435026 43001837728238346 92536412823948062 48766997901149850) (.w4 179089894937790706 99576744555778954 180222344628870974 116285663092610054))) (.seq (.seq (.w4 23154424266169750 23858206282941170 55239474995336338 35117548941150574) (.w4 106046017460183038 203158140224341394 229475646681062638 201328574202710434)) (.seq (.w4 167831956860376790 42998887102223006 273106153630143022 81700686905542250) (.w4 175997694578722130 281407646807559750 102675988545085490 23432815456060615)))) (.seq (.seq (.seq (.w4 24700238820874418 84237041202826630 285768868196451874 229474006034877734) (.w4 273667857965713826 191338892701277350 167693839219362074 88458568907952686)) (.seq (.w4 179089912118184286 99576744555778954 3456918342672190 116745545584942354) (.w4 267196397739934918 76493081977755426 59463352168549150 175997694578722130))) (.seq (.seq (.w4 258080408112664134 106893921543458085 32441389328145535 271273233445985755) (.w4 121816128294820918 284788408764669094 100139698783978890 49611556005551698)) (.seq (.w4 179089912118183578 99576744555778954 261842202581868350 123922921288174438) (.seq (.w4 256325983653792026 230885826094238546 170930887508295850 205691165688399590) (.w4 269590980685403122 9641512260929946 285770865540274566 100139703131902502)))))) (.seq (.seq (.seq (.seq (.w4 59464412853509714 47218872674748146 3451120309051198 116741787508874514) (.w4 99439863868362178 47922628837317758 162907566390707534 179624941682232078)) (.seq (.w4 73965425126874662 92536661932051230 47360623744845138 128569066635986238) (.w4 22983623150342678 77201115897072430 43280391884309906 45811321808952794))) (.seq (.seq (.w4 105065536699175450 24700419230337894 55246401672154502 79311057405550118) (.w4 86912801498273498 254104509575006362 10488269585712530 99439864094460194)) (.seq (.w4 116744248524610686 180219857879633362 49611968501844766 47781839788378694) (.seq (.w4 47218872674747754 162907566387827682 3456918506900238 233843352425176338) (.w4 47647974285576974 47781839815378246 215963142657476938 167693688919757706))))) (.seq (.seq (.seq (.w4 42857767180733687 265085817545233086 84377181787194922 179089912118184518) (.w4 99576744555778954 104356953112251306 261850684935046342 244114480060205339)) (.seq (.w4 47363879365577190 47923741233448254 128569066635986254 89197500791460374) (.w4 81984842106867085 203296785923512102 74949633981352822 25403419448514810))) (.seq (.seq (.w4 273106093500205606 47781839779988938 67486157750733738 274089821471311126) (.w4 128569066635992338 34129014965080598 289997607017710798 281404713436384558)) (.seq (.w4 43003800438117270 74804322335228875 224828814216596846 219483212124855310) (.seq (.w4 203298345127444602 34131888251142466 70508341429386 163471585868711190) (.w4 262583423727110942 0 0 0))))))))
def a9 : List (Nat × Nat) := [(563,64305724927239239192861953608217853976),(1833,4908855689597538998389029446205459),(1910,21104029974469940457120068050887221254),(305,932355085572522003),(829,958238436489478801585129906195),(633,1544936613108054209940139589246401704695425046724295098387),(1865,50989099986362625801543478517481492338560755272571272981077270744893190082012637025959049212688878030729293005985803204969610211362840117256)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47922654579334437 93381889812137294 289992710798902594 47642103198452506) (.w4 164034956743738694 116749084698547114 162907566387827682 67491990192458510)) (.seq (.w4 107179566804966674 43000686696136802 77483166621801767 59012201189544606) (.w4 4612204389139998 103935363185712813 122097877922027886 195839906595799170))) (.seq (.seq (.w4 273104152175383086 164175286115175194 76493081994232139 265645734119181130) (.w4 180501083766064266 103233608600328282 100986374188241990 59463128657233962)) (.seq (.w4 164038040541005554 74945747209884318 262408902016172330 47500356241529598) (.w4 48063323377571834 96758498610710998 116749084586870098 3456059415666286)))) (.seq (.seq (.seq (.w4 128569066635992894 43003637169328662 80292363008639307 100136980021449954) (.w4 102106810960780882 258892791608740634 62559353380868894 175997694578722130)) (.seq (.w4 34167064139337286 244533522955306509 229050964638108462 239606645519614630) (.w4 172481331891341842 41588969532758090 163893802497934014 54959477470071582))) (.seq (.seq (.w4 278457970535105858 10487230045164194 243132019217997094 215963125477083382) (.w4 88595715695905098 47924067620029794 274089821471311182 162907566387827682)) (.seq (.w4 3450424508615438 176414796098766686 244575158420440262 87192098927216665) (.seq (.w4 213857221533174646 101685092393360766 118714427279088422 10493668178329930) (.w4 262408902016174858 176422806210943666 80439809072370226 47924067656337450)))))) (.seq (.seq (.seq (.seq (.w4 48486145732576590 48063323377567070 261842202573867862 80714261910722554) (.w4 175997694578459978 262585940443335438 52709391498284389 100139780343925082)) (.seq (.w4 99995800178728530 74101429465815339 226662949878433814 92117838033394702) (.w4 183037193383249638 208509338591237198 51441035988112082 214132079009122))) (.seq (.seq (.w4 224971162300778622 5567242056046318 165862525222060314 273104152175252006) (.w4 62560637583427018 105061976062888278 102532377979718550 124905919042749354)) (.seq (.w4 47642103198457122 48205143320888646 48344806948799830 289991052942183102) (.w4 175997694642952882 261141448484392518 256502063377090870 3456656496331530)))) (.seq (.seq (.seq (.w4 84942295356507334 99574107395005598 47500356420700958 83669895013271146) (.w4 175998819860415834 264695078655299142 222436302573470385 121809049977029010)) (.seq (.w4 105065536699175446 182612094575086055 89159456124901958 256501290313123186) (.w4 87335946001779466 124061103250546410 243132019216680214 215963125477083382))) (.seq (.seq (.w4 88595715695905098 47924067620029794 240458848879707470 281404713437039862) (.w4 162907566387827682 236762858592078606 76498931676153694 100139694509200266)) (.seq (.w4 265679008313450066 34134104648390837 41591542095873886 100142829829032422) (.seq (.w4 167833241136728858 262408858864651106 47500356241529598 48063323377571834) (.w4 96758498610710998 285917057418462546 236512611218557010 261845659984403750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175997694796300386 273104134994595398 66364478769300678 100135970839922406) (.w4 92537142767853138 236518074504382194 170508584800293634 87330272462705674)) (.seq (.w4 240451006272312390 243132019216682230 215963125477083382 83677024617569554) (.w4 48486768465085786 47781839823111518 99576744555779042 262549570695009162))) (.seq (.seq (.w4 66363907557524678 285910928696741158 182609552041384078 33004339251453310) (.w4 116749754781208030 87329615281195874 47924067633268122 48344806948799822)) (.seq (.w4 281406074742704458 215969666671124530 47500356241529598 128566734465864674) (.w4 262549570799866390 253546338982134982 30896906216348270 5277829958270978)))) (.seq (.seq (.seq (.w4 111253978831192786 163751106543030890 47781839815381538 176697383406340426) (.w4 238096427677848126 268178387213688321 73538548196383942 268211458520976002)) (.seq (.w4 77482844495093289 282538692170156754 256495968977361886 273104152115354878) (.w4 47924003208759534 289992801211319630 278456540510879842 262549566452338118))) (.seq (.seq (.w4 80720167457201006 47360623744582986 83669749140882750 175997694578984282) (.w4 261176632856481350 32581503994626197 163753056460409946 238096427677848098)) (.seq (.w4 257766282738993581 57775777730469662 83669895013271986 175998819860415834) (.seq (.w4 80717921116165886 47360623744582986 17213712545547582 2471743150294270) (.w4 259312435438256626 273104152285872198 247071436211817302 47500356241528574)))))) (.seq (.seq (.seq (.seq (.w4 215963116886886642 31174820446931274 280282425446829510 123922620525775790) (.w4 162907566387827682 213715984826338062 121816209678992662 163330916953300766)) (.seq (.w4 162907566387827682 3451274919873294 31180618641906962 123927327908233254) (.w4 278457133088053826 235215442234901702 257903704656516274 254104509562560042))) (.seq (.seq (.w4 1337957696347338 123927327908241438 124067313884534526 215969095696588070) (.w4 100134828435375302 94647474948742738 47360623744845138 47500356241524030)) (.seq (.w4 179089920708381002 99576744555778954 3492102714761022 17247323799098641) (.seq (.w4 178953585552457730 45670141939749850 113790101294092862 163330831110445690) (.w4 102251272365216354 45677927470566318 282287685571382570 272300164471655593))))) (.seq (.seq (.seq (.w4 36944984439063609 7671376632417590 36526452764770314 17245734917837374) (.w4 165866936365550394 167268044808197002 184120346443322358 101685092393618038)) (.seq (.w4 201747213221928791 26671023393407666 122094785565105974 165866407954812410) (.w4 179797194555068954 34516074201811802 189823155718914990 120543490644969153))) (.seq (.seq (.w4 195983800885251270 33144805979128690 163753060706356630 114076536857726151) (.w4 38773541073788726 35114014089216678 189789517455495798 99298911597826974)) (.seq (.w4 165859656221924378 73543672142959138 102106488807425742 169805301048611866) (.seq (.w4 83671475684184726 103941169987913050 276766371944794890 47922628924871314) (.w4 7249034007119182 273104568748281334 56226359695679495 243900074))))))))
def a10 : List (Nat × Nat) := [(1864,5687346167461435848509094551121096324343390354),(32,1025081455032568953089478074510),(290,1094414559713287556385610113178),(1991,4315539957032226249621122227145083716171358220),(17,14616432601310858656673387820838558796123501371404),(24,109962706829331),(1934,389322907802362341607076874024806024323091),(2005,133594974023525601111302301),(47,39880917098439262042941668275792486419),(1348,33899086811929074390740710152720244750),(817,11706602079369114419018373727521288171351419717294043909442630472079400974),(122,4315520906038069297221168881909572473272508435),(2049,37222562518917448555486158496110632974),(1860,354724262219310465577217531408324693034012874457153555)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 9080224680053777 165721847953425326 47923779890781778 167412424444151118) (.w4 48205143212495866 105206377313666390 229191989786872235 43699353140141878)) (.seq (.w4 166282414086488742 288446874892440126 282257388916904770 99298104235854578) (.w4 17242401996086778 273104152174858858 102107871789778986 179937987884028918))) (.seq (.seq (.w4 48063323377568526 99856282479302598 175997334014727730 17276984881644930) (.w4 116604039226660289 116180817682308122 35114014089223994 33148693046563446)) (.seq (.w4 17243780553706750 163330852583182954 167412424444151850 48205143212495866) (.w4 199920774241518934 49615335657643706 119803314214208850 100705204321452386)))) (.seq (.seq (.seq (.w4 178666518521906482 76637697887373334 115480123603885862 238483146616409606) (.w4 165582639511442026 88455755806083870 47359842060797266 101685955797910846)) (.seq (.w4 167412424328284214 48205143212495866 191232167070860630 253260926407745633) (.w4 105350446695157222 280565790234971454 180782816637291294 70159791934578279))) (.seq (.seq (.w4 105344237092538598 37233503204611610 126456260505437042 273104152175386214) (.w4 102107128795826414 94225438592404298 179937987884031830 281406074742704458)) (.seq (.w4 36522836414236714 35114014118191154 172476963965833846 167553084655080446) (.seq (.w4 48344806948798562 162907566387827682 176700901094132494 109571605892079283) (.w4 16959634011259966 100703730984092094 9086009852102678 54960233577517602)))))) (.seq (.seq (.seq (.seq (.w4 101685861185160514 167412424328284214 48205143212495866 167272606110778710) (.w4 47781839779206026 231132199542264770 165865188184360242 164314043615089186)) (.seq (.w4 198546401716012046 118997053288814825 30898409357383178 17382263090388658) (.w4 351845875516262 36526452764771294 191197270533804606 180639265843122794))) (.seq (.seq (.w4 99434207451616274 94232598250064642 253118423716793146 276766372114668646) (.w4 167553475458303362 169801255067126230 48205143287337622 73540442433717590)) (.seq (.w4 47921220058682358 162907566390707534 191235650253818638 32441419329247465) (.w4 37226012744027394 116182376599461670 191195445010042134 255798109647341430)))) (.seq (.seq (.seq (.w4 100139707428839254 50457089030823506 179937987884028918 99151027322554698) (.w4 47922629018719794 180078879849121102 88599362234030022 289989700027876706)) (.seq (.w4 128569066635992894 244642775013200406 211748369138898 119839146044096514) (.w4 9078996305384634 178812440035787674 201047339835266002 126316910207246118))) (.seq (.seq (.w4 165866407954812410 100139776145953306 47781839815384658 105061976062887450) (.w4 180923558333715098 179937987884026714 48063323377568526 195942733612390342)) (.seq (.w4 99293985270989546 19781341677813762 242140869569485646 276204792103372362) (.seq (.w4 46796170610021614 36381394513363202 253260832001035762 165862598329440666) (.w4 163330852583182870 80439809072370270 47218872650893778 169802900162810894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83671475684184726 99437570360542554 276766371881227166 47922628924871314) (.w4 2609610324804942 126456363501027730 100135060374752562 11892848287489618)) (.seq (.w4 164316092191408138 273845360450933354 113227043899512045 24699860865029559) (.w4 46796375775221174 177686505921908022 101128241270953922 50457089200561178))) (.seq (.seq (.w4 99152595035952118 175997334014727730 38774112231294338 166282414086488522) (.w4 176700901094134334 122802020721139303 126423418100321054 273104152141569830)) (.seq (.w4 18508064233266023 26251250517740770 195983350008056658 183735941504502510) (.w4 163753060862204178 69456787583601438 180079128986191202 167412424506545170)))) (.seq (.seq (.seq (.w4 48205143212495866 88458616199382358 96303336229635410 88881704797674378) (.w4 15552654345704390 96759739963609642 47360035334325586 38773412151625022)) (.seq (.w4 166282414086488522 163330916952117822 77338112475861918 60026532957359642) (.w4 23295247724776014 103231156237047886 65662372854436398 92958569244723902))) (.seq (.seq (.w4 77338331535312226 121106741255372995 6831748951645066 273104152175252010) (.w4 61292634364774638 93804652031575362 96299835905083542 100700887784035070)) (.seq (.w4 115616411683986442 93803896300044482 246784132984540698 99718418409390782) (.seq (.w4 273104152033034546 53131354727057874 99152594984961354 90424950896134934) (.w4 38773906045995946 35114014097080658 163330917008347766 66224712862339998)))))) (.seq (.seq (.seq (.seq (.w4 199918566435790438 17246177082810042 167553475458304906 169801255067126230) (.w4 48205143287337622 289994699524212054 47921220273769302 162907566390707534)) (.seq (.w4 245905598548609806 276201021064415174 276621893548966634 114071627813814530) (.w4 276762725678910238 245200691216713042 33995579058095222 177686505764226354))) (.seq (.seq (.w4 103372627972528066 42011229303277402 43699924321633358 34832539105427674) (.w4 164312132353721318 165860094411473106 169802985988887074 48205143287337622)) (.seq (.w4 199920628110001494 47781839779208890 214137584103916010 48486768576369298) (.w4 281413457749804382 162907566387827682 120366702387858190 213711175523173470)))) (.seq (.seq (.seq (.w4 24700371981896758 127019498137387266 125611706725633442 105344984390634218) (.w4 165860094309768698 54960813398102562 179795347610993986 49618410884631298)) (.seq (.w4 172474318157448530 167553084655080446 3449543831128534 175997694796308530) (.w4 191194916771794502 116178893395362691 245942753204831646 53273144471262370))) (.seq (.seq (.w4 132226909849197022 133493568720146110 134760244771360474 135604914515807998) (.w4 136590016805277614 137434407376719750 138841747901714278 139967609154899774)) (.seq (.w4 141374949679763238 143063782361730826 143767452654833402 145456281011162854) (.seq (.w4 147004376204775126 148411725319835330 149819070139928230 151789364913704590) (.w4 140671081860632178 129447503365869842 0 0))))))))
def a11 : List (Nat × Nat) := [(122,64306171160062396304182180332568551443),(1964,2676343983615819687437696676022649588619255827),(1358,6899856991774326267923),(1389,9736098888245394131620039588528147),(1753,9736150887167763708179628998524947),(224,6346409631366869524499),(919,3468767018455712777189817195034164968552198837579305605322156483718804545114776429879542666118850055906712001131502380825567245287443)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133212699233160797 116321606567661858 154883321827231310 155452984989777946) (.w4 156293488487759906 30892868692410386 156433293900190074 176704478792323702)) (.seq (.w4 117026818711163454 31599004383775994 276766371867858234 163893802536602378) (.w4 128849107078811234 100140063876518426 80436459029864018 47781839815378306))) (.seq (.seq (.w4 68188754113791514 102106497397622246 180642092049571646 165582231432926198) (.w4 167412424430784654 48063323377570810 167553475458304906 179089929298577878)) (.seq (.w4 99576744555778954 160375245064311186 214137004293427678 158299551649829522) (.w4 110522753395133601 273104336811393262 38070059781887539 17276654153439466)))) (.seq (.seq (.seq (.w4 114736854802042025 31033743820259818 32581504057377259 110376878879607738) (.w4 114774859973853422 36944537767314490 353026989949502 283098850313044966)) (.seq (.w4 105344988685600262 287324342234321470 100139707428839386 200902967742537298) (.w4 289008269969790094 57781073447161086 191197248833527838 167272017668281362))) (.seq (.seq (.w4 235954097055304146 36384456973287510 33144805965890066 125194802937269218) (.w4 163330826815474846 252312524834804318 3034770221636289 99712839075169142)) (.seq (.w4 252837481451558478 57781073447165998 47218872648665130 175993743433730902) (.seq (.w4 105206759544392470 352206667842574 252276962406106086 88459024190212954) (.w4 185145558414987882 179937987884026762 48063323377568526 47781839888783302)))))) (.seq (.seq (.seq (.seq (.w4 106195048789868851 38781486666162194 166282414086488282 163330917090267710) (.w4 180783138600716330 105203972100789238 103939465013564318 88599362245956390)) (.seq (.w4 167412424321729890 48063323377570810 289989700138637254 179089912118189886) (.w4 99576744555778954 125048267199388675 272300190072774666 100143568541783141))) (.seq (.seq (.w4 10804301686709842 288902107151272905 112913529533569285 288831958363085614) (.w4 112942120119770966 33988238904596742 32441389108500026 32299582238819182)) (.seq (.w4 633552814015438 166282414119125002 252280256644187150 273106145039684202) (.w4 47218872650893354 180783138600717226 105203972100789238 103939465013564318)))) (.seq (.seq (.seq (.w4 88599362245956390 167412424321729890 48063323377570810 289989700138637254) (.w4 179089912118189886 99576744555778954 200903578632100867 164313601106706654)) (.seq (.w4 116891308188172374 100140373229243522 49618793004342866 172476963960198458) (.w4 48486768576369662 179937987884025182 214133555308857674 167272017668281362))) (.seq (.seq (.w4 88462099488505954 175997694578722130 185178389144604230 289008287332109813) (.w4 289045103784823582 288586053392207329 252312237071993630 18651632267760905)) (.seq (.w4 105345014364831810 280565790216752314 273104152174596630 289005379546321934) (.seq (.w4 12455737049586690 244818828962890430 18651056720649906 113927037634019394) (.w4 246784132976282602 47359842270646810 38774241046365502 166282414086488522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176700901094134334 185147864694333462 180078879929865530 48344806948803226) (.w4 281410120724452370 179937987884028306 214133555308857674 47923814175150738)) (.seq (.w4 128569066635986254 112704393673380374 119979475486179765 101123224896871214) (.w4 1337957482823746 97463985704738298 163047818391002918 54960813398100766))) (.seq (.seq (.w4 34832530559403330 166282414086488522 176700901094134334 185147864694333462) (.w4 180078879929865530 48344806948803226 281410120724452370 179937987884028306)) (.seq (.w4 214133555308857674 47923814175150738 128569066635986254 112704393673380374) (.w4 244818605549489101 46798434184266694 105767501715013838 102248991737582174)))) (.seq (.seq (.seq (.w4 18648877924191098 268319502786037042 167274839296508170 38774223894938842) (.w4 32300325172217002 164316092191670290 36526770711761514 199604605423518574)) (.seq (.w4 25122021978472914 2606888481003826 106193906153883514 188661822219165178) (.w4 105767518894885586 163753043573412374 102107871997135646 73416118703130))) (.seq (.seq (.w4 16114805348565982 633355237523466 165864144555934702 119981893705732642) (.w4 169805614682938370 83671475684184726 180783838629922138 88458616168190966)) (.seq (.w4 54961161080603986 189467872733365570 112807691933253986 97466468113128954) (.seq (.w4 268319519905485762 914834485215530 112661302203977042 92543233129513998) (.w4 71809749812762 352335523152862 252276962406106086 289009824821219946)))))) (.seq (.seq (.seq (.seq (.w4 172476963990869134 48486768576369662 180642053293147486 169804609653514290) (.w4 48205143287337622 3453173232764246 179089912118184402 99576744555778954)) (.seq (.w4 289153731953069187 158265140541066370 47923814426282782 180645416346256718) (.w4 167412424445072374 48063323377570810 214137584103918474 88594354302423698))) (.seq (.seq (.w4 175997694579246434 158297528868736582 192317964705006673 25404510552260758) (.w4 125894697738502186 163471654565776482 165582639512097306 38603092063491062)) (.seq (.w4 118571486596759558 280806627302640734 11021280175129298 5981706441400306) (.seq (.w4 164316092191408138 165864964904386702 167274839387607586 5034575791985654) (.w4 38070562232796237 45670262045348470 117309711083045922 4999747915943142))))) (.seq (.seq (.seq (.w4 179797246094676586 46379709044261007 15417354371531106 38915257744294290) (.w4 775334183764430 6122276164534286 25411687442612386 164312132229201962)) (.seq (.w4 111538082443758802 163330831110445690 105065592535454302 43382377051657206) (.w4 232147786305701078 125046394466140318 118572444343665362 125193033299729438))) (.seq (.seq (.w4 165441902022955626 36421217541234258 110549634301631937 5981706441395306) (.w4 166282414086489166 1483135993057854 273104152174858858 102251302343873170)) (.seq (.w4 117128820949713038 38072705426721218 166282414086489166 235243847833682950) (.seq (.w4 116182376645596062 1481310707059990 101121936322658446 208651557955765698) (.w4 102107747340849770 169805296753647666 208681064384500374 0))))))))
def a12 : List (Nat × Nat) := [(2011,7600770212881031086099),(1420,6420178592163619520531),(143,8855148809893280874515),(122,4103663816183688469722023376252656112414334995),(815,5760590608255273140140957948551187),(1934,653382191923957426608707341404280111857683),(76,3359420312959449034765002587860313297908004505331719471123),(2052,708154296574210469074248556560),(1601,940872817863892777964633759789),(802,8275720828522174930467868683468819),(2053,9736098888244361113961809471717395),(1792,9736098888244361113961809471701011),(16,92282313039435766585082347864499279649898420337266097477734025470728797839376),(1124,94568872919059),(1358,39880917024153490436844278322806759443),(1995,85839489139781956423360531),(1482,68638924416869504736470372000455670079306096541863999159180628386373185257390510579015696)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 103936101926639401 167273039870759718 48344806948803226 281410236613724954) (.w4 180644900781363602 179089912118183370 99576744555778954 2856302505169946)) (.seq (.w4 70469920951046 163044919457154118 67490507280847390 100702983648382458) (.w4 73960425679166942 268885106977343614 118715909134026006 163330831110445690))) (.seq (.seq (.w4 179794965383418466 99434087194102618 180644900781364346 73994420446102986) (.w4 268606294854405513 287600087601842946 103937755512640022 184440097097583370)) (.seq (.w4 52148752280521502 288337327435617306 72839860215941697 268601218186545782) (.w4 104365078983150338 166564215730675714 230601993296614022 165441902022955626)))) (.seq (.seq (.seq (.w4 180923145935587370 100140351616256858 181060370222751314 166881733987206690) (.w4 30893276736586693 11329705146122366 634364533211962 166282414119125002)) (.seq (.w4 73962942617555518 100139707426083434 103937755539250770 73995781874715418) (.w4 11893355004756289 166282414086489038 30892868726621098 117026797280760734))) (.seq (.seq (.w4 163330916924198138 167269621163428638 99434087194104822 43424989543369494) (.w4 70375218021542 38359003644107314 17663510453486898 166706761404321254)) (.seq (.w4 176702954089026174 163330917009396246 270746717740503675 93803337820082810) (.seq (.w4 118575150089968158 273104152244850162 47781839823111834 179937987884026714) (.w4 48063323377568526 99997157465593798 14145365381386875 93802964068535086)))))) (.seq (.seq (.seq (.seq (.w4 118715909168238074 163330831110442502 55242515850531426 100703283222385214) (.w4 102108150953739018 27409469834464026 16959277528842361 122371999904896554)) (.seq (.w4 59181726708073226 115760477670934682 101121936389243962 213994377012909990) (.w4 103236383155753914 128568684369478598 59463833004347926 53129842859771350))) (.seq (.seq (.w4 180642194902943050 181060236955157962 167412424328158430 48205143212495866) (.w4 36526482996266326 38773708502270822 11329503196938698 99853610923131758)) (.seq (.w4 273104152115350298 270998251190586198 127298864340863670 46516104500021866) (.w4 17384294788564274 4856330269300042 35395489059373394 3312723462652902)))) (.seq (.seq (.seq (.w4 165723376999666282 59464163731507438 47218872650894014 102106497397622246) (.w4 99997157405037558 166427094447491850 167412424328153142 48063323377570810)) (.seq (.w4 99579708119259078 180644900781364346 181060236955157962 177681214371692639) (.w4 34269941538554178 166282414086488934 127020975600894874 270008086283488774))) (.seq (.seq (.w4 3315562344024834 165864208978609166 179795257458889250 184439512977181578) (.w4 52148752280521502 73959235998389274 179937987884031198 48063323377568526)) (.seq (.w4 47781839888783302 99712645795184735 11336843240741038 35683917815945450) (.seq (.w4 11893599814877322 37226493787309134 351863048307718 35115083561372934) (.w4 30892868838825486 117168973594692202 116886055454182630 99861183009063006))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165862164592924458 163330831108215338 96758614784019230 281407724009751890) (.w4 180642092049566634 167412424371934198 48063323377570810 214137584103918474)) (.seq (.w4 88594354302423698 175997694579246434 99997024317541958 206532424320782738) (.w4 25410252932451186 288022669502251058 163751106543029218 47781839815384658))) (.seq (.seq (.w4 167408709174888778 206572553301592922 107175439248201017 18648878100091894) (.w4 111816885867971858 38773360839560122 176700991166677002 164316002118866234)) (.seq (.w4 25411682064761870 111500051715525734 10106249273344286 73678525495838949) (.w4 108163638294284242 110971645034956926 32305363200188206 634652316860586)))) (.seq (.seq (.seq (.w4 166282414119125002 10068122777617322 25406271331829014 206537278569780538) (.w4 100139771850986090 47923814246850130 180639772592244046 169802900162810870)) (.seq (.w4 83671475684184726 167273039747810650 101826684734445295 101121094435669986) (.w4 269442447594690418 13306180383083758 36241086520558174 214694726796314))) (.seq (.seq (.w4 275778688287834126 35255808230492910 272826757515641830 117169033660668946) (.w4 31173647877604254 110417353713324958 206535831240772550 163049369016537706)) (.seq (.w4 273106080615698990 47781839815379182 180782790781373270 99577264282997466) (.seq (.w4 214133555308857674 20026211749925522 204428591368045714 57213441982137034) (.w4 230601705667631918 125050650744915222 162908704612355042 273104152176824866)))))) (.seq (.seq (.seq (.seq (.w4 54959447388784234 102250889902753090 259879959779838742 212443245142672226) (.w4 125752787697468314 125933202244176870 31174481116988473 120090746366004746)) (.seq (.w4 287846692866562862 11336246304768530 33003978258060518 32305736860894062) (.w4 43700035994976594 35115083529256978 71850329818206838 100139771850986090))) (.seq (.seq (.w4 179797246037663314 36526392695524186 69877994828631547 18366777061477682) (.w4 177964166994398010 103095413823053470 11892659308795814 34832539105428326)) (.seq (.w4 31178746157007846 165862405056430118 162907566376030762 47922878123412254) (.seq (.w4 47360035338782030 47500356215833918 55242511551892310 48205143212495578) (.w4 11228829270082902 30048388161274713 200907967984344283 236794447213170062))))) (.seq (.seq (.seq (.w4 162907566375768970 50456152913808158 20621732703602330 289710570152855494) (.w4 21187836099757918 178951051727929354 1337128555713498 163612391931844178)) (.seq (.w4 165582639512228378 47923569613146910 164314138043680078 54961040894264334) (.w4 11189620358186306 268743759657374742 179937987884025378 214133555308857674))) (.seq (.seq (.w4 103937674081931922 200907967984340475 119386710987310698 201011963198249774) (.w4 128569066732067402 73543672142959126 225394730810836378 200200114424190182)) (.seq (.w4 634652316861334 166282414119125002 30892885894038806 164312132209283998) (.seq (.w4 163330917105602042 47359842270646878 180923566854047038 55247399228345178) (.w4 179937987884023922 8202391718670 0 0))))))))
def a13 : List (Nat × Nat) := [(1923,5687324354331463097668435721888840196216209534),(1182,35352691495428443211761621311639686667632938164243),(1310,94568872812563),(71,7600761199081552461843),(1467,526790504761937790391454525513832325791763),(778,8275817390264382101476715658412051),(79,10684685275444143019371952567652751271199864418112822871719343605160452115),(1428,11115302738875892988236286663966860),(28,745937998805431086648955683188625256841235),(1909,227107150096818573653224756984541460570224486596511100855550058515)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214133555308862933 47781839900447378 225256094663089623 116320867744940950) (.w4 35402949417304082 45815127064511462 30892885873591194 117167517589246878)) (.seq (.w4 268741801093827526 165865433133416562 54966323740873250 179795347610993986) (.w4 179937987884026714 48063323377568526 167275333312387014 175993687374366082))) (.seq (.seq (.w4 125048237217584879 214135127338983418 97609773163057810 179795180180934134) (.w4 272792639274293190 280845087648451286 166282414086488234 99576834880639902)) (.seq (.w4 164316122422907426 105628928917146875 38773360839560382 286050016720125962) (.w4 176696859627557494 116891222199437930 96762007708304398 179795257417205074)))) (.seq (.seq (.seq (.w4 99577264282997466 103939739918469450 48211379565300506 97609773003670870) (.w4 116886081382583554 214133555308858126 125013642268054162 260156576908673342)) (.seq (.w4 235245574391406386 273104929511510650 206535101077456538 48205143277897250) (.w4 116890419041600854 47781839779209246 172476963960198266 88599362277676030))) (.seq (.seq (.w4 179797662599415138 181063883505341078 179097041989337186 99576744555778954) (.w4 52714764511776243 10493358925876258 107173961981168234 50462724052684294)) (.seq (.w4 47781839823111834 206535315903154770 172479420642952738 48486768576369662) (.seq (.w4 158267893712749918 83673928098845402 175997694578984282 214135127373712966) (.w4 23261949826503314 243406317269486382 236793570883865398 59047637893580254)))))) (.seq (.seq (.seq (.seq (.w4 235245574580018846 108019065320048794 163753060611460054 57781073447162418) (.w4 90425650938972642 47218872648665790 102106497397622246 99859550945741738)) (.seq (.w4 83673618709022242 23856118865003866 35114014107828562 11193709287641718) (.w4 49618793059392734 158264934254708050 179937987893335062 103943223207597082))) (.seq (.seq (.w4 167273039870759718 48486768423539354 128569066635986270 163330916948054550) (.w4 245200253202534974 127584879025657370 24700138967106574 260156320299289618)) (.seq (.w4 243414061095521090 93803337948138294 90002192958560798 89019517406614062) (.w4 96759782816155034 99997191764642386 169799902158722798 36522845004433738)))) (.seq (.seq (.seq (.w4 35677797295260326 273101416161017858 11900506286787422 352777905046426) (.w4 165864522513056742 166425913391518242 289289474526871870 184437936675685762)) (.seq (.w4 180078879929864594 48486768576370630 167412729387877726 3453594095916026) (.w4 175997694796308530 268354244762603078 17557536408928697 80296035183167297))) (.seq (.seq (.w4 66360494135773762 24699964040874130 80434530578664502 102106888281458506) (.w4 169799902299624462 36522845004433738 166282414086488522 163330917010314142)) (.seq (.w4 10488776142033470 116890419041599826 47781839779209246 172476963960198266) (.seq (.w4 88599362277676030 179797662599415138 181063883505341078 179097041989337186) (.w4 99576744555778954 289329280138813010 268324849942076941 169801237886732990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48205143287337622 158264934402557270 167273039870759718 48344806948803226) (.w4 179097041989337186 99576744555778954 52714764511780299 10493358925876234)) (.seq (.w4 117166323654396522 55247652644391878 184442781463026910 169805043330517786) (.w4 167553466875451334 3453173200917142 273104152284831794 47924067630384538))) (.seq (.seq (.w4 48486901646820686 48063323377567070 162907566387827682 23855714281687822) (.w4 35117733524079298 27099278912981806 124204310419409374 109851500368039218)) (.seq (.w4 82126554494342830 163893802578413818 47218872854055710 47923603801441738) (.w4 128569066635986254 103939890135634454 89580912524725002 100280937712557886)))) (.seq (.seq (.seq (.w4 61580345779357770 193023035135171686 243546474931619922 109851886841174706) (.w4 167691846304860658 52145200342567710 59885259481220506 175997694578197826)) (.seq (.w4 100841449247673926 66782972779500314 65235443391242046 140668251393558722) (.w4 141797918059598274 175293388750000566 144049614796165518 145879142016684370))) (.seq (.seq (.w4 152915763040419986 153197444168880410 151367710796091510 149397433201660058) (.w4 147990131331109078 146582799395918090 145597671335727406 30052253566964054)) (.seq (.w4 150805026988954006 35118751576690790 176560580228092846 146303940033712698) (.seq (.w4 65662372853779906 172200904834352466 160938212198388134 165864389364225114) (.w4 180218930285056734 169382203807045798 47360623860585458 128569066635986238)))))) (.seq (.seq (.seq (.seq (.w4 144753564190183958 142502052179939322 121777530378194874 63264612744366102) (.w4 159110712216720190 158541757885775874 156575057999627146 155026988575690950)) (.seq (.w4 153901144502112518 152071591511920938 150101313917620562 148553261673681290) (.w4 147286671521812910 145879330996687322 164738828745380338 284927926552433146))) (.seq (.seq (.w4 178811645572482054 124346319214678994 164318540320411662 143204786140418614) (.w4 140812180116804466 138419561207631758 136167692672241482 134901008030830354)) (.seq (.w4 133634331979747058 209631514833522382 98447451628442758 182047972138486706) (.w4 87752974517736490 149959816220972746 229894938560763502 170367898805539554)))) (.seq (.seq (.seq (.w4 282398392627434498 109852385228166130 165582703936606758 130397279550640742) (.w4 128989853125906030 175010994669293134 273104152174726754 73536929103154926)) (.seq (.w4 47781839785232850 47218872682350834 179089929298578002 99576744555778954) (.w4 161079310475398062 66782972773471010 227083331661569854 111224817329963254))) (.seq (.seq (.w4 273108391378616566 5248870139104098 229898048145785538 2182476899621490) (.w4 239189758846369802 193024611501937726 208505056533616298 290272467840213046)) (.seq (.w4 163190115094694962 89018052924476190 179089912118184206 99576744555778954) (.seq (.w4 172338309645667122 8060574596664202 41588140617040686 45677035198153462) (.w4 235641874 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2046,11196387811448052360551404638142483),(1909,1366746559014654812672976601107),(124,6085148765112226302620793105948684),(1999,11544051731),(780,39050129335996456590359068995834847251),(1797,2202019618839551237627735866769063209061791750385420367374726863621331979309358804747032334904111760612114436)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125049078807993365 163614608140995678 167269711185777198 167412733672491866) (.w4 172334521267325258 255797766081153798 273104152191370682 99432626976655210)) (.seq (.w4 47923938772980726 128569066635986254 109854197541179926 80891747084311575) (.w4 122093282317766037 5280763245299962 73540335012348830 47360035334325586))) (.seq (.seq (.w4 5982526525736254 38076338943069383 111817061956125702 38773764412083298) (.w4 169805300976257842 48205143275672570 276763296815711574 255797766081153798)) (.seq (.w4 273104152191370682 99432626976655210 47923938772980726 128569066635986254) (.w4 109854197541179926 232993255105924503 101547567540013130 31880376192409258)))) (.seq (.seq (.seq (.w4 178810382834401514 41030052524004306 122371256892326886 183740588659116782) (.w4 163330843995347986 88455966159344222 47218872650892758 103936084746241510)) (.seq (.w4 179938060835558418 48063323377570454 51588095679337250 66788272701903898) (.w4 99432626976661310 47922654633071606 128569066635986254 252980649785758230))) (.seq (.seq (.w4 179235687666195551 109429515634415850 32581856012076038 125751138544058602) (.w4 252983432937933926 52570436362506858 167267945915942606 241865819884163734)) (.seq (.w4 100140248488287334 52148752088374866 92536438506851082 175997694578722130) (.seq (.w4 281407646807559750 19070506507144242 235946401410652394 30893006156667446) (.w4 245095734088633514 70441562346851246 7816400339535946 111537760232742570)))))) (.seq (.seq (.seq (.seq (.w4 164318222470938870 100986529031856110 102247359488138342 181064291515569142) (.w4 163469627181304882 52145694263806750 47781839819179418 179089894937789910)) (.seq (.w4 99576744555778954 105204388806462258 21610116241001354 216530812834221006) (.w4 17945732818470962 197811850861284154 163755414341884318 64254997911507558))) (.seq (.seq (.w4 50456101198432494 179089912118184210 99576744555778954 38781946297917246) (.w4 103941947364933642 106609461346736827 242848676004694950 41306910470507318)) (.seq (.w4 35114018377368234 106893410426494018 163190119389924286 103937712577384994) (.w4 105344482049722866 88456090764118766 273104152067245394 86203152623274326)))) (.seq (.seq (.seq (.w4 81843979908874814 172339353216816854 128569066635993054 109854377929806358) (.w4 35115259658669047 197845188369257974 177405005214056557 18231541582069846)) (.seq (.w4 14994827341569618 26669764803101322 254527134305026062 163756702740978330) (.w4 273106080615043634 14994828215884475 24840181727429290 239046079509758950))) (.seq (.seq (.w4 104927144216169530 237078400361764438 98589636416179190 205692969760000946) (.w4 167691451198277886 163893802651555562 81560091220840990 175997694578722130)) (.seq (.w4 100841449247673926 287318754471255870 282961105288662066 109848897554289206) (.seq (.w4 105772806008769527 209913345112640314 110268060592046846 50315531242376250) (.w4 189080929425364530 224407087065399834 352077832716834 35115109333140338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105345018813415998 283098472372179870 180925757456847578 180641675335111698) (.w4 107740072967214074 165862482515927014 65662372795060770 47781839779989970)) (.seq (.w4 179089920708381002 99576744555778954 172336170751953714 279722034229513098) (.w4 179089912118184206 99576744555778954 238625550488084239 279722121338488366))) (.seq (.seq (.w4 252133153918751578 48914590286285298 163751102158017970 52145200342567710) (.w4 47922654582998634 47218872674747726 162907566387827682 172338309477501710)) (.seq (.w4 279759530335341334 171778172859911113 230459383273160910 204283056606350314) (.w4 89580916799641302 105767484626375326 89018224723168030 179089912118184206)))) (.seq (.seq (.seq (.w4 99576744555778954 75086497414714146 263991696264994622 41588625741513381) (.w4 239609304334926822 163893802611704074 197778922266762834 247912528260432390)) (.seq (.w4 171777515586521902 57215920149173282 204283056575154442 89580916799641302) (.w4 57781073447162526 47923603801442346 128569066635986254 103939894430601750))) (.seq (.seq (.w4 279724345963252502 216491635362958386 4158866228448058 99151259206228362) (.w4 177405005025971230 8801262188961194 179655185827692630 180222409117081218)) (.seq (.w4 80439809072370222 47781839785231978 53129842859772146 175997694578459978) (.seq (.w4 172054618355469894 109854146170914902 106895506247163215 66501523579242491) (.w4 52285860326475534 85363082926687790 9359311635023954 243548957391521786)))))) (.seq (.seq (.seq (.seq (.w4 163756123119359782 57774699876780830 59885259481220666 175997694578197826) (.w4 100841449247673926 75086497477235482 263991696264994622 216530490674452185)) (.seq (.w4 109008205072238534 169385721239242286 274795428639085570 263956288446863526) (.w4 80439809072370222 47781839785231978 47360623751529834 47500356215833918))) (.seq (.seq (.w4 162907566387827682 281406899491769102 211853160734072590 105342969993566770) (.w4 3031463196039578 125053567182504878 238483142303883274 165441902022955626)) (.seq (.w4 180641671127042846 22841936476705810 205972567670588574 14997358192172886) (.seq (.w4 35114014089216678 105767493281190518 163190119389925994 281407685379035682) (.w4 169807057675817974 48205143287337622 279723813477877078 47923814268734514))))) (.seq (.seq (.seq (.w4 128569066635986254 7638280527352342 76215330943730834 101684718747716434) (.w4 47923359057908266 128569066635986254 103943223030256150 26670580934549523)) (.seq (.w4 45394100064259359 8092412023604194 163612392014545110 7567850639266350) (.w4 120543666738763905 26670576639609874 171215970011646802 183739218564549494))) (.seq (.seq (.w4 8804938586201106 273104152031461462 105204388612868334 180641671134775382) (.w4 238484688560788470 83673928098845402 263958418642634074 88456683366981390)) (.seq (.w4 175997694578722130 107174636223663686 112807382839495699 38075260993473338) (.seq (.w4 114068840300484842 252840504920181682 273104152174726010 281407685379033326) (.w4 176130990 0 0 0))))))))
def a15 : List (Nat × Nat) := [(574,8965406942828312370006832887054394),(780,581890155112381869453718036499),(1987,71031513075241927490805779),(510,927851484064931856),(1875,581892271876282343122787082259),(1694,79758122092508384383390259896642011155),(761,581890155112381853510664347664),(2052,22838583701280927226959354975727953137428664049678),(839,6862972491578332143635),(53,2596462898077616292829939496017934),(772,581890155112381853510664445971),(1343,1382054936355605342213498833315922182029550540408659127272511456586281194682889854022001376263539946341377543866763337745)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 180782816538727677 38773906138661750 166282414086488490 179795459342144414) (.w4 238484688544535146 83673928098845402 263958418642634074 88456683366981390)) (.seq (.w4 175997694578722130 15026765723012678 72833868645468045 113225192776600182) (.w4 33991193842096386 245094655976082570 32299711261508886 351863088939982))) (.seq (.seq (.w4 31178428207268846 107174915350795166 102250967390294590 167271996181910518) (.w4 109847901286899022 163330856880245674 88455755806085726 47359842060797266)) (.seq (.w4 48344806929794366 179089920708381002 99576744555778954 103939894435847998) (.w4 204288846094568499 49190486003359554 81562543570752498 47360623744845138)))) (.seq (.seq (.seq (.w4 128569066635986238 172060167394234902 290279931586384674 175999820734599838) (.w4 263996880190507790 114491447944617273 169380047841465330 47781839808961870)) (.seq (.w4 179089894937790706 99576744555778954 263996880190250814 279724389113339965) (.w4 208511443335814979 279724350283783502 172197288547128202 283237688459498274))) (.seq (.seq (.w4 102532407977385826 283383688361875066 179089912118183298 99576744555778954) (.w4 3026412375416695 165862405057088818 107423706848498210 190629213804102946)) (.seq (.w4 34270581515164906 355449439715390 181341325566347742 81423670245659410) (.seq (.w4 84942528325289562 49330961613788846 165723441428630002 89018224723168030) (.w4 179089912118184206 99576744555778954 99856419981953842 125011078242306134)))))) (.seq (.seq (.seq (.seq (.w4 260478537579175490 57069371551845381 84938551085702846 205694073482972094) (.w4 89580916799636390 273104152265298590 47781839808956010 162907566387827682)) (.seq (.w4 75086497477102350 109848820411604854 244215730879271714 164038173670841922) (.w4 281553993402092386 32902647192816558 243553905156627121 71849616919172166))) (.seq (.seq (.w4 281833595936642058 273109688499504038 80714407757810130 48205143163995466) (.w4 128569066635986262 172195527583535638 125011078082532130 100138552196014050)) (.seq (.w4 180782816538730066 73819688294452719 105342239839554974 252421449417163694) (.w4 273104152119024658 179797654053390378 241861202855007250 167412424538786374)))) (.seq (.seq (.seq (.w4 48063323377570810 88456722016178978 175997694578722130 287213068202217030) (.w4 276200432774617145 31034568346894558 126454929030578410 64250535451233782)) (.seq (.w4 47359992389109998 195419253272806718 241861202855003862 179937987884026438) (.w4 172334521267325258 287177544473971594 99291837947911270 66788272701900218))) (.seq (.seq (.w4 47922706238611262 128569066635986254 99436561091203606 218182035562890150) (.w4 179229429856799570 112241550982185838 122652998135122946 47359769076765222)) (.seq (.w4 125472485425087806 50459876634335962 100136297162803782 180645154153373266) (.seq (.w4 169802814263723466 48205143287337622 109846612696696150 47923814269913994) (.w4 128569066635986254 232959557729980950 186272502049998982 9925298163618790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 75226917083744026 125470964927241322 195415576925112022 100139711661934442) (.w4 52145694069300818 47781839779990170 47359992391337430 47500356215833918)) (.seq (.w4 109850860520934194 169805266689659930 83669439869686422 175997694578984282) (.w4 172336093332180550 175998407766478319 118115452307703170 171207384632467474))) (.seq (.seq (.w4 210614662886654038 252842601025309690 100143568636545382 105204186749410898) (.w4 180782790781375122 88456683486777918 169803608710252630 48205143287337622)) (.seq (.w4 109846612696696150 175997694578722130 281407646807559750 93663395066059387) (.w4 105486039842753006 273108373984051466 172053020520023578 169803608710252630)))) (.seq (.seq (.seq (.w4 48205143287337622 109846612696696150 175997694578722130 281407646807559750) (.w4 10488033216600699 93663395078151870 114493174683339246 125468984914680442)) (.seq (.w4 179937987893334746 172336406743683730 95492630223852314 47359842060797266) (.w4 48063323377567038 162907566387827682 109884004783557390 242703896817241293))) (.seq (.seq (.w4 209213408331501034 88461845908622094 47360035334325586 177264271876621630) (.w4 80292938505951035 273104152134223826 47923569402774850 172901126288115022)) (.seq (.w4 41307644922730995 82407136123751910 125189004746986347 103090370438206114) (.seq (.w4 120828994259456874 163472620912974322 80439809072370222 48344806922454770) (.w4 492768303321898 167838077240941634 63973286662309186 99154841369512754)))))) (.seq (.seq (.seq (.seq (.w4 281410751979394218 179089912118183714 99576744555778954 26671023227443699) (.w4 100704804768648586 64251665076127514 66783015613171026 109147203042746174)) (.seq (.w4 24004076411617514 282538056515387406 47218872787210914 162907566387827682) (.w4 23123265576438542 73820534256370846 493313718815566 163756166092627010))) (.seq (.seq (.w4 179089894937793074 282539095812148806 175995268065202850 80292938505951731) (.w4 5278426871302098 118438767626354850 163473200589114726 47366499308868142)) (.seq (.w4 47781839807907134 162907566387827682 282392886645820174 5701240542365699) (.seq (.w4 24840980595933846 99152633662606726 163753056479282970 47781839792837170) (.w4 162907566387827682 172763854837189390 8236469682115378 72171481694543706))))) (.seq (.seq (.seq (.w4 5280681797949561 23152053421932722 73820529961403550 164030537030241102) (.w4 282398392608561650 163753056493441698 62559404919165490 175997694578722130)) (.seq (.w4 66782977065684550 121358032296943422 73823420645312418 204706557552296446) (.w4 115903367024674062 215540947497195474 218074308065299502 126594871943168234))) (.seq (.seq (.w4 233701134322699374 163330835402789482 52145694263806750 88736444594063942) (.w4 179089894937791070 99576744555778954 233738371635415818 114216857880303193)) (.seq (.w4 290696321051204082 76358962126621746 23996447483856594 493339295810718) (.seq (.w4 163753451679976846 28640324964815410 26671023388694706 124063813310284482) (.w4 251288179446192014 182893951815195750 251324497579410878 0))))))))
def a16 : List (Nat × Nat) := [(2000,5152313931599400570025725821681683),(2013,4908838358436066647845446731399187),(1850,281787699181389377655257036273190997426195),(352,11115302741293965979385580133253139),(780,8670838998442617856019),(1757,89727534944416644622687145187877683219),(1660,34397831350749251035195744284853641235),(2066,129968048873632234258931857),(1785,1250925674037737637323962717851042765977158639476157835047287303481594024844711132513349799837297241580700518719726682116)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167832583793220581 273104152175252010 92536438400550346 48486768464823634) (.w4 105063573913404766 215970263730555658 91413970231169930 109854481133935282)) (.seq (.w4 61434243754662887 43243924485376050 41594316612763650 76353804750095094) (.w4 36240850555964710 32588401737139474 33147460400910910 247072570154619798))) (.seq (.seq (.w4 251293105758082762 163330856878281322 56086554219186218 80573670269454978) (.w4 47642103015998786 48063323377567046 105209860425454562 128569066670328746)) (.seq (.w4 233701937450783254 243513705430065222 233697264546943542 194149012388354547) (.w4 88461575311922578 51442685265511994 48911957485228758 182187807806788522)))) (.seq (.seq (.seq (.w4 271414284331719374 47360623954692894 75085410743944510 47922706162982718) (.w4 128569066635986254 127127066725782038 195983805391509702 194288379706674222)) (.seq (.w4 114209298674029630 201333075453876942 102673501958899998 92536490031518250) (.w4 186128362846620122 271415375239120238 47360623954692894 47923075491366206))) (.seq (.seq (.w4 128569066635986254 233696890871812630 53979541072879422 240452526653638070) (.w4 88455102971054878 47360731119027538 253857836726289726 232851770268260821)) (.seq (.w4 219347121583753298 84936820179801678 194294693528671434 271417935150779234) (.seq (.w4 233697646763246958 47647974285576042 57774330315081030 92678094995260754) (.w4 48205143163733314 128569066635986262 281407685403283990 114180420393045042)))))) (.seq (.seq (.seq (.seq (.w4 201332594317000942 99577144024304482 164038176888954450 206365103216467934) (.w4 271456190346632738 3870287374129897 37089703514670154 103233634396996102)) (.seq (.w4 45534511181005862 214560917579303754 109707477306902806 9359135325619194) (.w4 164175668367791022 265363817902838706 165864251870746202 100139707426345498))) (.seq (.seq (.w4 88455755605548626 93380781709788730 175997694578197826 100841449247673926) (.w4 271415293667647294 107632127500687858 163330917036785773 63967063321123883)) (.seq (.w4 99157302319055366 64254997911508558 179089912118183530 99576744555778954) (.w4 107039447751265074 119697983339534291 121956526255178910 254523762745350098)))) (.seq (.seq (.seq (.w4 109144505758975250 176982801234594082 3026124600316826 163751334139469834) (.w4 233702882512802354 128569161172983426 172760766829761046 201328136201900850)) (.seq (.w4 175995267977910214 266916786904599602 164030369476314142 61433864681259910) (.w4 101683662228227918 179089912118183714 99576744555778954 27132156926954290))) (.seq (.seq (.w4 29345151636935585 23996482646900758 26671023229043346 27099459192294726) (.w4 82264388511663378 164032804714512634 172760543484647442 107600344896312922)) (.seq (.w4 163047419112917862 273106149335175726 233702882328382382 23119417300683826) (.seq (.w4 26671023229043370 254527473686347790 24035927778595734 26676946185820037) (.w4 121809307670741886 240310655105961414 74949406304443690 57211530812791474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103653445791842554 187256491966007662 167693839219361146 47500356420700958) (.w4 47781839815378538 83669912193665494 99577238402041178 109853892575693590)) (.seq (.w4 128569066670333758 233697882983436822 120684404363533611 26670576639872390) (.w4 164311968997384062 3026124550506578 262694886719951766 271414537758509050))) (.seq (.seq (.w4 80439809072372210 175997694578722130 281407646807559750 214139713391004722) (.w4 182192367973929618 201333041073163826 273104152118364446 47781839815378378)) (.seq (.w4 162907566387827682 167832489520204558 171210050712079202 84797332557470714) (.w4 281834158645512282 88456425812727802 249887998406493522 179089929298577878)))) (.seq (.seq (.seq (.w4 99576744555778954 45248358803873111 39618730442300010 252697843392251166) (.w4 69318596787379826 74945824347588582 8235584831954542 282532803624771510)) (.seq (.w4 264243265379835738 163616201720792938 80439809072370226 102113635633399122) (.w4 109853235593415598 179089929298577878 99576744555778954 74942989798508467))) (.seq (.seq (.w4 276906645532379878 89869718968275730 187259829155596654 102528765836727898) (.w4 273104152178922146 47781839821932138 88597601374378482 175997694579246434)) (.seq (.w4 99856286829186630 289470417026484310 260443039558474525 282820369027374986) (.seq (.w4 249886542432641058 273104152120724530 47781839786805026 88595689925314802) (.w4 175997694579246434 281407646807559750 122231314125458483 163753060833234226)))))) (.seq (.seq (.seq (.seq (.w4 110550102512802739 249457419308701122 7291499558933034 114068780180112325) (.w4 177119200941113354 239046122253390758 239183582756408486 170509357782602814)) (.seq (.w4 218078972447625974 99432536786929950 273104152177087074 92537387610080714) (.w4 128569161002976594 281407341815468566 175997488567355646 248198169405360910))) (.seq (.seq (.w4 218111051557964682 97603945776616901 205694494550722054 179096788409455394) (.w4 99576744555778954 192992937188985906 82124230818995530 271418390465940234)) (.seq (.w4 100137856346562630 47781839781568082 162907566387827682 167832807347784462) (.seq (.w4 100280937813347170 61580345779357770 66785060067019250 97608806749144438) (.w4 124909904774470987 243546487963327818 218079328919033578 162907566387825506))))) (.seq (.seq (.seq (.w4 79980733985791570 76669862849087618 62564284126141353 97603786879208242) (.w4 47781839807913790 162907566387827682 172059913991686926 5248943044367150)) (.seq (.w4 70426731551346 145878850001109838 148834418821107790 152352954817122462) (.w4 155167799076786434 158686339367506250 161219695765295534 119698434439975414))) (.seq (.seq (.w4 162486384702067198 46377969713746446 156434226021862890 176982801196188354) (.w4 109149470738158490 163753056421351486 47218872754049566 161082673536633650)) (.seq (.w4 165582231505670762 196124431133248370 175997694788569886 180216868694068806) (.seq (.w4 172621064353287082 22588750437258034 12737354747150886 43841061210488842) (.w4 36241318479856826 164037336158899526 144049241230871374 133533674))))))))
def a17 : List (Nat × Nat) := [(542,133595527308750922746011802),(1803,289608061204732587020572474095513776469550393543360531),(2039,7527172388870859915283),(1928,70729539874755302063734803),(1802,107765286124181857396712113952302644674522377764306952),(1524,437280689420067471055657764540678555699217564188193638078193036110623704950620168),(170,4178636946453206187460512054501395),(1775,264998007414946),(1877,579417902954986093712430071827),(780,869283799128596499),(1772,476442838133883477096691263064718448943118),(1693,71122216968420315935547152024038817937),(1549,507615869519159526630785785875),(544,1109271655860864837712900104352),(1506,42373787594578109697847389709225132051),(1018,5096651060937075260344517219936931081176551692618533532783551297707897600626383431045696347327813818031219295963257634820)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141797372600849269 139123270124900262 136730655511351138 135182491597737758) (.w4 133915815546785530 132508402007346902 179233389873794730 133214503166085002)) (.seq (.w4 170930230286551934 202031346837166214 86344963991999950 163893802536473602) (.w4 130397279550640734 128989853125906030 175010994669293134 163329959229591138))) (.seq (.seq (.w4 47218872648665554 100839885773014930 8374132012157866 282533486504517466) (.w4 47923569620879210 128569066635986254 273104152115483158 262830324135008391)) (.seq (.w4 37231574878327942 36240850305092514 32588272687451430 77056135182881342) (.w4 271701458768956806 247072531499914134 222019708180170834 97603786989837054)))) (.seq (.seq (.seq (.w4 254101786744260458 274798564136001502 163330917058418630 88455966259481374) (.w4 80573670269454978 60307454765894106 47642103017047394 48063323377567046)) (.seq (.w4 162907566387827682 105063887541308174 182187077504636983 174729498267948094) (.w4 82126468630909794 52146273892245262 179089912118184638 99576744555778954))) (.seq (.seq (.w4 241475467496464190 113930271739026353 23855714251939410 26391523914744506) (.w4 106611888030680038 244250196754242202 273106097795432706 241717145207478939)) (.seq (.w4 38774215502271374 357790324031550 177259938221457926 177404614315676586) (.w4 112802112782011562 239609037914577546 242845248522754994 219344617705116706))))) (.seq (.seq (.seq (.seq (.w4 57211530812786954 248196794938759574 89581883283413934 163330917015817098) (.w4 273104152177087074 47923603801441898 48063323377567054 162907566387827682)) (.seq (.w4 99856600303995662 49331618708392022 218080106318602046 128000795084626831) (.w4 241442735635893422 47923814426282782 128569066635986254 218076090521293334))) (.seq (.seq (.w4 126284286770877090 238870515084628886 183030849714590482 100140437579434350) (.w4 47924067628818002 48344806948799822 179089920708381002 99576744555778954)) (.seq (.w4 167834572387191574 223949622750414202 71846773644659414 35822945939428362) (.w4 215969095664078302 273104152118238094 80714407757810130 175997694578459978)))) (.seq (.seq (.seq (.w4 109848648502414918 86349270818986038 223601875250776790 282537961941835785) (.w4 77056606559248002 96759971829058462 48486901608809810 132789858696267102)) (.seq (.w4 57354600331022022 133773931336765130 135041732633235170 136308404389351174) (.w4 138701010412441394 141234353924673398 143627964971421638 147145500239269894))) (.seq (.seq (.w4 149678860931764322 153197405517975734 155730766210601242 159249310796812650) (.w4 161782662899110342 140672048237187582 137571644375765510 162624240227783178)) (.seq (.w4 214559903896116034 131520598182662674 130677315713043946 156434526644145182) (.seq (.w4 176560588655886586 146299885584585650 163893802536603074 128989853125906030) (.w4 175010994669293134 163329959229591138 99854723354527634 165864045872744534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165583154895328262 172619578340739362 103517703508661038 103374320241546226) (.w4 196123224257530730 88460334178437478 109853364315690950 100141378270337822)) (.seq (.w4 47360623962431058 47923075491366206 128569066635986254 181523749873848854) (.w4 101121210421286801 24559892235617482 57213437641558786 171777597221570142))) (.seq (.seq (.w4 96617701045373554 36243229781724630 164032804939694330 196120380989051942) (.w4 179657681141303654 180219857920006354 88455966159342438 99856454276287046)) (.seq (.w4 103380071320062038 218081051343260374 80580800124881694 64248426562258242) (.w4 175997694578722130 254104574066626118 232958363738643342 230037467025577994)))) (.seq (.seq (.seq (.w4 182613941407391146 80436471871637950 53130950969461202 244252889696766038) (.w4 207102754032262198 214133538128464118 74944179325438282 123920310088040698)) (.seq (.w4 100143035940934550 47360623962431058 47923075491366206 128569066635986254) (.w4 88215585368248854 245800362206234393 173043049169880942 179656585924383534))) (.seq (.seq (.w4 123920309914243810 207103578630591382 103374663837227174 214140401678490398) (.w4 100141378086574990 57775193603513938 83529608538032594 47360623744845138)) (.seq (.w4 47500356241524030 179089920708381002 99576744555778954 218111275062725426) (.seq (.w4 101824330962111905 36240850490556566 126315325449110430 165866846171372578) (.w4 73540322127712806 179797654054570450 214137197554373650 48063323377570450)))))) (.seq (.seq (.seq (.seq (.w4 47923938951238650 88601874896192846 175997694579246434 252873121043516998) (.w4 111397190227398113 101831077310471762 109425392213498862 243406592093525938)) (.seq (.w4 126453627579861142 111678673904274934 163330852583051882 167549820341651694) (.w4 241860455577097214 88601874691459654 252838297341986146 273104152070790246))) (.seq (.seq (.w4 179797654133081962 99439481668568474 52151827404753970 175997694578722130) (.w4 167269543751388742 74668742058154038 108165188908684262 80436463207645442)) (.seq (.w4 60307454765893078 77337245031273110 100986773666727754 195417354891893510) (.w4 51588095741073350 281406646182808350 99436548162130970 47781839779992566)))) (.seq (.seq (.seq (.w4 48344806948803226 162907566387827682 101831077215177486 213431706073111534) (.w4 114068677066556422 65372840472415290 95069163446016774 61580367167949926)) (.seq (.w4 99157366743440090 66785902044448186 163753056460409610 80439809072370210) (.w4 92536438400550346 281406448404464978 167553492646169650 88601874801824758))) (.seq (.seq (.w4 175997694579246434 214135127373712966 183705323861381778 286902138238601942) (.w4 116011631395801886 6972993316657182 8799243500194870 98446979088187478)) (.seq (.w4 108019520759729074 84659206335568742 163753060697186086 281407062794636062) (.seq (.w4 353026991526902 289009824823968742 48486768653044618 164316002118862174) (.w4 180642083456752642 167273039858963162 179934345638512970 10808257385405458))))))))
def a18 : List (Nat × Nat) := [(1715,512569140833575566016917938195),(887,1144027568472571923),(254,42374132437640400498339003948126421011),(1588,145080507206660120875901088),(1735,8265060189307629862931),(686,4315542687433616201010262627091735416543912062),(626,4462640205762149437201024581607443),(1549,7379566913282949226515),(64,497710232440976004711249600531),(1796,7121172882462671347731),(2038,79758122129651120325110374502941835283),(76,91061854226110089701124816435558719507)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47781839815377201 162907566387827682 212587503412677390 246787053651428358) (.w4 105344984389322938 47781839815379182 214137197554376510 48063323377570450)) (.seq (.w4 162907566387827682 78640947994102542 180923558232528229 66500630231946263) (.w4 126735523653684438 269871665180251158 109430868495894714 107316211087115126))) (.seq (.seq (.w4 80439809072368806 93382151810910790 105063651100001602 38781765898932890) (.w4 176700991166677002 88601874730917910 163330916900341090 180786059318202942)) (.seq (.w4 214137197554373646 48063323377570450 218076090664031226 179089912118184402) (.w4 99576744555778954 9362540162810162 269972984753097726 2289027578792658)))) (.seq (.seq (.seq (.w4 107489246821417990 244959119699545265 101261728869324882 9362489787747498) (.w4 108018064669737258 32299582172758894 634652316861610 166282414119125002)) (.seq (.w4 289012131231109694 169802951769530330 167553497005234118 167271996194230934) (.w4 163330916953167926 47923938808372818 93382151810909518 48486768464299330))) (.seq (.seq (.w4 48063323377567070 162907566387827682 218111275062725390 109853364487003477) (.w4 255934598538696758 264239893836929734 179089912118184602 99576744555778954)) (.seq (.w4 109852264965414718 95918591113404226 212023468063529174 264243265387038810) (.seq (.w4 273104152275001154 47781839815379182 179089894937790706 99576744555778954) (.w4 66786593378732886 8658779958779710 81278405883792566 290131833495951142)))))) (.seq (.seq (.seq (.seq (.w4 281554204095488070 47781839808962130 162907566387827682 281587185140828942) (.w4 241442580862930397 281553658624546282 57774699876780830 80573670269455002)) (.seq (.w4 47642103015998786 128569066635986246 109854197541179926 75231748004354102) (.w4 270854903537798682 88455966259481374 175997694578722130 281407646807559750))) (.seq (.seq (.w4 258751093099371395 9079928310140086 255798204304525966 51586824433109898) (.w4 180079133468857778 180641675323708406 281550871086044154 273104152115349354)) (.seq (.w4 96758563072968138 48486768464823634 48063323377567070 162907566387827682) (.seq (.w4 218076090690636558 124907018702069571 128462061773196826 283418765252697633) (.w4 291405570313227797 88461845908622914 175997694578722130 109848648502414918))))) (.seq (.seq (.seq (.w4 271456022950518646 244257468115257801 109853875578675046 281552000770574422) (.w4 9362334247132990 108023476499844278 273109744322939770 283418709460716594)) (.seq (.w4 270854903649603093 88456425820982046 175997694578722130 281407646807559750) (.w4 107882635890826771 179089912118184602 99576744555778954 96905295403392830))) (.seq (.seq (.w4 108023373157960886 214137270456884754 180641675336031166 281553993527268346) (.w4 273104212254595126 88595707105708698 48205143164781922 128569066635986262)) (.seq (.w4 109889381913268758 81563651672053421 175997694578722130 167691756216454726) (.seq (.w4 204324236590386018 243689750676445961 273949284751875666 175998463520841539) (.w4 197214640932981518 218081330478915290 163190093560353674 102530612640550470))))))) (.seq (.seq (.seq (.seq (.seq (.w4 75506395053463607 277922757534484546 55381797270527709 240317741832930902) (.w4 182893951792518842 180501010736546046 204288957872544522 57781073447160186)) (.seq (.w4 47781839819180498 83669886423075062 175997694578984282 109848648502414918) (.w4 49190881220037550 204113024066985790 240456276137281902 47781839808962266))) (.seq (.seq (.w4 162907566387827682 102532382171532046 277929942962608182 40042965998442853) (.w4 499378021007362 254526305564296262 127159333881845594 120265846737275382)) (.seq (.w4 109710797129062350 7107515971868654 177404614315677642 190492053888505478) (.w4 215965474963524782 218075785744683734 163049441974093174 100139776145953310)))) (.seq (.seq (.seq (.w4 88455274563968594 47923603770772222 47218872645125454 162907566387827682) (.w4 105063887541308174 164033297812130734 170087178688499110 99577144026665678)) (.seq (.w4 56085652448021278 220045620788499379 84655645879896518 202879366764235154) (.w4 64254997911505190 62560835165816266 47360731119027538 128569066635986238))) (.seq (.seq (.w4 281406100560351766 100142370395294099 47781839792840274 162907566387827682) (.w4 250623666392337166 99293813510702533 278730834152587798 123927005909943154)) (.seq (.w4 274088545872188310 179654562914309886 7107515937919922 190496666649690354) (.seq (.w4 277892705806262110 47922706324720414 47218872674747726 83669886423075062) (.w4 175997694578984282 281407646807559750 105204307037850674 201327569295154907)))))) (.seq (.seq (.seq (.seq (.w4 47781839808960214 162907566387827682 102532382277438222 243687251224331547) (.w4 273107588092069146 99861835820766130 47781839835307606 162907566387827682)) (.seq (.w4 9505592826628878 109853944243494530 22735020798416799 253823584469582358) (.w4 167690480508016878 88034514011358582 222719633210673458 88461845908621690))) (.seq (.seq (.w4 175997694578722130 240453037696159302 22729956027241366 101121919270980818) (.w4 57778122937668998 243690008628626806 252696688012233650 100137328069904718)) (.seq (.w4 47781839815384658 162907566387827682 119528728544480014 115200190503917558) (.seq (.w4 57774330464377902 105350597866885790 240452526522829254 47923814426282782) (.w4 128569066635986254 119529059125760534 51868350841559002 65937547199712458))))) (.seq (.seq (.seq (.w4 211967609867066 169802994710027210 278315180090399406 231023192102739250) (.w4 243546440503068978 45958226800220850 47500356420700958 50457089016137162)) (.seq (.w4 48205143164257618 128569066635986262 99434387837751830 99856377027960538) (.w4 212733301482002486 120260946342091531 194154595948103118 46943595351182382))) (.seq (.seq (.w4 214273042925160826 114212378191010778 169665632955602406 218075785712702242) (.w4 100139703131243894 56085652242243154 175997694578722130 281407646807559750)) (.seq (.w4 243587900072856626 119700341303739989 236932255484412698 123926992917957838) (.seq (.w4 92536661932051230 55383918121293094 213150033545725530 164037207163342026) (.w4 101121919148432326 196124405300398414 202875673097345146 210343638))))))))
def a19 : List (Nat × Nat) := [(1285,152334062232451329008607385),(475,149916210557188325837906093),(912,5152239655197043447191638278668307),(1711,42373909274167756086975656203036811280),(780,106113745010707),(2000,8265006123022222622739),(1451,73148314053876068048273427),(1549,507615868375443378561698496531),(1353,918844288031784979),(1260,165630696311834659386523667),(1974,495224983039670721506790080531),(326,599227059720439001907780001811),(1511,7379427299494604840979),(1730,61964827682549239808761875),(1604,3421814480047174595788057138350339545650254405943052040294425851717724810706073132086699283174725940618613380420944621126904929711889158587394785299)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100137856220207377 57774330315087442 47923023984134610 48912090520028494) (.w4 48205143334919998 172623151814083926 47360623867663150 128569066635986238)) (.seq (.w4 121780004240953878 19779765359679294 22456139888528186 119557602335196254) (.w4 102811271470455470 163471654425925006 100139707427000878 56086588550350626))) (.seq (.seq (.w4 74945871712814618 176701163136418046 282535990559317754 80719269846260478) (.w4 47360623744582986 48205143319184702 274091642428917078 281406100632836370)) (.seq (.w4 175997694578722130 7110282003025478 277753767909196018 243553978264655142) (.w4 207769643363802842 128567490293598926 97363492047098390 64530116483549865)))) (.seq (.seq (.seq (.w4 51727755224488334 52145200342567710 47924067663152882 128569066635986254) (.w4 99439623402885654 42157939976803098 223423835840774146 198376269691683910)) (.seq (.w4 101824421115790322 66647711324245194 163330916949493586 281406100518805074) (.w4 47360623867661182 128569066635986238 46657675085681174 31033722233623846))) (.seq (.seq (.w4 71390515987942850 280005524562577582 257904121079334418 201472739069986386) (.w4 97321397197412474 123927873367119246 74949389305975702 225820719815007854)) (.seq (.w4 231025837892899630 8938323176920050 190496666614825162 214140474692935518) (.seq (.w4 100141215066692362 62559576717860434 54959447388785282 47218872674748406) (.w4 83669886423075062 175997694578984282 281407646807559750 106716390002854962)))))) (.seq (.seq (.seq (.seq (.w4 277467417992167662 279440301710876242 163190093560353674 279472819875286598) (.w4 243660249870437809 102528765843152638 279437635609894718 106895128289903995)) (.seq (.w4 273109482254565638 113364332584930271 106891628050456322 71744287165450230) (.w4 94225816552933405 24846602816526814 276197482125527886 36240850393175986))) (.seq (.seq (.w4 123219439896560542 165862589726395818 128568680074646054 73543672142959126) (.w4 54959593417540946 47641261202408770 179938060907775302 83671475672389574)) (.seq (.w4 53168695134586202 30613550038451033 112378895386214618 31037690693485542) (.w4 8514835045225374 273104152174858858 277187497857585810 32587241877048443)))) (.seq (.seq (.seq (.w4 113789620176093338 277190937992694906 255797766044452326 273250425771985670) (.w4 276763296700761470 163753056460409610 52151573912949282 47923938772978130)) (.seq (.w4 181062131253183822 103940122139366034 48486768487111614 128569066635986270) (.w4 72798088368427542 118293572019226690 7819587205268214 123783635411861590))) (.seq (.seq (.w4 113367802918538670 249884897657686058 280561658402769366 84659472817787650) (.w4 53136869549740762 47781839815380018 48205143374105374 128569066635986262)) (.seq (.w4 214135127377908246 68012343723496082 72833245976922270 61715658601733802) (.seq (.w4 7107515991657398 78744869007851782 219344600691574674 277331147245163870) (.w4 214137579806465830 48063323377570450 88456863911711382 273104152067245394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88601874730911206 175997694579246434 102248824131227206 68014645788215286) (.w4 52287088800499870 72694217766275094 113223625119434818 277331147265608638)) (.seq (.w4 192463740357903222 100139724715526502 78744868909030994 68188771294185938) (.w4 179938060835561278 48205143275542470 249882582564144470 48344806948800502))) (.seq (.seq (.w4 162907566387827682 53136869475158798 9362299701398578 71714222400146582) (.w4 53166938702546406 123362221827495597 99577144051702542 162907566375899674)) (.seq (.w4 171631111994711870 281835228064581738 99859271722535290 102528761435068470) (.w4 57781073447162526 47781839808957082 162907566387827682 212726335261313806)))) (.seq (.seq (.seq (.w4 246363187473455159 283944662530069202 8516110720239194 274798422202321278) (.w4 100139720362368870 56086803298721362 47360623744845138 128569066635986238)) (.seq (.w4 53136989733982742 218111274998762930 126600708883416345 123363063850409822) (.w4 248302606850004894 64951164885600326 164314795303960798 171212375321281394))) (.seq (.seq (.w4 123641639584078246 73538797509741998 169801401133763026 83673541595304954) (.w4 103939744058770778 109847102416953154 51588095810538246 273104152280499582)) (.seq (.w4 99432626976658458 47923938772980726 212732339625592142 179089929298577878) (.seq (.w4 99576744555778954 111539495378001295 8514835046014182 47781839815384658) (.w4 8558261508707318 179236791563390077 108298624975575602 9784753787702450)))))) (.seq (.seq (.seq (.seq (.w4 228353474812511090 8518112107367482 241865497927425730 183735821385534386) (.w4 49477566098113978 169802951626392942 102253411262339014 180641675335111698)) (.seq (.w4 212730239280288762 273104152174988042 92536438421784010 61292780393530706) (.w4 48486768464299330 48063323377567070 162907566387827682 53131754338192142))) (.seq (.seq (.w4 113364332584928667 106863462724476674 50462913196524922 52292426244394034) (.w4 75789867032446558 113367304718057722 99854869600339562 48486768653046426)) (.seq (.w4 192465209191892318 277469449566357862 277606153966914002 273104152125054722) (.seq (.w4 179089920708381002 167412213943047050 50462917325686138 276198916735536279) (.w4 107878503972932078 53136989649830142 48486768653046426 84659472772957534))))) (.seq (.seq (.seq (.w4 47781839815384782 100138075446910674 279439774403337810 48063323377567130) (.w4 162907566387827682 113365552412166926 276902604020285703 75789866940696158)) (.seq (.w4 113364328297204670 84659472772962394 167412355789951706 279302017510085626) (.w4 50462857363655446 273104152125048294 47781839815378538 83669912193665494))) (.seq (.seq (.w4 175997694578984282 281407646807559750 53171697511337011 33426422681770273) (.w4 176422050301676846 165866206080337382 100139780443017762 179089903527992914)) (.seq (.w4 103375037512092430 128569066663381542 73818755090846230 97605260007376602) (.seq (.w4 89584919842327474 273104152183114634 47781839815378722 100839860002425078) (.w4 249354773973507902 0 0 0))))))))
def a20 : List (Nat × Nat) := [(780,10872930323),(377,94627812190103249509732176436007600751094658782354511307615658000),(1771,1304284104716298954824536156115234921402531335158927551672923327717392)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167695308220472237 240310728142948682 175997694636526838 249354683834633798) (.w4 115194761802881061 254527533943689794 211121291854930 124904853786263894)) (.seq (.w4 97604491204041742 88038014225681330 249322175154162126 215965238774405806) (.w4 261702929455449482 167691846304860466 52151573912949342 84092107478338002))) (.seq (.seq (.w4 48205143163733314 128569066635986262 109848661328335382 281406646023555850) (.w4 98592826716556154 257346797662047126 207525731057341210 49897652368902554)) (.seq (.w4 88455102884549638 47923917306530066 47218872678024526 179089920708381002) (.w4 99576744555778954 214135243288420158 220466823926554167 179658540164254086)))) (.seq (.seq (.seq (.w4 88455472338242334 47781839813150450 281406048972114162 247067815563561754) (.w4 48063323377571782 162907566387827682 69878264520870670 141938075620937062)) (.seq (.w4 144189935702577114 146723133156167714 148271206874681234 149537809911451506) (.w4 151226621118451534 153619128357687090 154745006791266070 156152364495998726))) (.seq (.seq (.w4 157841192882999030 159670763053321954 147708892563442890 133070050609666282) (.w4 36240850440755762 132370941489254078 98589640928988874 58196736048565170)) (.seq (.w4 208785642471754142 100139720311638478 52148223870443090 47781839817214418) (.seq (.w4 103373160563410870 165864045787550174 165723029162367742 48205143319190382) (.w4 99438880415483222 167974940592640166 132087323431866942 131383434142879394)))))) (.seq (.seq (.seq (.seq (.w4 129693562043174538 163048312422338138 163189071428390474 169242338213303382) (.w4 176418223402458258 109853566351253102 47218872674752254 272124521584331690)) (.seq (.w4 47500356241529774 128566734465864674 71007540152996374 43669147721205714) (.w4 19638679997580434 163470241322959966 26816252333625906 227643435058922750))) (.seq (.seq (.w4 70300499402100070 100700733177009434 165861073558509698 47923569418637858) (.w4 128569066635986254 281407685403283990 36240897689455446 179548911100663067)) (.seq (.w4 79452340364052246 51023139950889034 257058892995037958 180501410296302346) (.w4 90286176377180874 83108246614115334 32588582058397282 282398134998076866)))) (.seq (.seq (.seq (.w4 47642103164902642 47218872674747718 281406646135229354 47781839791261474) (.w4 99576744555779042 98453584882240562 229583829538905654 63408975216707058)) (.seq (.w4 52004303879866418 196407460906210690 80433435501988638 59463300456973770) (.w4 99997062865946354 90286253528517386 47923874525283334 167974145946879310))) (.seq (.seq (.w4 176418223402458258 109853566351253102 47500356241528574 105061976062888178) (.w4 272122709308016490 162907566387827682 197495682193885966 100846740554975358)) (.seq (.w4 71688578500458 119557306154162434 101825825604963718 190068647576279170) (.seq (.w4 163330856878281322 176697825817986850 14289869534993546 83674971850087166) (.w4 36242658517779802 47781839817218734 257343623621839162 274091642428916638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 207098566579658586 80573661679257846 66783144461665602 179096758458195774) (.w4 99576744555778954 86632175909313454 179089912118184402 99576744555778954)) (.seq (.w4 61123508267977778 25266027799971486 213435348205374666 252695266324977218) (.w4 165862138743036590 61296160640799270 175997694578197826 281407646807559750))) (.seq (.seq (.w4 274091642428916638 76494541233430362 5280763245305422 83112820564236210) (.w4 99152569252645738 182896619134062178 169242020383364182 123927203284982930)) (.seq (.w4 274094215229019030 214140706637944574 163753056460413870 80439809072370210) (.w4 80573670269454802 47642103015998786 48063323377567046 162907566387827682)))) (.seq (.seq (.seq (.w4 66782972721302286 249354799744884542 215970169353344201 189931251421742626) (.w4 99855539606848878 64254997911509934 47923814225741258 47218872674747726)) (.seq (.w4 83669886423075062 175997694578984282 109848648502414918 192993890777630570) (.w4 189963459348465950 168254237964438141 58766197171753662 84374085075929214))) (.seq (.seq (.w4 47781839821145842 162907566387827682 109854197542357774 122096280383687295) (.w4 164175681252953390 164210449002599318 104080382965648677 74667265726289574)) (.seq (.w4 62559774321346610 100839851412227750 66787894747009698 249323798615752862) (.seq (.w4 204710010566021918 189928064646845522 47922706332453938 128569066635986254) (.w4 273104152115483158 94507394611322243 80439809072368378 179089912118184702)))))) (.seq (.seq (.seq (.seq (.w4 99576744555778954 197527020278614870 272962791835374446 51441036152605310) (.w4 62560268207592814 100839851412227750 167832661151910666 66787894852650358)) (.seq (.w4 45813262956955730 204707931937512114 189931603699897426 273104152071310386) (.w4 179089912118184518 99576744555778954 186549990108143422 220748685460184622))) (.seq (.seq (.w4 80433435501988638 47781839791262462 179089894937790118 99576744555778954) (.w4 66783054325680946 71008644044529470 168539879209239910 182893951913364094)) (.seq (.w4 92541261748048982 105061976062887630 66787894697333410 45813262956955730) (.w4 281407960365341362 179089912118183370 99576744555778954 94548016591604510)))) (.seq (.seq (.seq (.w4 63689939105420269 51442036677743450 167831492918315826 220784668649917282) (.w4 54818916063056869 85925813861549482 187258768229996214 86063463122670118)) (.seq (.w4 47359992391337430 48063323377567038 189931831319005978 47922706332453938) (.w4 100137761820968270 162907566387830354 37226253413812619 118438617302893434))) (.seq (.seq (.w4 42859575324380614 53553790620601166 273104152070654218 99433524505151726) (.w4 46798343859669846 74667819777033523 51023294560277358 59187825510781622)) (.seq (.w4 171775316571003298 96200101375185674 235250805874301614 103656972147820698) (.seq (.w4 172197907073012818 74945334820932222 91416336647651486 189931831389265138) (.w4 163190235357840758 52145200342567710 2443 0))))))))
def a21 : List (Nat × Nat) := [(1828,23021159918558008291864887654092917313294465466387),(1243,126945623644130118882050201),(1275,15496291941598385971362),(1771,68009456920236173154033683),(1349,990414600903503637046583615633),(1568,344251965476673839477433182974384420226656926971404433),(610,306879893125734974030817062136829810238957814039749718826644489007522252312969005674580017761377744830483)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62559628283808137 59885259481221822 80714390577415886 48205143163995466) (.w4 128569066635986262 99997062913266198 105069122906557490 195838050151275438)) (.seq (.w4 48485905187276134 52008006041011550 100137757407384606 52146591704096338) (.w4 175997694578722130 66782977065684550 108968885596921662 38741325592334902))) (.seq (.seq (.w4 256357138444779530 164033157000400334 23151327594060103 239890770523522206) (.w4 101825825630394694 233979091679512798 163751278232147386 80439809072370226)) (.seq (.w4 93380781709789950 281406083332901458 282537042763909974 88740490583675906) (.w4 80577694767715038 175997694578197826 187993138911710790 227367084011099929)))) (.seq (.seq (.seq (.w4 193726787131218998 64253391667794638 80574121248622830 102113635632874818) (.w4 109848661328860606 273109714014637086 47781839788384094 162907566387827682)) (.seq (.w4 77196497733782286 181341737679260470 52011192901637150 65655629696402878) (.w4 175997694578722130 99434074364120646 9925323938269034 249325083022663514))) (.seq (.seq (.w4 284820844327537034 249181751190951713 179656654643991350 59469923307426510) (.w4 80573670269454066 175997694578197826 100841449247673926 226346235816648510)) (.seq (.w4 121952184052941982 193728934556405034 187957086854388038 56086945130943082) (.seq (.w4 179089912118183578 109144973945540166 45818387106693402 175998506439483230) (.w4 76493936717666246 231554089821472906 89338624817302030 272962809010260729)))))) (.seq (.seq (.seq (.seq (.w4 230322025820132574 47218872757458646 105063651148237038 48630306395199430) (.w4 281406646021719482 47922706172675466 128569066635986254 109144956706689558)) (.seq (.w4 105209607192641818 249319082962126102 176561568019158239 163753129559134774) (.w4 121919238550131250 120653601840628466 209352019823238586 69142680360391578))) (.seq (.seq (.w4 101403707608729542 353186088555418 6403738256343062 74668103140966562) (.w4 163472328748369970 69456031567647278 284785333496649670 100136297115620858)) (.seq (.w4 109847132489320298 99432493709067722 273109714014637086 180357713637089118) (.w4 179089929298577074 99576744555778954 124342118749344991 123922972876541130)))) (.seq (.seq (.seq (.w4 38914974270691630 492604858762170 5700055115431938 101826787698874618) (.w4 58900273186539742 187962670334151078 163049368912201062 100139780443017774)) (.seq (.w4 47922929457236206 128569066635986254 99434087190041110 5567718639340374) (.w4 273109714014637086 102670620064948062 284785333593769354 225250360890791135))) (.seq (.seq (.w4 121952686646297574 101966644840176290 70441279824922850 205692965453760486) (.w4 99011277725045454 47359842060797266 128569066635986238 102108400116503062)) (.seq (.w4 109142092070194090 105209607192641818 176522437795448086 774066964338354) (.seq (.w4 5700063704973314 80012369607596282 5567718729650726 80053068903292762) (.w4 101684718767376413 70446141829613454 80436476257571534 48486145702299690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214135204793484638 227363776985502722 47922929663019806 128569066635986254) (.w4 73573874352460310 171777395342117453 97181479898519322 254103899816794862)) (.seq (.w4 82544102618368226 100140459062400034 47924067630384698 48344806952863054) (.w4 162907566387827682 281406646021589774 282390073281812422 85927845438627410))) (.seq (.seq (.w4 109847132395213826 98838638465321730 102107498334848998 182052330424600426) (.w4 65515291640268462 59463592686717726 48485905176397138 128569066635986270)) (.seq (.w4 49896943715291670 226202328634166322 196823827824575986 48626801591387898) (.w4 59464043658283806 48486768464823634 48063323377567070 162907566387827682)))) (.seq (.seq (.seq (.w4 66783054316505870 77200016531332926 251570709701299250 181342244523804410) (.w4 100981503745525178 180356614158488798 65655629678054174 48485905176397138)) (.seq (.w4 128569066635986270 99434387837751830 214140676381936470 273109714014637086) (.w4 284820114368831326 44544155972994313 37507298747160942 121811979148657578))) (.seq (.seq (.w4 77478321725971510 176419443295325010 166282444190548675 70379514037466) (.w4 39336722866700858 105349721759089358 272963457550321618 163893793948764394)) (.seq (.w4 47923569452061218 128569066635986254 105063651148763670 273101399050354846) (.seq (.w4 24843948566451102 66787894815821094 282539198994915134 109848232001870766) (.w4 45107694332315603 26530285759300242 105202670588199978 184965643309224494)))))) (.seq (.seq (.seq (.seq (.w4 213288825635932966 184866187853890594 105344975782877870 45813864496171730) (.w4 74669108213516170 24842316420679730 123922972864873326 274094215163483030)) (.seq (.w4 284789727449782014 282530810673695774 165861752303722330 94654295455109682) (.w4 88737445321311570 60308094715888962 47642103017047394 128569066635986246))) (.seq (.seq (.w4 66783290539315734 249359253625970494 168816213029750537 99856325385459050) (.w4 175009000661553826 58059928475339250 193028317982295586 64254997911509466)) (.seq (.w4 47359992393959662 102108082290099518 215966797675300950 52151827284956638) (.seq (.w4 99577238401779026 162907566387825714 168821182306751967 58061221239002474) (.w4 52148228219930038 109848687050819030 186409850668124938 272403419564017750))))) (.seq (.seq (.seq (.w4 80580800124881694 64248426562258242 175997694578722130 193059688492502598) (.w4 179371516099631485 168534888262862450 52148228219933362 109848687050819030)) (.seq (.w4 186409850668124938 272403419564017750 80580800124881694 64248426562258242) (.w4 175997694578722130 193059688492502598 60589230503429897 273104152236594342))) (.seq (.seq (.w4 47781839786805026 47218872645125590 162907566387827682 75086497410779918) (.w4 186267999692758846 51444691079202390 196968005575705962 272398901386482338)) (.seq (.w4 273104152115742806 57774330330154786 59885405509977426 179089894937790706) (.seq (.w4 99576744555778954 66783054315981618 22025791733473086 115197317184029038) (.w4 124912795204390342 22065985151737371 0 0))))))))
def a22 : List (Nat × Nat) := [(775,918844285347102739),(1617,337599989024398522216009670729003069587475),(1203,298121751335239822190390016606091164631059),(634,89727778358097036384203800671044346024),(1487,61662079772837667114835987),(702,3138886124297053508337053827973782672937023010905714204800),(465,40213345809179412697317057140890869779),(325,3772842660831700072568834350243859),(1771,60453412153612821895028755),(630,320305991810357251763697096339172291433457239654080652),(533,7379566913282882281491),(1926,12756517556262084203824747349829028278400175293230320363888659),(156,927837185649262611)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48633076501781625 208509265755178510 172195489059904526 105350305854589662) (.w4 79733458752571530 9924280162129978 284362837782497034 281834776943593562)) (.seq (.w4 102528761534814202 64254997911507618 47923023946516718 47359992391337294) (.w4 47500356241524030 179089920708381002 99576744555778954 102108082298489650))) (.seq (.seq (.w4 75091058834212714 230740677846010711 94788487423005526 248477900552472082) (.w4 230322098909811430 169379979051342702 180219857886059390 95492346756008734)) (.seq (.w4 54959447388784914 48205143163733314 128569066635986262 66783015661408790) (.w4 102113678608635846 99721098356792238 54648888024959122 64107706368463726)))) (.seq (.seq (.seq (.w4 100141451079260330 54959580547980882 66782972712912550 75091058835523674) (.w4 222019415960002366 62561165867812990 207102753974453586 47500356241529726)) (.seq (.w4 214133529538267378 48063323377568598 162907566387827682 35959348531268366) (.w4 211117188521646 71745323336542 5560138146715170 98167385501539342))) (.seq (.seq (.w4 273106080617532338 164314700753869878 274091642428916594 223707514326389311) (.w4 64077569541997890 98169412579822338 124342702714722518 186973535109057926)) (.seq (.w4 274092286825665430 254109092427273982 77196876813633674 62560727769090898) (.seq (.w4 47781839821146438 80714390577416434 175997694578459978 100841449247673926) (.w4 282396305239903282 249319576883628122 63369604530899030 186131472463628782)))))) (.seq (.seq (.seq (.seq (.w4 59885259481220898 175997694578197826 100841449247673926 207206448661203034) (.w4 230323249961046758 53555783495522006 59463300463527750 180360591103036186)) (.seq (.w4 218219155891488138 47781839807908166 162907566387827682 282820317327330062) (.w4 102111582664465326 207206448661202794 230323249961046758 47922826418394838))) (.seq (.seq (.w4 128569066635986254 180222941718843926 100981133437408262 181342055678415566) (.w4 251573940577440798 65655629771113866 48344806922454682 214135123029330714)) (.seq (.w4 282814532116351066 80433766192319318 175997694578722130 66782977065684550) (.w4 65697557167152958 115194452422099293 33004068558540134 260723909015835542)))) (.seq (.seq (.seq (.w4 96905515357249134 71144937175976674 218221806047136582 273104152100542310) (.w4 179089912118184174 99576744555778954 282814278572248114 281406899563727702)) (.seq (.w4 77484738543782215 220330969825220350 9930615346372534 282392066122779678) (.w4 249319576819670886 80439809041303638 80573670269454978 47642103015998786))) (.seq (.seq (.w4 128569066635986246 109854197541179926 49893945783519471 168253609789983498) (.w4 95633500680295918 105348257141951222 172197898483210426 169524667796756970)) (.seq (.w4 99011522504757862 80714858770925918 80434551983375690 83673554498559246) (.seq (.w4 66786528896681306 99433563159463538 281406109311896350 179089912118183370) (.w4 99576744555778954 237357297147284530 217617913145396590 37225733549398206))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84235172906732746 222898046068523522 217693555035671853 267615295695166477) (.w4 231590870794833374 105345083245135578 103937368978949906 95636838021534494)) (.seq (.w4 64248104439843754 167832532263176658 167695853558500194 215963142657476938) (.w4 48626380681317126 261708001840793014 243689750678018738 281406109119744238))) (.seq (.seq (.w4 179089912118183370 99576744555778954 109848644310076190 197527438083656351) (.w4 252696103890258734 276059325969405254 281835193549659794 99291782148590238)) (.seq (.w4 261708495733065142 91409310295853362 62560302589871906 100839877182818634) (.w4 101967439353285386 49189790369126394 47922706172682046 128569066635986254)))) (.seq (.seq (.seq (.w4 273104152115483158 58056920938809582 49190786783708606 52003986025651831) (.w4 57070986464921038 274372872634041946 273104152111811350 47922877917628194)) (.seq (.w4 47218872655480142 162907566387827682 99434387838929678 95674895542456994) (.w4 109849361571450293 281406654612572398 124209228104895911 91274607127101730))) (.seq (.seq (.w4 81000701833451150 47923608267854626 128569066635986254 167692069690085910) (.w4 281406654612571510 193695228686699366 126597075265455586 215402262842907226)) (.seq (.w4 201333075411146214 100139703131247394 47922929460911698 128569066635986254) (.seq (.w4 80434526262071830 101122997182599842 49900027471136594 46944345966873650) (.w4 111115642460638314 102529714942972706 172376826712755002 126878618890603637)))))) (.seq (.seq (.seq (.seq (.w4 274692727471808126 239746622896545421 127866027671752222 172341706958508902) (.w4 95498720385110554 175997694578722130 109848648502414918 67064499181127918)) (.seq (.w4 122485452603072318 128004450140888474 215402263094041178 175996028270611998) (.w4 128568675779021582 127194616907239958 127161438225375097 281406620221114214))) (.seq (.seq (.w4 179202660408691514 50878266391332306 208509265755184262 54959593466303014) (.w4 47642103015998786 48063323377567046 162907566387827682 99717628055587598)) (.seq (.w4 243689750678018738 27902812564818158 120683532303932774 98729738309012934) (.seq (.w4 47924136392328502 128569066635986254 101967662628147734 21927575648934670) (.w4 210194962900518013 163330917019620270 264798278003757999 94789887585619146))))) (.seq (.seq (.seq (.w4 89866733947392778 290977972220136926 102952030620287598 187253807592049094) (.w4 233841979118261022 10203633485941042 95498720326388262 47781839808956882)) (.seq (.w4 179089920708381002 99576744555778954 167834572409867314 66643081334164322) (.w4 80438911425120082 95633170153413294 55244645004189502 100137328121677402))) (.seq (.seq (.w4 47923814225747538 48063323377567054 162907566387827682 49192869736024846) (.w4 122060435540877118 78322785355505050 101969694165502298 278030118962109851)) (.seq (.w4 166708621025938290 52288995646444770 119557774151058230 38639026885951494) (.seq (.w4 46943956284677438 273104152176823210 179089912118183530 99576744555778954) (.w4 262302541297028146 179519116907582877 181376202 0))))))))
def a23 : List (Nat × Nat) := [(1589,958242970994518182406588432508),(571,900826039219003411),(474,990414600903427068706025513100),(598,4178627039304121926970447839485971),(1546,557135284737612620340347953168),(679,4158389202497451244112009174851603),(1224,34397932780137195256738696378463526931),(1951,40213366126260405499470421370594099219),(903,40380168645505747241288453818419642387),(2014,4198966403825341267411453038698515),(373,329431550663031243185065575495240820858899),(1259,2765572825204524482373376156470502451558350867),(155,4158389202497451181058315856781331),(1361,599230988655489211964094291987),(1894,280425904917119005002534632386633310535699),(1863,6626367423836956591327033451546634284552200909487158990180461181139230739),(1383,793039223480099844912192169155595484536882066786537436518660715335080946871271468)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57070737351447965 124766396998288986 176697052678135070 266630957813140682) (.w4 21887726897011378 127164973167614638 101121897637939046 273104152117709470)) (.seq (.w4 47781839786805026 179089894937790118 99576744555778954 167691172051487538) (.w4 95674895542456994 208509665014515473 273104152183114226 47923075481797962))) (.seq (.seq (.w4 128569066635986254 281407685403283990 96026804818086682 204705688756652974) (.w4 171634609291463598 83810812943730322 182893951930141126 283521384906426722)) (.seq (.w4 240452526661109174 99011522530050338 96758837954152718 83669912193665494) (.w4 99434087142065498 95634252377428638 47642103198455802 49189790369121606)))) (.seq (.seq (.seq (.w4 47922706172682046 128569066635986254 273104152115483158 176422027903469806) (.w4 174165852444106462 63689286258332498 103937369131914250 47924067634844446)) (.seq (.w4 102535848147879246 47500356241529598 128566734465864674 55241209244783126) (.w4 276868417146521966 281829434145707806 96760044842720254 47642103198454434))) (.seq (.seq (.w4 243694299049559366 48205143277900870 174167952722953558 64249740861703954) (.w4 109848201848495934 179089912118183530 215964714824960798 174202797756191626)) (.seq (.w4 174165173932071705 187253962062762834 215970328271325550 47366499308865386) (.seq (.w4 57774330315081022 175997694578722130 100841449247673926 281406109132459058) (.w4 25832571765885598 204144943152142939 100141000247019938 47922929484635730)))))) (.seq (.seq (.seq (.seq (.w4 128569066635986254 100002573356306966 49894568661947038 211321042288610354) (.w4 215402263017101914 180361132386356690 69455791048823322 175997694579246434)) (.seq (.w4 109848648502414918 39339784238237934 278133663043621806 68469988640621278) (.w4 62981668913747278 171772589231381942 98735442045113098 273104152120596966))) (.seq (.seq (.w4 96758837943929598 92677729923040594 48486145694041410 102530312103200094) (.w4 47642103198452538 233842670785987910 48063323377570462 215964714672919522)) (.seq (.w4 84517833301758858 83816886027488110 120690477423953823 104499193734171850) (.seq (.w4 171630498861483666 89868572275184394 252696254401028174 88034440812891058) (.w4 233841979148015802 183036441732122930 52565763290895134 95498720326388262))))) (.seq (.seq (.seq (.w4 47922929484630482 48063323377567054 109848661328335842 102532382171532042) (.w4 128569066670327158 240311716167488022 101121897637548574 281413260240554654)) (.seq (.w4 179515985773365151 54818971897497866 232294017068893606 172195050919498826) (.w4 84940788906529498 66644180951959454 95639775643240274 47647974285576978))) (.seq (.seq (.w4 81559137645823302 54959447388784282 83669877832877734 175997694578984282) (.w4 100841449247673926 167834572419566362 95674895542455138 10628470130547377)) (.seq (.w4 215969112686919958 273106067697898378 232539363895871726 95636970981886238) (.seq (.w4 162907566316655498 99434387999361822 274616943919433078 163188998293754658) (.w4 205553293032490866 100136245607204714 47781839781568082 162907566387827682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 80434509091769102 205590873947968158 248756725547081481 275359731666850430) (.w4 103941384859621786 165441902025708318 80715649213074206 102532377764627786)) (.seq (.w4 82830602613492558 261708001987461634 47781839781567154 162907566387827682) (.w4 109848644317809422 124065488391576334 252694854005199775 222720290183388518))) (.seq (.seq (.w4 187256401623587306 124063611450626974 100142056638324122 47642103054409298) (.w4 95634230841771334 233838448681097998 48063323377570462 240457985549473786)) (.seq (.w4 179089912118183370 99576744555778954 109848644247166782 202171225403200415) (.w4 221596439113569106 48630194655398390 240452526491502006 52145200342567710)))) (.seq (.seq (.seq (.w4 59885259481221702 48486768464299330 99434074379191646 95639711170368162) (.w4 128569066660632570 37233145632887318 266628024355720486 169560822847707918)) (.seq (.w4 114947917009194177 169521820175502661 240316698209623450 18789324627287451) (.w4 254527271822884878 78464961800508310 101971747273121178 197530375849418139))) (.seq (.seq (.w4 202176164496607018 266630356484688374 64254997911507950 47923023984133578) (.w4 47218872655480142 162907566387827682 80434509091769102 281406109153039010)) (.seq (.w4 278140599340567374 71284390638328398 60835956043221830 182471662118835278) (.seq (.w4 100139694509196814 47360035341016658 47500356241524030 118398482000448274) (.w4 71284089865835414 240310779691993898 224548146659395014 74382067108224410)))))) (.seq (.seq (.seq (.seq (.w4 11470416771221610 273104152117708450 179089912118183370 99576744555778954) (.w4 281406109150153778 205554538567895886 89581358087768302 179512360828867786)) (.seq (.w4 47923436274649198 47218872655480142 162907566387827682 109854197542357774) (.w4 197913788532855458 53698147703952470 55522844029293990 88455472154612718))) (.seq (.seq (.w4 47359992410998426 167832506531906878 83673554498554702 51442904260609370) (.w4 99439370000337202 47922706332452214 128569066635986254 68857511708922390)) (.seq (.w4 120930816148441022 176417012305035990 21752022957853019 121811979140661990) (.seq (.w4 69737996133534922 48344806930974782 243127118644977470 179089903527987446) (.w4 162907566316655498 197492452370094862 251852009787033858 55523681572167314))))) (.seq (.seq (.seq (.w4 62560302567330798 100839851412227750 82827140937093790 47781839781567758) (.w4 162907566387827682 55559476012321550 75648970572635977 217654032766666282)) (.seq (.w4 91409310295858446 47781839781568082 179089929298577074 99434388007095054) (.w4 175998819904719714 80438911482662470 261742816992364194 119841697242617845))) (.seq (.seq (.w4 176421672341408978 215789279222236470 119557632400629094 124063710307487110) (.w4 240310693845339346 163045898748726483 47922929663019806 128569066635986254)) (.seq (.w4 163082916946448918 55527302219372989 89727486984526326 261701671079053622) (.seq (.w4 47647974285576742 47781839819179334 179089920708381002 109848661497678606) (.w4 243765918 0 0 0))))))))
def a24 : List (Nat × Nat) := [(747,154147450966377974392930494),(603,1020128788623789082386657157260),(1686,415969918494420193301724733459),(679,7564065893511356096531),(1460,62569475230936276892000275),(1255,326705137768447778000285741269653299920915),(816,6420223604515091652627),(424,507615869445435602929552859155),(1406,15569835716916209270918),(495,1084509830362486426764259352729),(598,12053298257943408360144510036577550878290636808914466213584915),(820,326705303921934875341597248687438194810899),(1158,510091749487112882479361564691),(1859,99563371638388901618104461285769015001196487808983897221349515283)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 175998820059384477 205554538630549062 244081976801298670 202171934089614162) (.w4 75514263341829330 64254649996478530 59885259481220850 175997694578197826)) (.seq (.w4 281407646807559750 243689879613018786 205548925108422894 25685246633346727) (.w4 118715728706080110 27904865469143630 37225849521511782 118434313856552294))) (.seq (.seq (.w4 240316698214206918 118717455279492431 67911853344752130 10206257556293730) (.w4 82972087560896838 59885285254302002 100139724509876762 47781839781568082)) (.seq (.w4 48344806930974610 49190881156467762 215964594406367038 47500356241529598) (.w4 128566734465864674 80437747621761558 52712518134958007 105203078791498486)))) (.seq (.seq (.seq (.w4 171635618538785114 81419194764694282 217653105076799942 240455713386207734) (.w4 52565763446215762 95498720326388262 59464077855885778 92677094268013246)) (.seq (.w4 48205143163733314 99434387838141782 49190881220170398 80720369328917326) (.w4 205554538523067722 63122810173458670 66641213112781470 48485905393977270))) (.seq (.seq (.w4 99577144034788702 281793477678403142 75789407439883474 65937559908452018) (.w4 281410880993167286 95669226235300078 175993751830731217 100139694509198094)) (.seq (.w4 49190786676891218 220009380925349694 240452526522833398 74943011059337766) (.seq (.w4 95632624629652238 88461845908624030 47360731119027538 48063323377567038) (.w4 162907566387827682 84128288340511502 203156203129866701 77899907234207570)))))) (.seq (.seq (.seq (.seq (.w4 88461845908624878 91833120320194834 175997694578722130 102671036596293190) (.w4 109848248995484678 88314412668586151 86485701456630542 230741085768553203)) (.seq (.w4 100137422407144178 47923608090254930 128569066635986254 49894078972105238) (.w4 53694045898378290 99995787270099706 201889191955043067 71393135631754))) (.seq (.seq (.w4 206253935253192866 254107563467802634 101967233098909862 170651246326780666) (.w4 51583315500665778 165582652396733886 84373715647664742 99995894644803858)) (.seq (.w4 5419915963206410 103517673363409190 205689280236951194 282390082033227530) (.w4 88461845890274598 128569161002976594 214137459491541526 208329243137345878)))) (.seq (.seq (.seq (.w4 49475255191799974 100137297859118962 281406517134820810 172054094264208138) (.w4 205689280236951194 282390082033227530 88461845890274598 128569161002976594)) (.seq (.w4 214137459491541526 125153387519347030 68718874482643510 120826958438930262) (.w4 163330916970728654 115200139062843223 97745327627113014 190496524966238434))) (.seq (.seq (.w4 70868464787360690 97744502889580878 261985216315067854 99011522538182006) (.w4 47923917321995930 47218872686675278 179089929298578002 99576744555778954)) (.seq (.w4 282530673428991026 273106909654745378 95779615484218290 201889191955040819) (.seq (.w4 165578679441497482 165761911304032870 125327276714951449 5278650208685262) (.w4 165718394691191582 91839588719073406 101967233135746102 170649420966730142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51722601168443778 52146295457387046 99995800186325266 180360591128595210) (.w4 86485701302748554 103517699213431578 214134788112848598 47926395525864362)) (.seq (.w4 172763854837187918 282390082033227418 84098983751259430 128569161002452290) (.w4 175995581503050262 170928482288569215 49470810066326258 52146295401285490))) (.seq (.seq (.w4 102671032204986642 82403322165924866 172901272382146970 214134788112848598) (.w4 47926395525864362 172763854837187918 282390082033227418 84098983751259430)) (.seq (.w4 128569161002452290 175995581503050262 66640684695459483 10212090129356442) (.w4 52151573912952666 175997694578722130 281407646807559750 80434041015438090)))) (.seq (.seq (.seq (.w4 210164873514517898 254107507595483462 46937578061368146 59322653341452450) (.w4 55241356228363878 172056847452801442 100699685172873062 234125477142927062)) (.seq (.w4 273104152196356266 62559628251432738 93381782437037394 48486901608285506) (.w4 128569066635986270 214135140199633430 180216808491128102 99856600256549894))) (.seq (.seq (.w4 93000883480888686 38921438199224321 28506571969859010 57915145147581210) (.w4 170367915985536610 100141451138110450 62559576717860434 80573889312654674)) (.seq (.w4 175997694578197826 281407646807559750 46938999738666034 114950455495429582) (.seq (.w4 493154613925877 164037310233906506 114914553923050638 273104152071177574) (.w4 179089912118183370 99576744555778954 109847132322859786 46938256711288174)))))) (.seq (.seq (.seq (.seq (.w4 92959424161975758 84096462793547582 120791457390463214 123922977114233434) (.w4 246502817009798443 236931576793990226 54679613070967594 167975382873605742)) (.seq (.w4 100141000289620714 47781839786810962 83669877832877594 175997694578984282) (.w4 109848648502414918 99856381259618246 101970123667473718 215820949156694807))) (.seq (.seq (.w4 164033058220219510 55247579593116970 65937547054483874 100137834775644986) (.w4 179089912118189650 99576744555778954 101825065428518282 124343003403847746)) (.seq (.w4 281407444862967654 80434041015443290 254104737364348099 47926120809962666) (.seq (.w4 128569066635986254 46939304681214486 258223920261565902 22307671661544217) (.w4 119700921189204502 52714068621987022 82403283398231690 51722614129759266))))) (.seq (.seq (.seq (.w4 59463180369857310 175997694578722130 99997024317541958 48909629471918858) (.w4 46938256685730638 92959424161975758 84096462793547582 205654960289941742)) (.seq (.w4 86489519571931898 273104152119019814 47922929491051978 128569066635986254) (.w4 49894474109096470 91276014784449586 118576339964337322 58900324700461458))) (.seq (.seq (.w4 59469923307423374 175997694578722130 99997024317541958 180360591232404530) (.w4 190496821341521206 88878925882367847 181627284477250442 103380316014709154)) (.seq (.w4 65937547020273398 89019968295865146 179089912118184578 99576744555778954) (.seq (.w4 180216920281385198 48909629471921158 282392607280138346 82544114333753150) (.w4 282391262972675954 46499210 0 0))))))))
def a25 : List (Nat × Nat) := [(597,923347885646553107),(1214,43849665680474204133191235093619803128765728497760),(883,1080976074177642515),(354,544486184904802773190936952915611000922128)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 52151573912946057 175997694578722130 281407646807559750 54783591074565170) (.seq (.w4 179657569469793706 54855479145858586 275355591155195025 54822377963193762) (.w4 273104152077469306 47923023980332834 207102754192033102 80573661679257846))) (.seq (.w4 83674971663959362 175997694578984282 100982186736029254 80439817832176778) (.seq (.w4 274091642415811338 38880512542312790 20766379496899670 233976467400498190) (.w4 52707823722237286 163893798269687246 56086588750891806 93380781709788826)))) (.seq (.seq (.w4 109848661279573314 180501410284247806 47500356241527498 128566734465864674) (.seq (.w4 39055521725649430 22736704340034642 87476103806524818 48628317707372958) (.w4 47922706118542790 247071436345115982 5419860077906250 18088549001267750))) (.seq (.w4 282538352665761062 176417476122713690 49897759856860782 80573661679257846) (.seq (.w4 175997694578197826 162907566478265118 99996551918848782 44966268601994290) (.w4 12878332754854686 105347874924202822 193731146397844954 88456567453192746))))) (.seq (.seq (.seq (.w4 47781839788377658 179089894937789978 99576744555778954 273385614216858394) (.seq (.w4 18093101722828954 228633090012775995 264516124561966162 266348795557380906) (.w4 86625713173235218 100139707428834166 247067703894410778 47500356241528574))) (.seq (.w4 214133529538267378 179089920708381002 99576744555778954 273106909476880538) (.seq (.w4 240310208661626718 101972674926546370 19632886086538627 100276313115525922) (.w4 192178902312093658 56087103940398282 99155472751728238 180501418885973450)))) (.seq (.seq (.w4 204567138539999910 100139724606473850 54959447388785106 247067703885235918) (.seq (.w4 47500356241528574 214133529538267378 179089920708381002 99576744555778954) (.w4 31040950651519130 37230878925065666 273391193516481198 176417793967982830))) (.seq (.seq (.w4 101966876602867310 167973338495485563 58764741311924686 39055521723418030) (.w4 101543259663041618 254103203974290834 56086532716565890 115195195629966058)) (.seq (.w4 100137834722953062 47781839813151186 99715562336093722 47642103164902254) (.w4 47218872674747718 48063323377571782 162907566387827682 273103885739821838)))))) (.seq (.seq (.seq (.seq (.w4 190488742507643762 282538352854893602 109848644130643546 84092172113482646) (.seq (.w4 28078501188503951 25825722128728654 105347874924202822 54823245388776922) (.w4 163893798256580206 47781839815379742 207102754022819354 80573661679257846))) (.seq (.w4 83674971663959362 175997694578984282 5421432142761542 257065357042453030) (.seq (.w4 99433490351464286 84099013905419314 103098062646642058 220466824053066190) (.w4 64254997911507622 47781839791262162 83674971850088254 175997694578984282)))) (.seq (.seq (.w4 282533546714402374 211712954960214 27940040039531054 101544256093489954) (.seq (.w4 105347874924201670 182889923092483274 54822244796798038 62563296260331118) (.w4 88456567453192742 61292853407974738 99713985866172886 80719269846259878))) (.seq (.w4 47360623744582986 48205143319184702 128569066635986262 91409164135764502) (.seq (.w4 257060104374392102 99433490351464286 84099013905419314 101542949419713930) (.w4 170370857903916562 233837121707646006 99293379769862558 247067703843293982))))) (.seq (.seq (.seq (.w4 47500356241528574 214133529538267378 179089920708381002 99576744555778954) (.seq (.w4 31040950651519130 37230878925065666 80439817832176778 274091642415811338) (.w4 19882201481676170 119557357517078534 101544256162824986 51302330115229382))) (.seq (.w4 120683184439756346 196405330474503090 88458513072981642 247067703849190938) (.seq (.w4 5419860077906250 18088549001267750 282538352665761062 176417476122713690) (.w4 207101457006272110 214133529538267378 182893956110813526 240312291682489354)))) (.seq (.seq (.w4 59469923307424142 49894791888438610 179089903527987446 162907566316655498) (.seq (.w4 228633090012779607 264516124561966162 176419426117419818 233979876539466610) (.w4 31033468827934486 266346489182489346 183172991533653046 180501028032156750))) (.seq (.seq (.w4 100137753280583350 54959447388784282 243127054211287646 47642103164902254) (.w4 47218872674747718 48063323377571782 162907566387827682 91409164158438158)) (.seq (.w4 37230878925069906 273391193516481198 176417793967982830 86063540418715246) (.w4 167973338495491695 208771298 0 0)))))))
def a26 : List (Nat × Nat) := [(354,7637852855511939162131),(398,416901733999581866688813242084878644119151919723432394916272926757416664765374483),(611,594271672195349168479173484563),(220,29324052968801631724412457456363562811282067447820),(1947,594271671641946846267886936083),(1592,5352826783327682492019223776400880417065140380)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x28004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f710a018c430845e10a7f14e029905318a6014ba275048d091611da2390455884610681c8832986490c8a17c82f685c80b3a166429f053d0a7814ec29d05390a7014dc23d8474089a0d9818182fd05980b200fc0019 else 0x288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca011401) else (if page < 3 then 0x290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441 else (if page < 4 then 0x298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481 else 0x2a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794cd2998532ca6514c92990531ca6314c52988530ca6114c1))) else (if page < 8 then (if page < 6 then 0x2a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a819502 else (if page < 7 then 0x2b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa21543 else 0x2b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac21583)) else (if page < 9 then 0x2c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c3 else (if page < 10 then 0x2c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b021603 else 0x2d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b221643)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b421683 else 0x2e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c3) else (if page < 14 then 0x2e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b821703 else (if page < 15 then 0x2f065e08bc097802efe5df8bbe977c2ef65de8bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba21743 else 0x2f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc29784))) else (if page < 19 then (if page < 17 then 0x30066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c4 else (if page < 18 then 0x30866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c029804 else 0x31066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c229844)) else (if page < 20 then 0x31866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c429884 else (if page < 21 then 0x32066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c4 else 0x328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a3230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc831904))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947 else 0x338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987) else (if page < 25 then 0x340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7 else (if page < 26 then 0x348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07 else 0x350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47))) else (if page < 30 then (if page < 28 then 0x358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87 else (if page < 29 then 0x360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7 else 0x368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07)) else (if page < 31 then 0x370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47 else (if page < 32 then 0x378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87 else 0x380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x389c7130e259c4a38927120e239c4638847104e201c3f387c70ece1d1c39386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07 else 0x39247240e479c8e3918722ce451c893910721ce431c8539087208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f) else (if page < 36 then 0x39c27380e6f9cde39ba7370e6d9cda39b27358e6a9cd439a47344e681cce399a7330e659cca39927320e639cc63988730ce611cc0397e72f8e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395a72b0e559caa395272a0e531ca53948728ce509ca0393e7278e4d9c99392e7254e4a1c93 else (if page < 37 then 0x3a6474c4e981d2e3a5874ace949d283a4e7494e919d223a40747ce8f1d1d3a387468e8c1d173a2c7454e8a1d133a247444e879d0e3a18742ce851d093a10741ce829d043a067404e801cff39fc73f4e7e1cfb39ee73d8e7a9cf439e673c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce2 else 0x3b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d763aea75d0eb99d723ae275c0eb79d6d3ad875aceb51d683ace7598eb29d643ac67584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7550ea89d503a9e7534ea61d4b3a947524ea41d473a8c7514ea21d433a8074f4e9d9d393a6e74d8e9a9d34))) else (if page < 41 then (if page < 39 then 0x3b9e7738ee69dcc3b967728ee41dc73b8c7710ee19dc23b8076fcedf1dbd3b7276e0edb9db63b6a76d0ed91db13b6076bced71dad3b5876aced51da93b507698ed29da43b467688ed09da03b3e7678ece1d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8b3b147624ec41d873b0c7614ec21d83 else (if page < 40 then 0x3c2c7854f0a1e133c227840f079e0e3c1a7824f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77ccef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd0 else 0x3cce7998f321e633cc47984f301e5d3cb47964f2c1e573cac794cf291e513ca0793cf271e4c3c967924f241e473c8c7914f221e423c827900f1f9e3d3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7894f121e233c447884f101e1f3c3a7864f0c1e17)) else (if page < 42 then 0x3d9c7b34f661ecb3d947b24f641ec73d827b00f5f9ebe3d787aecf5d1eb93d6e7ad8f5a1eae3d5a7ab0f559ea73d467a88f509ea03d3e7a78f4e9e9c3d367a64f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f431e7c3cf679e8f3c9e753ce079bcf369e6c3cd679a8f349e68 else (if page < 43 then 0x4dca9cb52d1a7373ee69ca50421f824d548a7d36c268b432a92c52e01fc74be09378fc5a6a3492e941d295259e3f32959108da1194cba7db524ea5dd3f34815d338252740d693d5337a1f04bb49031332a14b42ec85290f5a52e4ef68818f7c1ef73de67bbcf771ee53dc87b8cf6d1ed93dae7b50f689ed0 else 0x966937ea03e438a83c106222d5484086dd0a8a4e04bf086f5126a56c427886752cba1d8414e8881298a1dc482a89a52c124a748ba90f5343226e49569435308a2f2427a919d108259645b286092ffa6514cd886013ba216043409cc4fef26d74ec093d91361fa9))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8034 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-8034)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 55, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2807) : wantedMask i=outRhs i := by
  by_cases he0_22 : i<1408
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
    · by_cases he33_38 : i<2432
      · by_cases he33_35 : i<2240
        · by_cases he33_34 : i<2176
          · have h := outPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := outPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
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
      · by_cases he38_41 : i<2624
        · by_cases he38_39 : i<2496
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1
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
