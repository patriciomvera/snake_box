import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3540d403480d103400cf03380cc03140c402fc0ba02b80ad029c0a202840a0027c09a0254094024c092024409002280890220087021806d018c062018405f017805c015804b0128049011c0460110043010803f00f803d00f003b00bc02e00b002b0098024006c01a00640180058014 else 0x6501930648191063418c062c186061418205e017405b816b05a8164057c15e057415a055c150053c14e053414b0514144050c142050013f04f813b04e813904e013504bc12e04b412c049c1260490120043410b04281090420106041010304040ff03980dd036c0da03640d8035c0d6) else (if page < 3 then 0x8c022f089c22508802190860211083020b0824208080c20207fc1fe07f41fc07e41f807dc1f607d41f407cc1f107c01ee07b41ec07ac1ea079c1e507901e307841e007681d5074c1ce07341c907201c707181c207041c006fc1bd06d81ac06a81a5068c1a1066819906601970658195 else 0xac42b00abc2ae0ab42ac0aac2a90aa02a70a982a50a902a30a7c29e0a7429a0a5c2960a542930a442900a3828a0a202870a1428409e427809d027009bc26e09a826909a0267099826509902630988260097c25e09682590960253094824c092423a08e423808dc23508d023308c8231)) else (if page < 6 then (if page < 5 then 0xd4034f0d3834d0cd83350cd03330cc43300cbc32e0c943240c5c3140c4c3050c103030c083010c002fe0bf02fb0be82f90bd02f10bbc2ed0bac2e80b7c2dc0b6c2d70b542d40b4c2d20b442cf0b382cd0b302cb0b282c90b202c70b182c50b102bf0af82bd0af02bb0ad42b40acc2b2 else 0xf783dc0f643d80f5c3d60f483d00f3c3cd0f303cb0f283c90f203c70f183c30f043c00ef03ba0ee43b80edc3b60ed03b30ec83b10ec03ad0eb03ab0ea83a90e7839d0e7039b0e683990e603940e283890e203870e1836d0db036b0da83680d9c3650d903630d883610d8035f0d78351) else (if page < 7 then 0x11a84681198462118445f117845a11644551144450113c44d113044b1128449111044210fc43d10ec43a10e443810dc43510d043310c843010bc42c10ac420107841c106c417105840d103040b102840910203fc0fe83f90fe03f70fd83f50fd03f30fc83f10fc03ef0fac3ea0f943df else (if page < 8 then 0x13c04ec13ac4ea13a44e8139c4e613904e213844dc13604d713404cb13244c613084c113004bf12f84bd12f04bb12e84b912e04b612d44b412cc4b212b84ac12ac4aa12984a11280494124c491124048f123848b1224488121048311f847d11f047b11e847911e047611d447411c846c else 0x17b45b616d45b416cc5b216c45ab16a45a816585931648591164058f163858d162c58915fc57b15e857815dc57615d457315b456a154054c150053e14f053a14e052a14a45231488521148051f147851d147051b1464518145c5161454513144850d143050b1428509142050714144fe)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1a4468f1a246881a186841a0c6821a0468019f067419cc67219c066e19b066819986651990663197c65e197465c19686591960657195865519506531948651193464c192c648191c63d18f063318c863118c062f18b862c18a862918a0626187c5f717d85f517d05f317c85f117bc5ee else 0x1c9c7261c947241c8c7211c7871c1c6c7181c5c7141c4c7121c4470b1c247081c147021bf86fc1bc06ef1bb86ed1ba46e81b986e31b886e01b7c6d91b5c6d61b546d41b406cf1b346cc1b2c6c71b0c6be1aec6b91adc6b61ad06b31ac86b11ab86aa1aa06a71a606971a586941a4c692) else (if page < 12 then 0x1f447d01f387cc1f2c7ca1f247c81f1c7c61f147c41f0c7be1ef07ba1ee47a01e7c79e1e7479a1e647971e587951e507931e487911e4078f1e3878d1e3078b1e287881e1c7861e147831e087801dfc77e1df07771dd87711d907631d887611d8075f1d7475c1d5c7561d3c72a1ca4728 else (if page < 13 then 0x23608bd22f08b622a88a922a089a224887321bc8642188861218085f212084720dc82b20a882920a08272098825208c8222084820207c8162054810201c805200c8001ff47fc1fec7fa1fe47f81fdc7f61fd47f31fc87f11fb47ec1fac7dc1f6c7da1f647d81f5c7d61f547d41f4c7d2 else 0x26d89b526c09af26b49ac26ac9aa26949a0267c99e267499c266c99a264c97c25ec97925c496a2598964257895d256c9582558953254494f253894d24bc92d24b092b24a891d247091b24689192460917245891324088fd23f08fb23e88f923e08ed239c8e523908e323808db23688d9))) else (if page < 16 then (if page < 15 then 0x2918a45290ca422904a4028fca3d28eca3a28e4a3828dca3628d0a3328c8a3128c0a2f28b8a2c28aca2a28a4a282890a22287ca1e2860a112840a0f2838a0d2830a092820a0727f89f827d89ef27b49e2277c9dd276c9da27649d8275c9d627549d427489cf27389cd26f89bb26e89b8 else 0x2d80b5e2d70b592d5cb532d44b4f2d34b4b2d1cb412cfcab72ad4ab12abcaab2aa4aa52a8ca9d2a54a932a44a8f2a38a8d2a30a8b2a28a892a1ca862a14a842a00a7f29f8a7729d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca662990a632988a602970a5b2968a58293ca4d) else (if page < 17 then 0x318cc61317cc5d316cc593154c51313cc4b3124c47310cc3f30f4c3930dcc3530b0c2a3098c243088c173054c11303cc0d301cc053004bff2fecbf92fdcbf52fccbcd2f2cbc52f0cba32e84b9d2e6cb992e5cb952e4cb8f2e24b852e04b7f2decb792ddcb752dccb712dbcb6d2d9cb63 else (if page < 18 then 0x448d12244651174459115443510b442110744190fe43f50fc43cd0f043bd0ee43950e4438d0e243650d7433d0cd43190c5430d0c142f50ba42e10b342b50a942990a54288c9f326cc973254c933244c8f3234c85320cc8131fcc7d31ecc7931dcc7531ccc7131bcc6d31acc69319cc65 else 0x46e51b746d91b546d11b146bd1a9469d1a5468d1a2466d199465d196465518d462d1894621187460117e45f117945e117745d516e45b116b45a9169458115e457515c456d15a4565158454514f453914d453114b45291494515143450513f44f513b44d913444c512f44b912d4499124))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x4a352854a0d28149d527449c927149c126a499126249852604975258494124e4931242490524048e523848dd222488521f48752194849211484120f483920d482120047fd1fe47f51fc47ed1f647c11ee47b11eb47a91e1477d1dd476d1da474d1d1473d1ce47351c747151c347091c1 else 0x4d613564d5134a4d253484d1d33f4cf533b4ce53374cc132e4cb132a4ca13224c8131f4c7931d4c613164c513124c293084c193044bf12fa4be52f84bd92ef4bb12ea4ba12e64b752d94b5d2d44b4d2d24b2d2c64b112c24b012b94ad12b24ac52b04ab52a74a8d2a24a852984a59294) else (if page < 22 then 0x50f143b50e943750d143150bd42d50b142b50a942950a1427509942550914235089421507d41d506d419505d4165055413503140b5029409502140750193fc4fed3fa4fe53f84fdd3f64fd53f44fcd3f24fc53f04fb53eb4e093804dfd3774dd13734dc93714da93664d953644d8935c else 0x543d50e54194f753c14ef53b94ed53ad4ea53a54e8539d4e653914da53654d8535d4d653554d4533d4ce53354cc53214c753154b552d14b352c54b052a94a65289483520948051f547651a54675195460517d45e5175452514144e513144b5129449511d4435109441510143f50f943d)) else (if page < 25 then (if page < 24 then 0x58296065815603580560057cd5eb57995e257855e0576d5d457455cb57215c056ed5ba56e15b656c15aa569159c566d5975659595563d58e56255885611583560157955e157655d556f55b556c55a156355715575555554553154054f953c54d55305499524548d52254855125445510 else 0x5c8171e5c657095c217055c116ff5bf56f95be16f75bd56eb5ba16e55b8d6e05b7d6de5b756db5b5d6d65b4d6d05b396ca5b256c75af96bb5ae969c5a616975a356895a1d6845a0d67859d56735995656594d65159416485915641590163d58e963958e163558cd63158bd62d584d60b) else (if page < 26 then 0x626588e621988561ed86f61b9862618185f617585c615d8566155850613984360c982f60b582c60ad8296095822608181f606d8196051813603580c60017e85f7d7da5f517ce5f357c85f197c05eb17a45e817965e557925e397875e0d7795dc57705d957645d317475ced7345ca1727 else (if page < 27 then 0x684da12682d9fe67c59f067a99e167659b566bd9a9669599e667198f663998d661597765d997365c9967658194e6529949652193764d592e64b5926649591d644d912643d90b641590463e98f963d98f463a58e163698d563458d063318c9630d8c163018bf62cd8b262c58ad62a589e else 0x6de5b776d91b5e6d59b516d1db406ce1b346cbdb2d6ca5b216c81b186c5db166c55b0f6c31b096c05afc6bc9aee6b85ac86b0dac16aa1a9b6a65a986a5da966a09a7c69e9a7969d5a7469cda6f69b1a6b69a9a696991a61697da5c6961a486919a4368f9a3968cda20686da176855a14)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x7445d0b7425d0773b5ce973a1ce27311cb972ddcae72a5ca7726dc997259c957241c8e7225c7e71b9c627179c55713dc4c7129c48711dc447109c3e70cdc3070a9c1d703dc0d702dc067011bfd6ff1bf16fa1be66f7dbd56f29bc36ee9bb96ed1baf6eb5bab6ea9ba46e8dba06e69b7c else 0x771ddc67715dc476eddba76e1db576cddb276bddae76adda87699da57691d9f7669d997631d8a7621d817601d7d75f1d7b75e5d7875ddd7575d1d7275c1d6e75b5d6a7595d627571d5b7561d56754dd4f7515d437505d3e74f5d3c74edd3974ddd3674d5d3074bdd2c74add297455d12) else (if page < 31 then 0x7dcdf6f7d95f647d8df627d79f447cf9f2c7ca1f1e7c71f187c19f007b6ded87b5ded67b39ec57b09ea67a85e9d7a21e8779fde6e79b5e6c7981e487919e4478fde3778d9e297895e227885e1f7839e0777f9df277a5de8779dde1777dddc776ddda7765dd87751dd2773ddcc772ddca else (if page < 32 then 0x822208381f607b81da07181c2067819205b8166050811a042810602b80aa027809a022808200b801e0007ffdffc7fedffa7fe5ff67fd1ff27fc1fe97fa1fe47f81fd87f5dfd37f35fcc7f29fc97ed9fb17eb9fad7ea9fa47e8dfa27e79f997e61f977e59f927e3df8d7e0df817dfdf74 else 0x8aea2a68a9627f89f227389ca26d89b2257890223c88c622f889a22588921f487c21ef87961e186e61b486a2191860e177858615f854a14a852613a84e213584d213384ca13184c212f84a6126847a11a84620fb83d20f3832e0c883020bc82e60a4828209d82660968246090823208b))) else (if page < 35 then (if page < 34 then 0x8fda3e68f8a3e08f623d78f5a3d58f4e3d08f2e3ca8f223c58f123be8eee3af8eba3ac8eaa3a58e8a3a18e7e39e8e7639a8e4a3908e3e3858df23738dca3718dc23678d9635f8d7234d8d2e3498d1a3458d123418d0233b8cea3358cba3278c7a31d8c6e30f8bea2e18b6a2d08b162bb else 0x943e50e942650093f24fb93ea4f593c64f093be4df936a4d893464c8931a4bf92f24b892d64b492c64ae92b64ac92a64a8929e4a49262491923648c922e48a9226488921648491f647b91e647791d2468919a463918245e9176458915e450913644890a24279096423908a4108ff63fb) else (if page < 36 then 0x98626169856614984e611984260a981e5f897ae5e197765d797465cd972a5c5970e5bc96ee5b696d65b496be5ab96aa5a9967a58c962658595f657c95da56f959e55a9552553953654a9526548950653b94e653894d253294c653094ba52d94ae527949a524948e522947251b9462512 else (if page < 37 then 0x9a2e68a9a266889a1a6859a126839a0a6819a0267f99fa67d99f267b99ea67999de67699d267399ca67199ba66d99b266999a265e997665b996a6569952652993e64c992e647991264198f663c98e663898da63598d263398c662e98b26269896621988261f987a61d987261b986a619 else 0x26f59b9e6909a3e68e9a3668c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2375 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 7, refAt (2368+i.val)<9974 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2375) : refAt i<9974 := by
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
  · by_cases he19_28 : i<1792
    · by_cases he19_23 : i<1472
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
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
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
    · by_cases he28_33 : i<2112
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4920, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2375) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4920, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 332071807040161337 334045159573226906 100279345559445894 329400624977748810) (.w4 153478455453746482 140395512463824462 84655993921512643 199923724870945122)) (.seq (.w4 494291991107138 59463867600143902 101376311080587118 200768145415671286) (.w4 197816656898073883 494305698456206 317857316162306050 324190232683286830))) (.seq (.seq (.w4 152495199841750878 312201051544167398 331513602760710730 138847730806628742) (.w4 120690060763407638 75930278081137482 333760145624605890 154750568818349626)) (.seq (.w4 150247377331622014 154601559345270618 153478455453754634 333804005836133966) (.w4 1733563911578281 21327749066069414 236517172717093462 72696949502843426)))) (.seq (.seq (.seq (.w4 55661678793786950 200067868128380446 267899712697213770 312265543612172342) (.w4 86774701178430725 23578260337927010 206117235262560790 146588146631378630)) (.seq (.w4 46799950148476350 138425213398749038 323349033280540938 325005693388137670) (.w4 120968194196965794 139120804916959182 329400625021654586 155165338166562886))) (.seq (.seq (.w4 154745109870871858 200907448417985534 214458856388104430 312233189628254793) (.w4 73958746512496590 46805400537597034 333200223797317930 317859841852772206)) (.seq (.w4 152495199841751342 331235731353576422 330805264130811135 193312640570426438) (.seq (.w4 46795955889968506 60730023873651979 334015430850580350 326161446471666034) (.w4 19211348130730294 197808272903045770 149538054689858830 137853213934421446)))))) (.seq (.seq (.seq (.seq (.w4 238621672130678614 55663624458541142 221028227855352998 193449577178011798) (.w4 138979010772673734 151795562555704626 153484283560797438 154750736276067918)) (.seq (.w4 204708902546118302 59749765233743550 24281475221494254 76353606104876074) (.w4 252563157496436802 139261568238029822 153480542693168710 150950824090474062))) (.seq (.seq (.w4 218497280798792175 122238216252492762 201049633368247294 132366147432847094) (.w4 86069948770487246 252563148810293274 200628417190235918 152495199841752650)) (.seq (.w4 232540643847644134 59470572025748082 215543717798809910 55104729091211878) (.seq (.w4 44967334838731298 49750712874371062 310825969368108986 201894036820924026) (.w4 193590726874440522 138979010941228410 153484412415968562 154750736276067918))))) (.seq (.seq (.seq (.w4 138280833824658750 148549589474149418 138839212958000274 85365342209770886) (.w4 76210790958303430 64531829935374354 139129192988083990 138275752824218242)) (.seq (.w4 201894036827347030 329400625013657902 138988438227330246 152495199841748274) (.w4 247352390534800358 70388111705662 197535250481088298 85367480008148274))) (.seq (.seq (.w4 327289350984534214 84515445306624182 153478953554744902 331235546673649230) (.w4 192045658678202438 137010781967557474 76071861842283454 251149976022485366)) (.seq (.w4 138837641855176046 44832979658409502 150945429490572666 37507711025348614) (.seq (.w4 247207346123378522 231730517531238074 155169770576355970 200625530974315786) (.w4 317861778768074298 153480130369360174 331235546673649230 151795433700524722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 216812136624923902 211121317676834 53732439661938166 228599380044486577) (.w4 318706817746928494 92961837814580370 237081771813572406 132934535898794942)) (.seq (.w4 85641083165281234 317861744408201590 331231810053019002 120971535730410162) (.w4 146581704045430902 323349033222210626 37511147185575530 148553051117130042))) (.seq (.seq (.w4 141623874058134674 222015971384304766 203717525131822254 197813409736492614) (.w4 154750568817038918 331231810053019002 120971535740109490 155166690835105910)) (.seq (.w4 148549589474149446 152499121132736730 222054682031629286 155032069432222901) (.w4 105773695178050130 106471966780890434 213427733594698 327286981312317826)))) (.seq (.seq (.seq (.w4 200627541177343530 153480139075032650 128708678698735182 3591131790515170) (.w4 138275752824212770 200205238617182446 38496438301561026 221703419323814014)) (.seq (.w4 318700993771274326 92961837814580370 237081771813572406 132934535898794942) (.w4 85641083165281234 271703709255666038 56512348604923906 219204674896725582))) (.seq (.seq (.w4 120971535740112458 155166690835105910 38352140390961222 200205199790113834) (.w4 154750568818349642 200907448469230974 24287325247967470 219238454914519166)) (.seq (.w4 106477876655886529 85219145577728110 155134673052968134 200907448433190066) (.seq (.w4 329400625134768366 111541235137288739 312374137658215714 269582661092312230) (.w4 195281556715937146 200205324407084726 201048224728159850 193449577062274806)))))) (.seq (.seq (.seq (.seq (.w4 323349033280540938 219205821586154694 148549160151617830 312412208253183122) (.w4 310398950894014145 222018119098109502 21891961774215034 22871128218343554)) (.seq (.w4 203723353592365066 317861654236694094 200907448469229870 140390277065150590) (.w4 3591131790515170 323349033400209186 271665678541198954 276801363141140154))) (.seq (.seq (.w4 146581704145967609 236790834906865330 225111345833514654 154748052070405622) (.w4 276764856036824442 24287398105126998 329400625143943386 323349033280540938)) (.seq (.w4 326588623062803274 18513712080028838 111537833362919618 154750568757264486) (.seq (.w4 148554550167803258 151789966377297042 75931566563075326 152493314442071398) (.w4 234017368541832166 143342078959360117 41308396433384026 200341092480255766))))) (.seq (.seq (.seq (.w4 139551328090003010 148553051103895226 152495199841756306 213676636537955302) (.w4 135746042856672354 18654518493255726 71058292678186 75930479941322514)) (.seq (.w4 251149739606870134 312371101036381834 333622930077064890 201894045413086790) (.w4 193449585616036682 323349033280540938 329400624856240302 42266613482721498))) (.seq (.seq (.w4 34129543192182798 146582700743270050 297875114013297738 137855520341826650) (.w4 102249665911262686 75931364747184654 60735890706861430 201894036822888306)) (.seq (.w4 153480138972141314 148549160149390926 74806706098218130 152498283629579766) (.seq (.w4 74103022960452582 275961198769153290 90145468938264849 318703420678801522) (.w4 204181698 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2373,8397903043286046621162866650275870),(2359,1405117107634680841841354014146252252708618272),(2374,1084512552622341401322846314550),(1523,5152326312813182279345158276890654),(2367,927847635976044598),(2371,111225344850645034042138671),(1794,347130055922519310451780529165112221786170),(2208,174243349379418966765197269783008732512262),(25,1356849386040679731174355132446),(381,869072597410931234955730485282),(1516,12913288357932668928030),(1672,5152242115056456610641389325631536),(1662,36890255453119132956658155011524968496),(2370,7600720657889886847030),(1960,7600720649643146985526),(1557,1563334791232184855701440046170411016379323440170722050092)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 199918643771283541 126877996417619514 207239832222503066 74103022960446966) (.w4 301957008008746758 74806706268475630 219243990961956106 200209207106674385)) (.seq (.w4 86912920930067274 146582417116826722 317861727310257334 152495199841752446) (.w4 277649932662285286 276799065223797597 132934222240227349 120403242789047658))) (.seq (.seq (.w4 120442266977111378 126881535292277921 140536490521466626 150246483815894518) (.w4 41879584074699066 24285637333811202 329400625143943386 200907448469362042)) (.seq (.w4 219238545103196398 297873988711685209 200768145506244146 76352847089181842) (.w4 128144972903681586 41729706966164143 41879511119629158 24285637333811202)))) (.seq (.seq (.seq (.w4 193590318972080254 150945678764740874 125755635547966538 323349033374650674) (.w4 151795562480210234 313740990602487038 34274141952353338 200344030215996370)) (.seq (.w4 90712983434270282 30755704820009430 152495174232900770 326339683554632678) (.w4 326304189680264405 309418049065127914 110698463605360402 82264182528347234))) (.seq (.seq (.w4 114352273821469194 128143804648327290 219202527325130290 200349944354243750) (.w4 200486661939336758 193590726831314506 24283347950048634 74806706274111614)) (.seq (.w4 152498283629579766 74103022960452582 275926014397064458 922247899420759) (.seq (.w4 141656656682229334 126883291901791094 38352200670842950 275924317947760474) (.w4 154464128815664630 140528686441767302 154750568652940554 200907448482207490)))))) (.seq (.seq (.seq (.seq (.w4 329400625134768366 333200635943396550 76212959867741451 251147510519107878) (.w4 17381588895081026 358069530461810 5707339601477654 136022810722107566)) (.seq (.w4 146588202471724650 148556311088012090 200907448469365906 200208777670234350) (.w4 102253578785693347 329402201272814094 266496525479483479 42010146783035978))) (.seq (.seq (.w4 59888089853527186 218358944212656994 139122763421126218 124767844522073058) (.w4 200202601319042442 193589137845327466 152495199841752438 333622934476366822)) (.seq (.w4 37511147020029786 333200635839320378 297836945915580542 114352329786591738) (.w4 137856589789332606 330668671029385303 265501901047399814 42432354886811666)))) (.seq (.seq (.seq (.w4 41174006817293482 138143455010825058 75369170717051474 154467272685980614) (.w4 334044665706778250 107033284490365318 200768136916702774 193449585616036682)) (.seq (.w4 323349033280540938 22451849508758726 38355438820200642 333200635839320378) (.w4 154885813162283134 92996880512518982 20626174872591913 41166997391869934))) (.seq (.seq (.w4 74530226071078566 123078861458708542 218502615273770866 115478809423449562) (.w4 101546824546454706 201894036765087830 193308848127681354 323349033280540938)) (.seq (.w4 333622934307808454 155164225661108862 148558587435484230 330671019455653010) (.seq (.w4 213285947645334 35960255821710506 155029007134565218 250165131241393738) (.w4 121952841351896034 201894036744244598 193308848127681354 323349033280540938))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22457810756641990 38496438301561026 329400625143943386 56226144920308947) (.w4 42432354887212410 139123222787982502 258186158715897170 138841142304510246)) (.seq (.w4 85788941949276138 107033370376604258 125753672564542642 200205199847659070) (.w4 154750568817301058 323349033280540938 22451849337971910 38355438820200642))) (.seq (.seq (.w4 333200635839320378 22489503483105406 40465122532592473 150243395776873086) (.w4 154847107888123738 101405734901318522 200342325177426522 323349033280411202)) (.seq (.w4 38496438395408558 329400625143943386 258289711401867350 81841175206760070) (.w4 154882561698767450 207101332482362870 150945176206382854 219199808628524074)))) (.seq (.seq (.seq (.w4 121253010701877886 323349033131117746 333622934354335338 333200635839320378) (.w4 143309941070434430 154884094897758810 131944498571446382 123078861436160834)) (.seq (.w4 114352909526965218 155169770344219774 138275726953746626 200768145506244158) (.w4 148558286788433514 333200635943396498 146549600546001194 230704614214271078))) (.seq (.seq (.w4 55668954598542086 315754225244114970 277887770890149418 50455074749620234) (.w4 155027057451274554 124908809565834966 127020146871832086 31315029638320434)) (.seq (.w4 251155490585251818 80435097473583374 76070938251562346 101404467863817034) (.seq (.w4 200205182668055214 317861778768074306 193590744060072238 152495199841752438) (.w4 331235731353576422 154610299434766510 312406246901359882 82690573777570237)))))) (.seq (.seq (.seq (.seq (.w4 136023721085045750 151795489583601214 99297338660196378 72067625848762) (.w4 251152728921285398 76494512234761046 81982093151242362 107738922048358674)) (.seq (.w4 200205178373083162 317861778768074306 153480134676648238 150247136648697422) (.w4 137859059566317866 333200635947321406 70861327600748691 61292982276005266))) (.seq (.seq (.w4 77198667777385602 201470445534121230 193307662868616806 152495199841752442) (.w4 331235731353576422 151787646913419350 77234410510427390 309415691115634589)) (.seq (.w4 75929573703228026 251154176308084738 200205191200966350 154750568818349634) (.seq (.w4 331230212362409334 88455884475668566 329402196865261226 136173688460216382) (.w4 152495199841748382 305578955016184806 55670951881021902 328833143697900678))))) (.seq (.seq (.seq (.w4 87899042185159166 154750568757134750 137859059564090746 329400625102393122) (.w4 152495199841752446 333200635872617446 318667541433222610 230743306286212254)) (.seq (.w4 238486543950223078 316026032301218254 193448400356974298 219208819477390534) (.w4 153480138917355530 80441342424454734 329402196865261226 333200635872612130))) (.seq (.seq (.w4 99297338867025362 102253063316115386 73858456947214 61298840795942262) (.w4 200205178493669234 317861778768074306 193449577074594094 323349033280540938)) (.seq (.w4 333622934307803262 79032528659748950 74243185090041398 238516458575827162) (.seq (.w4 328983321587026193 138700082875928554 87894987542436474 200486666191964306) (.w4 77239564564371022 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2358,699649460080154296906910389623473536622596),(1972,633902377437077808665955254287),(1966,633902377437055294516914970769),(855,9756472921734923749560850755076243),(2370,927822344926904374),(1960,2843625437055570012533087713331144594242609169),(1557,927822342577971254),(159,165631028569418910684266526),(2219,74356538820622811119689782),(2343,745933179096290874027612490290626279424031),(548,123946862838946013397213145697409034005969570105969458765961783906963217104927)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80435681825851537 276200918014822726 136314310029412550 98452956651294546) (.w4 293932574686644790 309414024662817846 30896253346582682 134901609229255542)) (.seq (.w4 200627395133118638 152495388864484930 154610299434771430 254140961006232842) (.w4 277183584985096741 271698452176503034 24144869777940170 87611579861633138))) (.seq (.seq (.w4 200486666174800474 331231582420935498 288588909594480858 153480139085779070) (.w4 138002975161783886 154885722947886791 143343818421111546 323349033279889094)) (.seq (.w4 333200636111955090 136308464703312170 221036279857647642 10344473975527098) (.w4 41451479132344166 70701643145666 23433884883558090 145037491758637922)))) (.seq (.seq (.seq (.w4 276199676816333878 79027890102537322 112240520044678446 317861774472448326) (.w4 331231582456844590 312373545126531290 148557225916436794 200907448469365906)) (.seq (.w4 305579698202808558 243693530303366278 71285219548140958 50454391771694638) (.w4 134901613789122854 126879108623699866 154885482282294826 139119962898112218))) (.seq (.seq (.w4 127587975913607146 200205191147621742 154750568818349634 331231578174985986) (.w4 333622934478196954 288586955202435158 153480139085779070 277931222959068750)) (.seq (.w4 76212972961205365 201753342224965338 274940731616698075 293934567555531438) (.seq (.w4 30896253346582682 154882660378674038 140530490384650550 317861735817877054) (.w4 193308848176435502 152495199841752442 331235731353576422 333622934478196954)))))) (.seq (.seq (.seq (.seq (.w4 10317992279480406 214558726964183302 153475495987843382 331235546673649230) (.w4 333622934478196954 227538612061411414 34415047009177625 151795249020601302)) (.seq (.w4 112283512699430142 234264174546328109 71058139056146 154750568647432514) (.w4 152495199841752442 219208690622735334 274935005524888694 73540068771962970))) (.seq (.seq (.w4 221450440113587354 112245089923962526 307872655441203046 84381996380790946) (.w4 200205182610770266 193589137845327462 152495199841752442 331235731353576422)) (.seq (.w4 333622934478196954 110553903600048214 120121819355615406 233943461745986862) (.w4 256919929579311002 200486653350057526 323349033286440702 154610299434771602)))) (.seq (.seq (.seq (.w4 120123919723865354 34418615160377198 9227387397019034 30759432896192418) (.w4 143349024148357210 86908042746859450 200205182788372886 193308848127681354)) (.seq (.w4 152495199841752442 331235731353576422 146584783843954906 86911770872554647) (.w4 24137194496926562 207101345373955222 329400625134768366 333622934478196954))) (.seq (.seq (.w4 216218024300449862 10915012990273094 9226442312450054 317861722924712458) (.w4 191373703403742182 23153058737493493 204708928426147858 317861456604501670)) (.seq (.w4 191369344012064126 9218307644916005 203718169629891986 135604996041282878) (.seq (.w4 141662008211609390 137430893987693702 207101547188265802 153480134664066430) (.w4 148558286788433486 333622934476366994 151790116461811798 272681788198069502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 218924827597539798 90004727029501334 318702359659876506 138143811324543946) (.w4 71646535554702 74240268718384346 124203404318413094 200205178275694830)) (.seq (.w4 154747029764249154 153480134664328950 148558286788433486 333200636111955090) (.w4 137859059566317866 146581467959464250 84276103972593370 318703046792776217))) (.seq (.seq (.w4 134901613638919330 127020146761600478 139119962898108722 218924827639353138) (.w4 101968001956651610 76211847551978034 146581467959462234 199923716239204058)) (.seq (.w4 201894054003283514 207242263250932014 152495199841752838 150247321328624614) (.w4 333622934478196954 149506878783033166 98446811639646678 309418049104318258)))) (.seq (.seq (.seq (.w4 81841604785670994 200486661939336766 207383000739288650 151789966369951982) (.w4 137862551208011006 123078659676342791 30753845026785627 309418049104322910)) (.seq (.w4 114351698306599770 251149731017459822 200205178373081434 206819900455720514) (.w4 323349033280540938 333200635943396498 277890377988772138 329574768648588746))) (.seq (.seq (.w4 133638949074442373 31181744033570346 98448890547474362 76213140559957826) (.w4 154750568816642566 154610299434771654 110694641148044554 277889574655696906)) (.seq (.w4 329400624973554350 152495199841752446 30757752318174182 309418049104318258) (.seq (.w4 114351968881806170 126878747849459834 293653058007666994 15552117420005594) (.w4 17522863383052290 288584975390933658 111537837649891522 199923716385611482)))))) (.seq (.seq (.seq (.seq (.w4 317861744408073786 207383013623533870 200907448469230974 329400625134768366) (.w4 333200635943396550 41421539830601814 155022345604367526 251150293778244826)) (.seq (.w4 76070938293374410 143350574451591446 125753672486159234 201894045413086782) (.w4 153480134664327470 331235546673649230 219208819477385390 148549134362021710))) (.seq (.seq (.w4 31640918984303762 126321338391005473 139964388013051882 201894045414397502) (.w4 137862237673428726 274937682350738951 90989816453078198 31737263677448690)) (.seq (.w4 331929368434639002 89300743356485490 81981908467912042 200343966047865106) (.seq (.w4 317861778767812154 207382824645628206 200907448469230974 154610239465001198) (.w4 23436998935782666 31599421175697534 333200636094391138 194718665659354930))))) (.seq (.seq (.seq (.w4 274938274859916842 193589137845325754 323349033280540938 31500121531814014) (.w4 155026559050130133 70993931993666 251150216365417690 91834280018643482)) (.seq (.w4 17665585122183286 258613426419204182 200064453709469342 317861778768074298) (.w4 193590744060334382 152495199841752442 219208819477390310 329400625130439322))) (.seq (.seq (.w4 277925532295696602 155026559050130133 3026395288109634 200907448476046910) (.w4 329400625134768366 59892315098030946 150950733898516522 111539242275242482)) (.seq (.w4 193449585616036682 323349033280540938 148558144934323466 154891774411482258) (.seq (.w4 91975034659054763 78465266611201046 79031772911574298 100981473690848434) (.w4 84118318 0 0 0))))))))
def a2 : List (Nat × Nat) := [(797,9736113745036063554947405048143926),(1359,104497374114065516856821097758825427830574548790550519903215009804),(598,149916210557188325837766829),(2219,9076725906607677317174),(224,77076621721063008225378349),(897,628948198727055037039540445241),(225,510083286231508730789107277878),(223,408384038235523219543729744943842668609550),(1974,41376400000800503485036981530474758159),(792,4861970833496380971811446117904125333665513483),(2346,326281338957579308014141683508538447248711859688620068),(641,8302683769859443133269530975131119635051693632380950043417733508061893321023208603688)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 199923707588840233 152495397460579898 137856955028415462 318701006718439730) (.w4 136877375901999790 90328464515992326 59328700575580729 330245298928943610)) (.seq (.w4 193308848127675490 323349033280540938 329400625130439322 111574370815512794) (.w4 216112543067348521 111505871441565846 20483916687149574 216102415522136506))) (.seq (.seq (.w4 143342070479527642 154750568757789574 200907448469230974 137859059556749550) (.w4 155173133421052570 318701006718439730 126357248647439022 72612903590233)) (.seq (.w4 319695334623874902 251153626569447738 76072299768646438 143345695580817682) (.w4 126319379808322406 318700757522125114 200768145506244158 193449585616033386)))) (.seq (.seq (.seq (.w4 323349033280540938 151795489703530622 31634957632480510 155026559002281113) (.w4 200768141236446078 219208806589867206 34559631726317382 73538196154686078)) (.seq (.w4 126457364480465030 227223391808720350 139129136919676070 100419447199964130) (.w4 155165402412551530 309415205778557206 31033567651107122 200486661939724962))) (.seq (.seq (.w4 193589137737324106 152495199841752442 331235731353576422 154610299434766510) (.w4 312371062529271050 126459626596828034 125897579724212570 75931364722150858)) (.seq (.w4 91552547302082678 300547683164555826 31180837742905814 200205229912690502) (.seq (.w4 206820072255460938 152495199841752838 333622934474662886 31209502553870158) (.w4 22457694954786841 154469265596679578 134900977969466170 258753536795283354)))))) (.seq (.seq (.seq (.seq (.w4 114352896628689462 155165402412550266 81700609590102306 245244516061874926) (.w4 27655850750710066 31177917102097262 200344021885191042 317861778767812154)) (.seq (.w4 153480559879065902 331235546673649230 154610299434766510 35686583979451658) (.w4 322931120034484534 193309260444541770 152495199841752442 333200636111954918))) (.seq (.seq (.w4 312373545126924586 134901595270910266 237214125657236234 317861765883957558) (.w4 207242263244902702 153480134664066822 333200636111951438 312373545126924586)) (.seq (.w4 139122827757162650 323349033205963746 156680126897919594 11194667111356094) (.w4 28217868563056198 145030172901180186 154466886169595142 193589137845330698)))) (.seq (.seq (.seq (.w4 200907448469230966 151795489697894638 149543114261603582 319267597641814330) (.w4 126738371048047562 143345300281298662 120264086065580570 82263873110085114)) (.seq (.w4 124345060693575802 139964396505730498 207242284719216190 149543749853976326) (.w4 245238077918350290 251156229334044046 201897794875100522 319267597642208826))) (.seq (.seq (.w4 152492756096322514 134938176739681254 265507308423420169 41869404985821202) (.w4 73822716106711902 213286176596831 233273475762300046 73826534426480950)) (.seq (.w4 154750568659751218 200907448469230966 219208806589867206 251150293689766042) (.seq (.w4 201897794875100522 72832926932375098 23433872034309338 251150293574689634) (.w4 154747029763722602 200907448469230974 329400625134768366 219208806589867206))))))) (.seq (.seq (.seq (.seq (.seq (.w4 290377588282303150 271699749311812946 218586227218430 41729943089250306) (.w4 193594115713204890 266496481431360890 266350410564440374 212830728427522)) (.seq (.w4 41589205600894978 245097340587151258 193307662868616762 152495199841752442) (.w4 331235731353576422 333622934478196954 329295273871743062 71968671343625))) (.seq (.seq (.w4 154462767414841414 140530490388843330 123786010643994994 318703777127926510) (.w4 35678033622929718 309415742880023498 81701219514650110 200344549904681074)) (.seq (.w4 201894054003283554 206820059326653258 153480134664066822 151789966210831950) (.w4 219208819477390590 31640618423619738 98453769508424673 318703420496486566)))) (.seq (.seq (.seq (.w4 35400084818169882 200622331213317106 323349033280411194 154610299434766510) (.w4 125752816958022922 93805498322456458 139122763307617658 130115710196193346)) (.seq (.w4 120826645002128870 92115007629494810 123782110784982478 140248972446604474) (.w4 207523587898152506 207242087156880974 197774219272460038 775780678703794))) (.seq (.seq (.w4 233273664741376002 218640414840915762 127867672760881010 76070942588341734) (.w4 201471824287174094 201048224728159850 153480134677174018 331235546673649230)) (.seq (.w4 312373545126531290 204958874977636506 71431613515767190 211129918227658) (.seq (.w4 41870684873097218 154883880180586982 125049143422556230 84239051262199918) (.w4 98448735844639754 317861778768729658 207383013618159918 152495199841752438)))))) (.seq (.seq (.seq (.seq (.w4 333200635943396550 312373545126924586 323351863506313362 330671019553820826) (.w4 331936124436285078 41870684833513478 324620742866830498 317863101460455570)) (.seq (.w4 153480134664327470 148558286788433486 333200636111955090 31635314201532502) (.w4 20618585412673793 42010142421755098 318701122603779238 297343852404872574))) (.seq (.seq (.w4 216249702961453189 255378023272749366 114352999712492046 251149739607394422) (.w4 72701042545465678 199918291591169606 206823439509820986 154604716016080254)) (.seq (.w4 297308667980096778 219208170932601730 148558527474897114 152495199841756306) (.w4 332185564450595814 256076234618641590 76071105800118874 35681559794885766)))) (.seq (.seq (.seq (.w4 41307726420968394 324611019044095142 149534545619788034 317861735817877054) (.w4 200907448469360942 329400625134768366 154610299434771654 31640283391927562)) (.seq (.w4 112239197163950105 76214063796653398 81700609557465202 143341215929925774) (.w4 258613525380931114 256074864524073786 200486661939730830 153480138923123530))) (.seq (.seq (.w4 148558286788433486 333200636111955090 333622934281853014 218927013857627255) (.w4 319689016665119834 90567694167646934 76072102187698982 112241933093244354)) (.seq (.w4 140530597667606838 201612565993424034 200768145506244146 323349033286047338) (.seq (.w4 151789966377297042 31605099019838718 329223595984355482 124210589570240342) (.w4 91833532652653350 88603420907080238 200344008731466554 203920954))))))))
def a3 : List (Nat × Nat) := [(1535,46952680464194663967893897315046272370245462245380),(2219,927822342577922102),(958,163818783538120191065571386),(2263,2832367523762670869122707031909514111413927968),(1741,143687352704547248249520421778761632938181832913313824),(2339,1228113293361462509177225576502),(2084,631411685950915662545150197813),(666,23295503717295312792594719235638274845558407299112),(2112,143687352704547246088794759403034912597138932672831520),(224,7600887319665683578934),(797,1277616387011403619778383233072),(1555,812263842958133577798576363097751682363283552994808718189148588351535)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 207383022207834189 323349033280540938 333200636110246014 218953312039670058) (.w4 324648905037259101 216249702961453189 255378023272749366 124204606686700554)) (.seq (.w4 120967571426708658 331933612073491426 22589683341133842 199924283134902274) (.w4 154750568818349626 153480134664328950 148558286788433486 333622934307808402))) (.seq (.seq (.w4 155134578464462934 319695055435275062 100278224495909978 121247663459469798) (.w4 200205178373082470 153480542650046026 148558286788433486 151789966377297042)) (.seq (.w4 31605099019838718 76212417925453902 117308508631933654 74241277961638194) (.w4 152495199885792830 106436152013956070 250168863568891510 155025768804322378)))) (.seq (.seq (.seq (.w4 34270675812028610 41870663397478230 154745114330988546 200907448469230974) (.w4 150247377325986030 312373545126924586 218926889111978882 333200636110246014)) (.seq (.w4 34278535709366231 69354524344782678 17805102807450173 221235927515722) (.w4 41729943089250306 23438695424009034 129136615273505634 313782809629757466))) (.seq (.seq (.w4 138134890678780922 93241646436647358 76211667206736854 251149739606877142) (.w4 137577575985780694 200205182668047234 153478953556055626 148558286788433486)) (.seq (.w4 333200636111955090 41835183998441558 73818073457428502 69321792356683662) (.seq (.w4 153480134628156234 331235546673649230 148549134362024022 154882651888231570) (.w4 151786461514763110 281162902268880126 92820065213680217 201894036823022562)))))) (.seq (.seq (.seq (.seq (.w4 73818072228007734 110690036883457190 92820619388986586 193449585616035638) (.w4 323349033280540938 23442324695229638 150945172078268542 149536714700424142)) (.seq (.w4 318710210857075694 41279848871035778 155163083127981222 251150293778244826) (.w4 75930205102869874 154890185231240154 35962991821917030 154747029763720174))) (.seq (.seq (.w4 200907448469230974 150247377325986030 312373545126924586 148558144934314882) (.w4 281168485838300306 20619852680732201 70375495768214 281124406486566058)) (.seq (.w4 154750568927134362 200907448469230974 329400625134768366 219208806589867206) (.w4 258612343143637678 220895302796513210 193594115602845386 323349033280540938)))) (.seq (.seq (.seq (.w4 333622934474657918 238170225107474518 16544860437419546 102531634698330702) (.w4 236232605352792218 193588686640194238 200907448469230966 333200635943396550)) (.seq (.w4 228206801879246090 227930648267658734 124207523191918718 139126671721039990) (.w4 200205238617182446 245242282782661847 103234081011731998 201894075435650550))) (.seq (.seq (.w4 152495397460317778 333622934307808230 277611053524681602 75371666109304698) (.w4 148552299703898010 333200635943396498 281129822712041770 125048949999078858)) (.seq (.w4 251149730975256098 201897794875101042 140533122118686266 206818474551089278) (.seq (.w4 18656296714965290 124210533863464490 251149739565452730 148555108679749490) (.w4 153480138959168658 323349033237550670 277576253620164202 155028702266330826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194852858846585890 18654458276681118 8657432362819114 71424483700180542) (.w4 22589683597645974 211121265508374 42292910223065090 317856890947306666)) (.seq (.w4 153480134664327470 148558286788433486 151789966377297042 219208819477390590) (.w4 123363432007180974 135750551477000930 329259118634404066 76211804591820234))) (.seq (.seq (.w4 200066004346146158 207101547232171578 154604784742502666 141656476327027978) (.w4 127157044659421870 329400625143943386 239891654487024614 255794811324534670)) (.seq (.w4 230743585455147630 135741954180062026 141658971628181062 204851705766937262) (.w4 154742593005622774 153480139075032442 80857400158522794 124062417522202690)))) (.seq (.seq (.seq (.w4 114352020429805134 329263933282913754 207523755524952362 323351863560573166) (.w4 151786104922640558 137440209888290046 293512637263482398 302941624852613762)) (.seq (.w4 92115471434580586 114352458506766546 84235172910532722 207523553537627702) (.w4 219208819477387014 24140802265521974 127157044659423738 329400625143943386))) (.seq (.seq (.w4 206251478556414126 197812791461353198 154742593182699378 153480139075032442) (.w4 21226044198950478 73824455719983621 197812791228043578 317857341947583866)) (.seq (.w4 200907448469229870 103235674524291310 151789261716265786 323354432005678334) (.seq (.w4 329259599722382210 328132321076085339 80856111654969762 114357681231169650) (.w4 258750586212257222 75367199277911466 318419836711276442 122090417540891814)))))) (.seq (.seq (.seq (.seq (.w4 89865260883321998 141659766106164086 127160514787082914 200909097742964278) (.w4 148558286788433670 151789966377297042 219208819477390590 127200084327735982)) (.seq (.w4 247628660989956121 120827104575953890 323349033281459770 127160536549757146) (.w4 154608710299880854 35540640930440458 274230125025104026 141659766319550442))) (.seq (.seq (.w4 124067120642722542 277612252846688530 200907448482076426 329400625134768366) (.w4 140527346482881734 151786508764515734 154608710273934590 255377262103864586)) (.seq (.w4 110692356105243470 149534623047683834 154885443584461670 155030815390238814) (.seq (.w4 329402201272812570 31605734612209838 149506870020611894 31600151108722834) (.w4 121112272298413598 124063353950898298 328977257093210278 35540822306525210))))) (.seq (.seq (.seq (.w4 200205199693120502 323349033281459786 154610299434766510 110729099728332042) (.w4 274930711646905569 317861727173418166 200907448469360942 312373545124696302)) (.seq (.w4 323353332584088226 329400625143943386 110694598089707498 230707306991911810) (.w4 36103591921393322 124063860638028086 207523531949410538 329405959325030142))) (.seq (.seq (.w4 98871966382887130 281133314353728586 41877874647141451 139129136919675034) (.w4 110692356133821410 200208030273176226 193449585616033386 323349033280540938)) (.seq (.w4 151795489703530622 293412011732837630 102672114513154201 73819056907030838) (.seq (.w4 31605734612209838 293372029796556598 41306455018736487 333200636111952006) (.w4 312410992926988374 34129929826013493 204181658 0))))))))
def a4 : List (Nat × Nat) := [(2306,4888640131173639070851193497731149),(797,2821324691525056993197040558238894133095178268),(492,8965456456500026136535377906212909),(111,1177086793355651039959406669029662004143349602593576124448),(224,927842688173719606),(659,8633981545690227368083),(1997,927836091103952950),(1569,155356339694291635979862064),(876,18300318671531845165232),(903,927822342577946678),(2084,1148531164542779446),(729,19997198398247154597942),(2219,7600720657887537840176),(1557,1341989268906669441483461369917)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 23721750863747157 148558286742037166 333200635943396498 102707062892069762) (.w4 145033355704211869 34129925682827458 103233690184522098 23718589900852062)) (.seq (.w4 201612557493011118 323349033286047338 151789966375587966 293371175009068286) (.w4 126033528305813698 214100785832855666 141656656694673434 98448890415356730))) (.seq (.seq (.w4 73816978285334834 220897020653670298 102670319300578846 31604145606168890) (.w4 333200636114178346 193594115602845870 323349033280540938 150282561703710846)) (.seq (.w4 150945382305965229 155026906857931762 73540051536251794 41730097712795626) (.w4 41869555566453158 271693723420000410 141660174288099326 193589137845327418)))) (.seq (.seq (.seq (.w4 152495199841752442 37932977520583654 137862422353350830 105627460128508819) (.w4 149536792142480330 152495199841751342 138419522731451366 329400624973546550)) (.seq (.w4 328519693882691406 150945382297438542 137149728260163710 137573950955135286) (.w4 16684103383190446 57633275226685918 1196743260832934 206823439509821026))) (.seq (.seq (.w4 193449585665054466 323349033280540938 137853527466648774 329400624848375602) (.w4 104220257048400046 74243738903056282 104256029769142582 216251442471830133)) (.seq (.w4 22590091516647422 104220835866190666 71646779213874 193589137693808638) (.seq (.w4 152495199841752442 37932977520583654 150247321328615874 272542185728415743) (.w4 141655892030593742 135750114590003270 317861727227680310 153480138972010238)))))) (.seq (.seq (.seq (.seq (.w4 148558286788433486 120269891724354706 76357038909622522 124344987679263922) (.w4 250164912198979034 251155473390439998 121530663166220354 78746045783280998)) (.seq (.w4 201894036824462902 323349033286047310 150238426441912138 112136878383763582) (.w4 81560593875143589 128286250496003918 251155473385983402 120686238236085362))) (.seq (.seq (.w4 200205229833128046 323349033286047338 140389868874698570 318702364116814963) (.w4 34411409070428354 87330285276695462 137721500185070706 112136800896487598)) (.seq (.w4 35536484491133225 87048780235214918 200907448469099902 143351240396574958) (.w4 251149838511671739 75930372603578486 194572251375410802 332219132699672718)))) (.seq (.seq (.seq (.w4 241438582346948230 301954581365330214 317861778767548722 193590739765367086) (.w4 323349033280540938 5424988351434570 155026631958397118 41870676525777946)) (.seq (.w4 150238426441912142 6730323581276286 4997613252053093 258613525324562510) (.w4 193594115602845462 117313055668146074 119419369033604715 78885812613749854))) (.seq (.seq (.w4 150950682520914034 273949947079492602 207523527767298342 323349033286440702) (.w4 254492208800670866 124203678953970630 137151751227378646 137573950955129618)) (.seq (.w4 136592443461929902 154609547689787866 200768136916178494 136873111038403402) (.seq (.w4 17100079430173122 47081420889982566 41729792732499850 138416597832503118) (.w4 216106697604532330 148558527304500278 152495199841756306 277009773161292774))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2885387206722066 16826421484783346 35818775484242450 87330263801860166) (.w4 75510376340462286 139964868967861166 140527509696086206 41871715907863714)) (.seq (.w4 200058505067823590 193449585616036682 323349033280540938 137853527466648774) (.w4 329400624848375602 216144192794726574 227931326872756945 28922870573635054))) (.seq (.seq (.w4 15839562362323586 153480134664327470 37938620941145678 137862422353350830) (.w4 277325873082963967 154750568855178562 152495199841752442 150238426621486054)) (.seq (.w4 140531096156180606 144997450628534582 235809241840813042 317861744365869890) (.w4 200907448469229870 329400625134768366 36948321730629926 145030263211072047)))) (.seq (.seq (.seq (.w4 213717321395014742 141659869225877582 235813029836693194 200627394980942134) (.w4 1910064485045810 197527283309937382 22595322772395738 271694290394088650)) (.seq (.w4 118715737478338710 120966197045692614 37938882921700322 193453730253705390) (.w4 154746999655437694 200205238617182446 35827415885779238 154607576520265754))) (.seq (.seq (.w4 277327475025842246 197535173337094334 120129146701159978 251149739565452746) (.w4 150238426622136178 193590318972080254 152493791136649482 86946693210514406)) (.seq (.w4 155023432229789017 235812394245097894 271694290377446986 37938883088160918) (.seq (.w4 153480138959163566 154750736276067918 235845560144826494 136307867495629437) (.w4 317864424539195815 324615734097716198 25967920019210686 153478953554485138)))))) (.seq (.seq (.seq (.seq (.w4 138425428145018446 329400624973546550 6724460945283898 86910134329350269) (.w4 58342283851796674 221458729378841826 251149739565458250 146584203901079410)) (.seq (.w4 235810375774445258 22595322772396962 197532029324559158 148553003871970522) (.w4 153480138959168658 43140762639472206 253543302317974502 227086669891574582))) (.seq (.seq (.w4 138425428195610938 317862375834583570 120966197081345482 37938882921700322) (.w4 193453730253705390 154746999655437694 200205238617182446 150948337297430655)) (.seq (.w4 220608665364142870 154466589785657654 18649059386136118 248903948546285098) (.seq (.w4 28922243411547870 43142068380045134 251149739565452630 200205238625177458) (.w4 150238426571280454 193453730253710534 152495199841752446 268850984566334438))))) (.seq (.seq (.seq (.w4 324611225494299114 244391930720747526 154883905928503938 149536753307815914) (.w4 331231578168296162 139125602389921630 195282965482905130 227930648307898070)) (.seq (.w4 228210044315566722 150238426622137838 193590318972080254 154745522230857994) (.w4 195315645983950026 56232175184184865 138416580409884690 247385561628350170))) (.seq (.seq (.w4 155025734419684521 247348401449537850 146585290521645250 76212603468979914) (.w4 139125963172679022 200059029079532762 201894054003021382 153480134664327470)) (.seq (.w4 331235546673649230 329400624973546550 76072397482856270 150950682520919150) (.seq (.w4 141656845464175598 154604857613683598 154743134112254046 245239727243333898) (.w4 75787303136729086 235841973684735898 0 0))))))))
def a5 : List (Nat × Nat) := [(1067,113259563302966),(1715,77078356066357082642300943),(334,287367761079469165022987784926206003872587584794525713),(1946,5192923324204199822154819016220768),(848,348491518001366340162459381209655457357885),(1535,62266505667532705570881577),(1970,5731528376976623985399479758004190148510867460),(47,270899377942314436902083559018902665543895425090928680),(1757,2596388615932012846012178813550624),(662,155354568712284967688216624),(1675,47135725032510446468840447641282714053472286007328)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 41870663578223777 331229885851566082 148553003871965022 76072397615637650) (.w4 122381285702700466 35822115858386770 152495028196942966 87332036655031270)) (.seq (.w4 141656845543605234 301957007921712014 154745603888582954 245239727243333898) (.w4 75787303136729086 41729792870649754 93238588221883542 37932977520578382))) (.seq (.seq (.w4 154469445979279534 76072397615634990 122381285702700478 104079936074490722) (.w4 74100540473413938 207383009264474670 323350974647046382 41729792870649754)) (.seq (.w4 93238588221883542 37932977520578382 235850898620747950 301956999401906541) (.w4 149536293746315570 150942002117419874 36947879362501166 41870676281986902)))) (.seq (.seq (.seq (.w4 216109897436954626 323349033279885134 150238426441917638 301079268266938494) (.w4 318704605897361878 200203292727772106 301075518754853102 235844580668017698)) (.seq (.w4 82129380465118773 143345858789576158 235806140656059222 200486661939728538) (.w4 153480559878803758 331235546673649230 148553003871965022 248868120924071058))) (.seq (.seq (.w4 197532020818777822 22589249536992474 25967340098355202 154743714138882882) (.w4 200907448469230974 138425428304138478 329400624973546550 227934491084953598)) (.seq (.w4 41869404954232010 154460310675850390 140530477499486514 153480134664327470) (.seq (.w4 331235546673649230 148553003871965022 205978884745307282 331935394484918614) (.w4 323345068865553610 141662420433406703 273952889181374890 73819112741867814)))))) (.seq (.seq (.seq (.seq (.w4 234684187811979842 138134890677076946 41871161857082530 70534114902502) (.w4 245235556670704366 317860335748450906 153480134664327470 331235546673649230)) (.seq (.w4 148553003871965022 87331933611730066 145034695731905850 140528643493405062) (.w4 41729925998904274 154741033841920106 323349033280540938 150238426441917638))) (.seq (.seq (.w4 296749274438897790 91556872277887083 248896565315437454 58202435547368806) (.w4 192888392372655838 271697893845441718 227926215724696078 98453215480714734)) (.seq (.w4 43137820753991830 75787139647865654 154750568818349626 193449585665054474) (.w4 323349033280540938 150238426441917638 296751589426270334 139123295983274091)))) (.seq (.seq (.seq (.w4 128008410146347078 82122645956398442 154891048536967442 29344683431104666) (.w4 200348870682936146 207242112920524346 37938620941145862 216112465878913198)) (.seq (.w4 59884336231522547 88604378896859138 251154043273678706 76353774746405430) (.w4 309413861454055538 29770353350613818 199923716122542914 317861778767812154))) (.seq (.seq (.w4 193590744060334382 152495199841752442 150238426441262054 34557648620294270) (.w4 6656824849273142 271694204484916594 98446437956786346 33708409034184854)) (.seq (.w4 228629323330027522 150950012344009686 193449585616036682 323349033280540938) (.seq (.w4 150238426441917638 305726066398924926 91134797365316058 205976910086085978) (.w4 98452829016621506 22589163624400074 323354079866983994 112242881303385582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 305755026016247958 91134797319840610 207523553537628986 296751589312632402) (.w4 89160890468469718 261986517578615338 251149748190906894 137717793787416814)) (.seq (.w4 200205178493276334 88771298353418070 154464111773028281 16961167583019034) (.w4 124908689412395314 124206960536658814 143344192166758518 200345932930687578))) (.seq (.seq (.w4 36948321728397798 41309160823918386 227924364577932450 121248835963395350) (.w4 89159992935518026 201895591527254126 216111469436671546 200907448469362042)) (.seq (.w4 152495401749518086 37932977356219366 329400624963200198 258615272241336494) (.w4 193594115602845626 323349033280540938 332256134147149950 82552722544595237)))) (.seq (.seq (.seq (.w4 332218656027382058 149542654529048602 140531113111918302 41729925998904346) (.w4 70534139414294 309419363364313422 81560095448959502 75931364706422218)) (.seq (.w4 120967554288781430 200627403666037730 201894045413086770 207382824645628206) (.w4 200907448469230974 137721740862361838 148553003871965022 296749205613913234))) (.seq (.seq (.w4 145031066368645455 154885473634422238 301957016611654978 256076578153105506) (.w4 127447238324856034 328976200536493510 207383013617636926 5427449368745982)) (.seq (.w4 41729792870649754 331929368472519830 153480138959165774 154750736276067918) (.seq (.w4 150238426441917638 127410427407175806 313778097999777398 200768141169069534) (.w4 323349033286571778 154469415920110915 155166725261697414 35822254324255862)))))) (.seq (.seq (.seq (.seq (.w4 216110228359422210 155026632076894450 41870663397475354 193450633753067522) (.w4 152495199841752446 138425428147119078 329400624973546550 155170960173210735)) (.seq (.w4 323349033162187142 73853124587753370 106331126040563309 145039724997315846) (.w4 149534661594915682 137999702323432770 128571179723984726 36948321838238170))) (.seq (.seq (.w4 71646535419042 193590318877582554 323349033280540938 37932977520578862) (.w4 296755046706516142 149534661858593243 155167799044543918 154461659135543390)) (.seq (.w4 155030158344784346 41310668377100186 331929368472519842 193449585616034126) (.seq (.w4 323349033280540938 150238426441917638 296751589426270334 154603161189652815) (.w4 59890946264465502 318700667337376766 331933534634311682 139123738230594166))))) (.seq (.seq (.seq (.w4 91979613307739414 76353774755711498 309413861454055538 143345695521050930) (.w4 29907611803910998 200346409872464206 201894045413086770 193590744060334382)) (.seq (.w4 152495199841752442 37932956045747174 216147650251002030 322923080005783845) (.w4 309419913131134954 124203335385025970 76211680057691622 91693276215314546))) (.seq (.seq (.w4 88598494608558618 200205191199532042 317861778768074306 207383009329221934) (.w4 200907448469230966 150238426621481198 318700783406485314 216103137299989146)) (.seq (.w4 91031838587949182 90426643273419293 197774159237682738 775780678703794) (.seq (.w4 239466114229010434 219454784663652146 201611178798815302 207383013623535210) (.w4 127054970539413742 0 0 0))))))))
def a6 : List (Nat × Nat) := [(1675,633901773564441292614170648738),(699,46952680464192503688392538177865509639374565064708),(2360,82214556454461467510775833),(848,5192923318461322545636559679324238),(1535,927822342577987632),(646,623984046268758863428664696892),(652,91389130684857960525525131146422190120),(2294,11419330891918563766460351452004460126145945534489),(902,10223577405791960299259314955730999)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204952844817469613 71432407924284078 70375187350730 41870684873102830) (.w4 74522478139614170 309418607450066458 81983416047832626 149534476963743866)) (.seq (.w4 201471832948148762 207522149192504938 193449577075119698 331230332628439306) (.w4 137434742291894090 148555013903424314 91026701801432210 68053909500401345))) (.seq (.seq (.w4 775372659957142 42011439501737990 74522478133839014 138421219236193098) (.w4 111120693253544423 194715050631565014 274651366810129882 56228949505151274)) (.seq (.w4 146579535329428882 244115429398085830 492626328879134 8661688643421362) (.w4 43146148425957394 317860348501106070 193304222303979502 137857023628218634)))) (.seq (.seq (.seq (.w4 137712910108525366 104783434644653110 148555013903424314 133668206562976914) (.w4 305058489741807641 26669988315729774 25970539950575318 50182567564345542)) (.seq (.w4 229056556765092590 1062980974353742 207527127011761706 137434360184509822) (.w4 23442517787086778 233277113658052586 150238426457378638 152495199841756358))) (.seq (.seq (.w4 216103137299992878 90996654215860350 47218743777624706 11050072570789890) (.w4 492626345525254 633582883505330 204848195718972598 6264371150264602)) (.seq (.w4 114351676956545050 140528669433860390 43136377343903082 42432354886811666) (.seq (.w4 193590524862727338 141653023055482690 143341847298769582 137859488896584610) (.w4 331230263757181238 154745522230857994 148555013903424314 8693316903445650)))))) (.seq (.seq (.seq (.seq (.w4 8233175477715161 774062629782894 11329717862727694 204849657289185562) (.w4 308954322726757194 70375226802410 302903576804131130 226098913389778590)) (.seq (.w4 50876952120459554 79453164931973298 258750586174376186 8656624827566162) (.w4 233277113658052586 207522149082928694 200907448469099902 37932977520578798))) (.seq (.seq (.w4 24281934890864814 23442517787086778 148555013903424314 137857101051667602) (.w4 18375576485333530 316308379350665126 271700015736755950 265503451726419446)) (.seq (.w4 26107686737086022 42010142421746306 139121281463157926 149536757808173362) (.w4 200201854010202598 193589137845327434 200907448469230966 138419522731446510)))) (.seq (.seq (.seq (.w4 24281934902789174 23721750790218594 323354432005675006 301396453527228726) (.w4 324613720645111182 35678055096455194 200203808176672598 137434811163152650)) (.seq (.w4 24140802160136490 23721750790218594 323354432005675006 92535948853676571) (.w4 301396970000945178 153480340944783830 141656476207224398 323345103426749102))) (.seq (.seq (.w4 24281934847610262 148555013903164258 222691089825080466 80299983379697426) (.w4 145032303251622082 149534622940204794 323349033279758710 318700779099459394)) (.seq (.w4 329400625034887834 318564030710778394 297453245171306810 123926340200107442) (.seq (.w4 75930793510506234 200201484587960434 207099936727438954 331230332628439306) (.w4 141656476205122614 323345103426749102 24281934847610262 148555013903164258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 318564030663206034 297453245171306810 124630027641884082 76493743463927546) (.w4 302939894038857842 201894036823022538 153480551239983946 37938861459314254)) (.seq (.w4 24140802265518254 122381113834412858 318700783406483994 329400625034887834) (.w4 149537689733340107 155172712672596262 193449577026102090 37938861504401674))) (.seq (.seq (.w4 23721750791000362 23442517890244982 90996838731028478 152492756096323442) (.w4 30053563542873062 94232936588087470 123078848542481510 133247462789549770)) (.seq (.w4 9499782622157161 143351124157333682 139685154924987146 136588513584028482) (.w4 208651321862332162 118434438411259442 92115449967346402 114353772762171514)))) (.seq (.seq (.seq (.w4 258753068674387406 134620134348366086 137997353031635258 121671675643238466) (.w4 199923754861923526 154750568818349626 207242263250540298 193449577062274822)) (.seq (.w4 331230332628439306 137434742291894090 122381113834412858 301390072338778650) (.w4 318707681051611162 216103150088422042 315576273244590206 154466323528093554))) (.seq (.seq (.w4 302241145819173178 123500932289465778 250303944553728558 245237850269491574) (.w4 23718984941380450 137430898283315866 200205178221828094 206820072211555146)) (.seq (.w4 153480134664066822 148558286788433486 150241471753299090 332390875863876663) (.seq (.w4 62980028249212785 61011700817927570 317860352688858290 153480134664065326) (.w4 150247321328621134 301953439061971162 330567043603960114 197808462073497457)))))) (.seq (.seq (.seq (.seq (.w4 56516231544899458 55943153769185290 50596800005342778 317865743138361370) (.w4 148554322571890990 138982902181602450 153475388847097138 152493795525727822)) (.seq (.w4 63025297272546278 141660101258452661 146580724870352922 62984245881146510) (.w4 193589137845327418 329400625020735754 37933385373918406 323349033237684614))) (.seq (.seq (.w4 214422065537648383 200625509492655182 150247321328621130 76212603417465050) (.w4 152493314442071406 214454857660441574 302946856193957017 214423689021301774)) (.seq (.w4 130396880112786170 120967554246838382 200060261824535522 201049663434069598) (.w4 80293144537272174 332356296816266398 91274392407182790 154883068499795774)))) (.seq (.seq (.seq (.w4 136870207545084826 90150356458608390 199927654719622986 323349033286702650) (.w4 151787874721932286 58908750362149942 133494243214296166 104502311759972094)) (.seq (.w4 136870207545085774 200907448482207498 324473077876330622 137714383526234386) (.w4 200205178493276334 151789167514423594 90187413493056566 43844510274624845))) (.seq (.seq (.w4 50596486723994850 145034119992772142 98596521512075266 214423688986431254) (.w4 154750568816641674 331231582456845694 324190232577902786 154600863437361418)) (.seq (.w4 15837621152589030 245235995036422270 81708014338509314 44020234396045530) (.seq (.w4 28788519417223693 203864464771580730 289434846252433414 193449585773060938) (.w4 16651041700122442 24001954674181862 16819193081399015 6671))))))))
def a7 : List (Nat × Nat) := [(902,1247995288792963903718178095182),(306,705656652879083295196789809172),(2152,8113949302486955805532841160294416),(269,113259563302977),(2361,18300309664330241548461),(1523,76473413455603020409192511),(640,164423246447927507129884750),(312,164423246447927505653162062),(2056,3070782881769652038187542732726917432261196339967487200234767285289720893371252215837064832425996),(441,1814604937990117432051999426567879266932199543784205467655),(1667,1814693236072926894454053566029322866914892810122604814340)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 206110367595045789 271700591354773770 50605059445163750 17100736610895638) (.w4 135600817001136570 324760999297093658 331791633253862130 193589137845327414)) (.seq (.w4 137153314832979322 153475388847097138 154600863392273998 30198243761521090) (.w4 37124097732451130 258613473532779293 133497253810480354 39478074653479226))) (.seq (.seq (.w4 30189533464039258 154602882113274538 113649308162794726 200201484589402386) (.w4 153480138923123530 148558286788433486 140249492332160146 90178703298726934)) (.seq (.w4 225532699145077029 29064518294509294 219397876555478 211318921712048714) (.w4 70701655991330 61011958455408038 331649435494589642 46805340565999642)))) (.seq (.seq (.seq (.w4 193308848127681354 331231810053019002 324193045848067914 148552535721313334) (.w4 251150293685183634 152491819630398826 195033084267406310 112807494363323129)) (.seq (.w4 202314612955482530 297031204496024814 324756180652597822 201048224620025438) (.w4 329400625020735754 140254800732693702 125189588715375638 122234754337410674))) (.seq (.seq (.w4 90144682833943522 258749362108569194 37933385325940470 202351433774993646) (.w4 297030384346272057 104502311941639786 201473198823246366 207382824645629542)) (.seq (.w4 83390284138352494 134898065973251558 251149778278748286 201890678043118954) (.seq (.w4 261985345284016698 134764041504098830 150241471586175734 46942062143677586) (.w4 37938646757347258 323349033280540938 923184120373499 258614199403619554)))))) (.seq (.seq (.seq (.seq (.w4 82270964179210170 134759158260763826 317861727223091498 200907448469360942) (.w4 151795489697894638 76072729218319414 150247321328617986 29488148229428647)) (.seq (.w4 150241381527126878 137853527479094294 135741970294085030 271700024409260554) (.w4 236799090072160638 91835448185391226 55669160928155510 235387922482791082))) (.seq (.seq (.w4 61011958517144978 145040102887723322 46805340355372046 194995997313405226) (.w4 134904546993835890 200624040647921002 317861778767812154 193590744060334382)) (.seq (.w4 200907448469230966 329400625134768366 151789966197073094 90178703459290990) (.w4 154885482259353753 127869910246294346 151789966145162754 119381505559954486)))) (.seq (.seq (.seq (.w4 273250275530973574 305756516437662902 261990108192771954 90426643114957794) (.w4 30471996361476590 201894036822888270 201049835188986698 200907448469362438)) (.seq (.w4 150241471753294062 318700761822990554 245245125968464386 301955924500784102) (.w4 258613473789546394 139128338187619342 251154043273677566 89441433451956786))) (.seq (.seq (.w4 201894036822887794 201049835188986698 200907448469362438 150241471753294062) (.w4 318700761822990554 245245125968464386 214422004448338918 331796520803181254)) (.seq (.w4 154750568816775098 46799473646703998 200907448324400126 318700762088804590) (.seq (.w4 331833865679079938 215827232724031929 193592706669937142 23574957431787374) (.w4 7810932758717127 313217501784512674 136590459104993670 137574208732340230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154750568817301054 152495199841752442 324193436857213926 90152087266985014) (.w4 8066025124335742 203583547929198594 23583397282911906 305190762016710327)) (.seq (.w4 300545514120744818 17666723068713118 276627825088462934 47930329946327806) (.w4 193589137845327418 46797038400247162 23579660508275710 329400624917586786))) (.seq (.seq (.w4 309420170823932730 323349033280017986 37933385310348294 30478004979043118) (.w4 333908154492559711 330669495896047618 193589137845321814 46797038400247162)) (.seq (.w4 23579660508275710 149534640123087178 200345933142892550 30472739354387462) (.w4 219489130514547186 134480994655997462 201610354326704434 323349033286045186)))) (.seq (.seq (.seq (.w4 106755546188025674 151791508216547450 329400625020470326 22983859364766562) (.w4 204709413770430246 25974529980569250 295482963190546930 134478542240944022)) (.seq (.w4 288446046066905394 126175060590535258 76352589345000410 201612574731476566) (.w4 154747029764249154 193590744060073718 323349033280540938 37933385373912906))) (.seq (.seq (.w4 148551170182415006 305162398907573394 3035947269432594 313219572003307958) (.w4 83530111220655318 149535907146965382 103522496664637746 273244623320320922)) (.seq (.w4 199923707733148514 201049835188986698 331231582457108230 324190232558768346) (.seq (.w4 152495199841748022 90152087266993126 265467018651177086 98453945695274374) (.w4 63826403031842822 193308848127681354 46797038221727098 15833686882329598)))))) (.seq (.seq (.seq (.seq (.w4 150247321328616290 153476982274850902 273286885843342926 265472851191208089) (.w4 71887106807758 15129892050117090 221595902123643034 154750568758713942)) (.seq (.w4 139545852006700414 37938646612510370 150238198694478494 152495199841747030) (.w4 90152087261488102 265472632173432958 20059337684879382 149537272916024290))) (.seq (.seq (.w4 109011155608995958 138698313092239386 154750568818349626 30470385691599870) (.w4 152495199841747030 90152087261488102 134481213812969598 91445340693926194)) (.seq (.w4 138134306640957593 91418312631321146 154750568774569710 324190232558768346) (.w4 3026785882014774 323349033280540938 148551170182414838 221562535699489938)))) (.seq (.seq (.seq (.w4 148554962369977942 318701865734186130 37938646612511234 323349033280540938) (.w4 103797541067785058 151790107927972878 15136445188637750 219765232485860166)) (.seq (.w4 156717964299665894 317856336885913550 153480134664327470 148558286788433486) (.w4 90152087384958098 135603604667925347 146578706286840226 49751245502225958))) (.seq (.seq (.w4 221458493322495074 70998000993866 204850572084051974 317861727231088314) (.w4 153480134664065326 324198672255882830 151786311195627254 318700753325196342)) (.seq (.w4 329400624848374274 250168549065461934 75930205102869874 200630307033385946) (.seq (.w4 250202231241250362 17101363911655901 155164290036727810 305330442836450246) (.w4 154744512865698630 200907448469230974 119455146168226030 0))))))))
def a8 : List (Nat × Nat) := [(640,1139523967033434190),(2225,1427402880242588856333035869811410833819041798),(1574,911184621901096549416385765417),(216,1139523965288325198),(1666,76472158811255692564135943),(1777,77078356138411930989060243),(848,104090266765632869001849784743623968028207235563918044301638311974)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154601288563232985 318700753325196130 329400624848374274 59327922042933422) (.w4 206110144293049758 317862775029177898 73680252139152582 20477826429559806)) (.seq (.w4 23293263447785474 119416684518908770 329400624973545922 200907448469362042) (.w4 231764181566820590 100805209365743413 103655666584848510 67203613259539462))) (.seq (.seq (.w4 15133843461442574 65093143722004266 73678074552975362 154746995404112998) (.w4 153480134664066430 151795249020606030 23296334293050366 148548902226830178)) (.seq (.w4 119416684565308562 76493901260099758 324473442723111806 151791508148654058) (.w4 325462310642091062 273669988375660182 16826421484781654 324198912928061962)))) (.seq (.seq (.seq (.w4 55662301578202930 150942139616264194 154602379518221254 23293211957855074) (.w4 119416684518908770 329400624973545922 200907448469362042 234578931333927150)) (.seq (.w4 79454041227470069 114352694729967786 332214988146285754 5425550991887154) (.w4 98450436507372558 250165491940139494 119416684503568698 200205182503158210))) (.seq (.seq (.w4 153480134664327470 148558286788433486 318704627386492050 30474384376007170) (.w4 305720654468681946 261989201947331038 114351943121177102 119423242942357086)) (.seq (.w4 90143291295993590 201049835231319602 329405959325030150 37933385373912906) (.seq (.w4 90572568923113987 92153980277819962 329968617178468545 135041865796624150) (.w4 121253242749390562 100701501967371442 200342840563796090 154747029764249146)))))) (.seq (.seq (.seq (.seq (.w4 200907448482207498 137721684864995566 90147092499992750 245236231094209406) (.w4 66641371075814374 211324762799801954 57633949315565078 271841229774325294)) (.seq (.w4 193453545727792830 74663052243177326 216779213264323890 264525998526236442) (.w4 23581825281884246 50460288893264714 271871071276566170 287881335012920109))) (.seq (.seq (.w4 103516621116738282 329967337322351487 207522148992885602 152495199841752838) (.w4 137721740867997822 37938646710292654 323351863560835382 71426459394018175)) (.seq (.w4 47928890884294518 29629117651289906 237217325272600318 126175060529325062) (.w4 76353577170046446 201471824257157690 137717767909742186 103516986135089326)))) (.seq (.seq (.seq (.w4 155030639296711426 148558527466506754 200909093404484754 37933385378107630) (.w4 66888518520216378 57915536152928958 71848667501756422 74381740472862682)) (.seq (.w4 104360036762194226 271835569099706190 193450006522824358 151795489703530622) (.w4 153476982122415514 37938646710949454 103516986389240634 66922104080997935))) (.seq (.seq (.w4 57774798457740990 99188986378782258 197808345981061093 193309728709745998) (.w4 64811883324839290 194716321717591743 232429634960039246 276903072071222838)) (.seq (.w4 213285972543050 74381740472863490 104360036762194226 193307662868614990) (.seq (.w4 50458630996960454 200907448373023030 245236231254773998 104395191075283942) (.w4 55245406450026469 67624373944256022 47359893806980798 47924140589647854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 139123278653490994 237220701019639322 126175060401267718 76353577170046446) (.w4 98308320419973690 103516986341270370 201894075477859130 201049835188986698)) (.seq (.w4 329401995108226822 151789966197073094 90147092245057390 323349033280540938) (.w4 71115101081117694 55247519571973594 353551186855446 138984169146353538))) (.seq (.seq (.w4 56648284386035098 145003248860336010 36525701409612814 50456547996009482) (.w4 265081037191448558 139125044006559274 81700433532623842 29492954203235334)) (.seq (.w4 90147092337990458 37933385535923398 193445406655190634 200907448469099902) (.w4 154750568931463406 98731439278558079 59463416482702178 72700346775702398)))) (.seq (.seq (.seq (.w4 206398864687431682 251150293729482470 82263383480012138 47929170298341650) (.w4 200201055275783894 193307662868616810 152495199841752442 324193436857213926)) (.seq (.w4 29487254881371190 56648284459440954 127867247456460479 124343892462865894) (.w4 135047517944352198 59888519613582070 201894075421099674 153480559873038078))) (.seq (.seq (.w4 151795249020606030 154884357005968438 126037660107842563 75930196513984034) (.w4 201894075390430162 90152229120972370 106049054137161431 34977541742858434)) (.seq (.w4 200623447937847126 193307662868616778 155023883310536058 152495199841749506) (.seq (.w4 71425433135948774 154602791927710691 305058640126087194 269588678524606610) (.w4 82268726615019378 76212839717866658 127441689212946546 155169620203081658)))))) (.seq (.seq (.seq (.seq (.w4 70869617067892078 34977528637234582 276905735252678358 200201256923103546) (.w4 207240674215794282 193449577062274822 155023883310539974 152495199841749506)) (.seq (.w4 137572052662952934 154607297402930147 332220567453106606 251155950289493314) (.w4 114352896633800994 127582443832674422 133918392504225318 317861778767550022))) (.seq (.seq (.w4 207383013623796014 323349033280540938 151795489703530622 245235973290140670) (.w4 211632371208366 137577172106281954 99441172838322370 82124115066167854)) (.seq (.w4 299141424958343286 331371134479961618 200205229870613606 207383013623535210) (.seq (.w4 329400625134768366 245236231094210734 139824705917522226 38773970490037994) (.w4 154744736195481126 329400624848375626 5563715896017734 55809507333047098))))) (.seq (.seq (.seq (.w4 155023883201740806 152495199841749506 37938646877414374 228174521815999490) (.w4 25966940654212842 43277664708265038 313642007799563059 323354079892543170)) (.seq (.w4 86772987661949715 217092049124524694 204850816930349254 193589137845328658) (.w4 323349033280540938 155023501058445130 148555902954310146 154572388830749842))) (.seq (.seq (.w4 155167318132991198 39618288264748194 332218282422371426 82268726615019378) (.w4 114352681885437298 125471304198064250 205691707070287338 201894075477861378)) (.seq (.w4 201049822304084810 5563329261934342 66218309000692358 155023883221146062) (.seq (.w4 152495199841749506 150942114056709318 29485571110011698 148553004065030594) (.w4 7777768388633746 7308626 0 0))))))))
def a9 : List (Nat × Nat) := [(461,112434676543674628493180980),(640,139102046543950),(654,92718358680642876398428938206702534696),(1742,113259563302952),(1967,156563494360752368548167733),(2304,62266468922701282697650254),(1461,133896135409639846782632014),(248,156563494527396000591102005),(204,10547046134307838860871297063575590),(470,62266468774072049633706037),(55,5679451059367995438220804878417928)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200349717009072349 331235546673649218 7847272771424474 155171123478207521) (.w4 207383009264731238 329400625134768366 150942113896140974 298856767359982915)) (.seq (.w4 139128578634883830 106471700483349826 81841170979425642 219766306095696146) (.w4 228212093177632414 28782837211142834 43278480686651854 8233669223449402))) (.seq (.seq (.w4 201894036669267974 331231582420935498 153476982122415514 324198672255882830) (.w4 329400624848372790 35013035334370118 127300904581533209 120825450958753250)) (.seq (.w4 201049663433805158 74383961227464942 155023501219005410 15129792180750850) (.w4 150949879352459926 17242105434415682 37933385535133254 329400624848375602)))) (.seq (.seq (.seq (.w4 43316547147334470 125893585532554777 76070929662021094 249320246750547406) (.w4 271701811040423866 44826618949736126 139122763228446726 324335819017231330)) (.seq (.w4 74663507607228714 200203275548559398 154750568818349662 193590744054306558) (.w4 50459021877777782 200907448373023030 37938646870069486 313776947086263267))) (.seq (.seq (.w4 200768136916437782 255765099633117674 145032500866649742 76357154920538694) (.w4 124342754289582602 292389852559642818 200768149801339910 148554747786368618)) (.seq (.w4 34977829398979730 271699620658611138 139120736147805886 193594115596554542) (.seq (.w4 123079660319608542 218498663764396354 201750782407019718 155023883298608734) (.w4 152495199841749506 231619879256400870 23301810469676213 231593263273412262)))))) (.seq (.seq (.seq (.seq (.w4 200205191154567974 155032395932702282 149541065485519362 204851705754747874) (.w4 154745114074617334 153480139075032442 231628589290165838 254387260271955897)) (.seq (.w4 151791710018411554 153476982122415514 324198672255882830 106474976471778358) (.w4 123082666770892914 204851705982420218 193447923372332534 200907448469099902))) (.seq (.seq (.w4 154750568931463406 154882763570089694 332076110352391203 253402565860722762) (.w4 155023883477651770 71425433135942146 237644949401181678 193304007699531582)) (.seq (.w4 152495199841752442 9360165271872486 315891853231853398 264805669682749054) (.w4 253402132050544678 237641500665912686 56648830031435254 71425411403285882)))) (.seq (.seq (.seq (.w4 193589137845327462 329400625013790070 90147092245057710 323349033280540938) (.w4 139120074573947902 114352694759687999 146588232508574114 135040925289876214)) (.seq (.w4 154609856960600002 59463416617436694 151795489576785310 200907448336060270) (.w4 149541065659191534 48343497045509090 73396590894843442 37938646652883254))) (.seq (.seq (.w4 141654930120676767 23859477625250658 52426804041941654 135044533036849178) (.w4 279016788939053310 73401693497140426 200768149745501286 193449585616036682)) (.seq (.w4 150247377331622014 90147092245057754 323349033280540938 139126491255088126) (.seq (.w4 72974090687942962 222687834171965446 131104776815451818 218504852836912194) (.w4 79450214441886590 115056609805011234 76072102188092198 98731134211132878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200064453697674262 207242082857064010 329405959325030150 211276112136706) (.w4 194715050465756990 37933385334853938 71115337301561498 196823372544154210)) (.seq (.w4 326872315074773006 50460293187962162 38780571058802538 30198329779496178) (.w4 22449955193693190 37933385370504258 154604715850665778 148555903236375190))) (.seq (.seq (.w4 39477532298290322 318700753218641930 326867535020104726 193589137845325674) (.w4 148555902954313082 139120074678543506 53410570473242754 50461482895216954)) (.seq (.w4 200907448373023030 212809488208110 37938646877407038 138284755183240687) (.w4 242570817508680098 78041361896118526 203577002518972666 258746381310561458)))) (.seq (.seq (.seq (.w4 332220567308796566 213992783651472218 55245913216852546 200346907862050014) (.w4 200768136916047414 193449577026102090 50458630983853254 200907448373023030)) (.seq (.w4 136877101183865070 329400625062019522 139120074677883054 48344214176858270) (.w4 65231832348952114 151791323422985950 248720090598016054 317861727282332982))) (.seq (.seq (.w4 110412005483976062 79456472165845174 114352694729967786 248757833645235386) (.w4 199923707740365666 152495199841752634 331235731353576422 65231832300332030)) (.seq (.w4 151791323422985950 57743497903014966 194715033216550986 323349033280540938) (.seq (.w4 90147092233397246 47929642647328159 205830249814098394 332071819615338990) (.w4 64114101416689674 23997492170131242 317861727096866098 50458631042704358)))))) (.seq (.seq (.seq (.seq (.w4 74380688175992626 125194541031529919 264947986580608618 236797693131064638) (.w4 55241510779688674 72067466467790 317856826544823658 138984173363471334)) (.seq (.w4 922246577360778 141662420343661610 253123981638438722 155167171982728274) (.w4 124069998076954438 154600180421298450 139964357804105150 154750568759891358))) (.seq (.seq (.w4 329400625026766590 50459021837542598 200907448373023030 37938646870069486) (.w4 34977829487447858 313776947086267807 200768136916437782 283378942442900247)) (.seq (.w4 326836281448273486 202457120043369974 193453378116064826 113335106362213786) (.seq (.w4 73377460457306 241725370125722850 46795947360585406 126883493812962970) (.w4 154750568774831838 207383013623535186 200907448469230974 15837698648384710))))) (.seq (.seq (.seq (.w4 121106939056296062 76213101714017442 324471200792251758 280001504567822606) (.w4 136869928380730134 120684713516014394 90148471063911394 108303658721153262)) (.seq (.w4 34977829294379226 46795947478125575 126878966917432986 201610736335788126) (.w4 207242263201784650 153480134664066822 137721684864996942 37938646710292654))) (.seq (.seq (.w4 76072458717827382 99861792955895146 34977829342087970 75931691274538802) (.w4 200205019506609510 201897794875099650 74669885633108063 76354818641169414)) (.seq (.w4 76213101714017650 155167167691296110 207377846726629470 99861793018548106) (.seq (.w4 34977829342087970 90146177598426930 251149730975256098 201897794875102622) (.w4 70992792622650 100899574 0 0))))))))
def a10 : List (Nat × Nat) := [(248,927842688173719605),(2304,163818451397652071947853876),(2322,1179601339903476375332962506022141361064032033306057062629572520198176),(1767,673483812974132860479797985297),(1903,150419485441252149306283405114068849621906582894092320),(465,901203170602465363353282019109018560234194400630861586464),(1383,1058459174478962766),(709,1079610660470751005594155638836),(1559,927842689919115342),(769,155653184042344146979332108)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 17521922627799789 108442841265275982 23301810469669862 219489839274854054) (.w4 89160259339486042 251149730975254798 200340882112451998 154747029764249146)) (.seq (.w4 200907448469230974 37933385535131886 15837144379625782 150247321328622394) (.w4 100002530406728675 200768141164088198 151795249020606058 100030237231875126))) (.seq (.seq (.w4 330663246624002405 136873115168997958 325280038875366038 123360834716505750) (.w4 279296983867263982 105065141507793782 99998184091359830 221178865228779290)) (.seq (.w4 105486563719319038 128847659605887778 106611020514266534 76211667150113006) (.w4 92820065207127402 200205229912431586 206819874686965342 200907448482207490)))) (.seq (.seq (.seq (.w4 329400625134768366 151789966197073094 136869958387442686 318701109808405306) (.w4 17242526333570471 206118343146415286 72093357774526 317856727713645026)) (.seq (.w4 59887978331051390 141618209277149846 39478049004135666 318700753325199194) (.w4 65518036280348970 74382925972702546 36385204239274290 151792865186484046))) (.seq (.seq (.w4 50458141358883810 37938646652883254 329400625142108334 323349033280540938) (.w4 248334349013455150 76071337706327526 5428531804179910 123085089108590594)) (.seq (.w4 267895808535630138 154885980428502354 36385204239272834 318700753312223090) (.seq (.w4 207383009280071226 151795489576916350 153476982122415514 324198672255882830) (.w4 245235556770448438 137856955028410494 259876377548522466 271696970415415414)))))) (.seq (.seq (.seq (.seq (.w4 314903916448122994 317861740057140306 148554322571890990 50459022006101138) (.w4 200907448373023030 37938646870069486 145034227347033914 276205117630025598)) (.seq (.w4 107315575526067322 200627395087108678 152495388870645322 37933385540772838) (.w4 76071861620507618 114351633873046982 203723352444210650 124068026675171686))) (.seq (.seq (.w4 80856111851310862 154746973858892978 153475771105744254 145032990501312078) (.w4 152493700776928270 329400624870532070 155027078693195950 203753856562039298)) (.seq (.w4 135042346733078341 155165320926924222 154745127020471030 329400625026766590) (.w4 155023883309098182 324194935635249666 98590856200654670 37933385255691278)))) (.seq (.seq (.seq (.w4 305017048897097966 326864433794455006 299288205451267946 306879732105288406) (.w4 59463867353865662 324756180457427242 193307662868620514 150247377331622014)) (.seq (.w4 90147092245057754 323349033280540938 23299538338653182 48202922626715506) (.w4 236759366803064366 61856353217225438 240450005535103230 64818063851458858))) (.seq (.seq (.w4 76211620084127922 103655657841430682 122094145874627486 193448400356968314) (.w4 323349033280540938 150247377331622014 155023501219008730 34977473005160962)) (.seq (.w4 250692378220364438 334045146762250314 123921774495341650 106470227146770546) (.seq (.w4 150949879154674650 206257079300854074 138275787084334158 72093265237494) (.w4 154750568817167758 200907448469230974 151795489697894638 155023501219008366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148555902954310146 34977472916694162 33112221223027350 38774253948307366) (.w4 155170865655517010 206399818399416586 265507308549641958 317856646147803154)) (.seq (.w4 153480134664327470 155032237020485198 24000459915725314 23859327463264282) (.w4 329400625062022542 152490226268045974 236795605777490918 302941582127866470))) (.seq (.seq (.w4 80856197542519814 124767569547166698 331231586715899446 153476982122415514) (.w4 137434403256079950 23859327463264282 329400625062022542 152490226268045974)) (.seq (.w4 265501273939977190 256642148220308955 143344295272580914 232432688691348818) (.w4 253121108139380478 67345063695162450 145038084206036526 23859722429735950)))) (.seq (.seq (.seq (.w4 139122733251363498 193449577026102090 150247377331622014 90147092245057754) (.w4 323349033280540938 137859853859890174 65481843436880866 73398721342670162)) (.seq (.w4 148553141420104894 50458974761460882 200907448373023030 324471346830975998) (.w4 251149730975254798 201897794875100558 37933385325942330 12463704253498006))) (.seq (.seq (.w4 29203035276516846 39477078310454074 137751019649310730 141659108968569885) (.w4 98737512196279458 76213140368196246 137716105708637550 317861753003906682)) (.seq (.w4 120684713475515398 200205238429752290 34977472812093658 329400625142108334) (.seq (.w4 153480138959033722 154750736276067918 223702965994690775 155167283673762882) (.w4 201048224728159866 193449577062274806 329400625020735754 245239250454783174)))))) (.seq (.seq (.seq (.seq (.w4 81567276581588814 122097435629783150 200205238617182446 155202523779240154) (.w4 58054744662409689 244812884616742226 924931950313634 324198912758579878)) (.seq (.w4 148555902954311474 34977472916694162 75930364203437850 152492794751028582) (.w4 151791490970231782 43136350632248374 94789750015590578 324760999432097550))) (.seq (.seq (.w4 155169109038272442 200062598249129210 155023883477656722 324194935635249666) (.w4 80432185444732750 76213123188852934 324474095575043438 251149730975254798)) (.seq (.w4 201897794875100558 123674225527297594 268740168897464089 324054245439243966) (.w4 302941869774938642 200062662673507342 206819874643059530 50459022006097274)))) (.seq (.seq (.seq (.w4 76211761643455126 201891653163748718 155024621958927930 37938646612511234) (.w4 323349033280540938 148552192231801514 286155210317702290 258615273429337790)) (.seq (.w4 46795947191766806 324474052675962954 251149730975254798 90147092426460558) (.w4 331226836479321086 193590318972080254 152493791136649482 323354079868032570))) (.seq (.seq (.w4 56231655492718831 211125562442946 4998132959354410 24426688104700550) (.w4 204431069819502706 197390359743368982 58760179997935290 52292981458901639)) (.seq (.w4 271693835382361962 238906415721809306 201753307925121098 292247427041796938) (.seq (.w4 85363418054463326 139126671721039990 285035890258810474 86203109765481934) (.w4 144327748421091342 154777571136838990 0 0))))))))
def a11 : List (Nat × Nat) := [(1083,13825630286),(1697,2676363042917834113088334599053394843846049809),(1099,68136622731996150312612306030655070521298242498055650091620882302609422706845756187590670)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200064453712220461 193308972727735878 154780706554053846 147987060566200461) (.w4 3734266022667070 210052499067174990 200768149753499770 135888283743098470)) (.seq (.w4 139125039662826798 47225481676295126 5428106370286982 193311231692963982) (.w4 204427436171269502 24418076679671574 42716050609836335 317865141721302462))) (.seq (.seq (.w4 191196531717907430 52292981459292427 329437394235494250 266769599247222317) (.w4 317860301294605750 313321367992209646 329400624979580226 210050823799640366)) (.seq (.w4 199923707736300166 46658624371106634 152490917800252914 200912632443510898) (.w4 120966197045692614 200205238445612002 269870707614587527 5418395491435838)))) (.seq (.seq (.seq (.w4 135888275037690242 286196315287819762 318704747540580426 287321997279305934) (.w4 84656230048137286 329400801063667898 148552655992849870 200627395160514090)) (.seq (.w4 200768145505982050 204430902207649374 60593512612693294 323348603868877038) (.w4 76211954941367886 201892172854791534 154012050300016186 137855559080805714))) (.seq (.seq (.w4 154178165578211326 314205541688737794 147572982762248070 200621433792955078) (.w4 204149427230938698 138421352122486550 120966197065485474 200205238445612002)) (.seq (.w4 144895160757720386 295483061126010446 298154089410929390 303359658298115470) (.seq (.w4 143208947833962670 245666251803396506 246226152297666442 3735811949793638) (.w4 200627395253309202 200768145505982050 204149427230938718 197670456035579570)))))) (.seq (.seq (.seq (.seq (.w4 323348603868876654 106612334729434702 120966197045693742 200205238445612002) (.w4 47225481787447942 5428106370286982 271699620597798570 263925473167873406)) (.seq (.w4 204141112030337002 242987549406175007 108861020883060342 146160376476143314) (.w4 130399418509627478 125048052392593526 139126671720777838 129658864141145706))) (.seq (.seq (.w4 108867862558085006 145742256996552402 86206111946182698 139967884005542246) (.w4 138839127893155598 45811837284064242 138698338859286542 222585844943625550)) (.seq (.w4 280278710248736302 137430920032493562 3737040311491306 43560050342821966) (.w4 238911939034420598 130395887944142306 120684722060200918 201051166756900206)))) (.seq (.seq (.seq (.w4 200486661939992142 317861778768729674 204427436171273190 139125039564263190) (.w4 125084667018151610 86201782748385341 260157664739000334 138698339083158858)) (.seq (.w4 222582877218479438 107033241495208646 114349211440843090 259176638371797830) (.w4 193304737843970126 201612574731210594 317861765883172402 46658624370844646))) (.seq (.seq (.w4 44402791449171442 130255089311387886 144756295971311286 1760994582007694) (.w4 200064453585208958 110412805491070534 91552516330455574 153056053805516910)) (.seq (.w4 153337782157905562 132893936702394462 294923028346113378 9220098770931970) (.seq (.w4 200340388308786262 323354079866852918 110409914733368818 106753184084958295) (.w4 255232033163119166 55663388189065230 318704567206877586 137430919758417674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200621442347630742 135888206324635194 3733784851186990 323349058966066774) (.w4 84655916459788627 318709042564892990 200339889838166034 323348844301588038)) (.seq (.w4 86210479928155223 85788516515254458 133069616776285138 74665251362115254) (.w4 775776534859674 110416348616130734 146302956563142422 52290950094721286))) (.seq (.seq (.w4 148554558744102346 3734265899847946 199923754936243766 201894054003283514) (.w4 139125039564268518 138982923404383722 153201606151672111 314768182485258038)) (.seq (.w4 132935304648923042 76493666141145810 85500637734307962 200205199847655798) (.w4 207808769382094410 128432730541758230 314622943885861070 298160643475572254)))) (.seq (.seq (.seq (.w4 56374969978130450 211129898828362 5418562958589954 201753316514928198) (.w4 197670456182252362 148270304923684722 210447336362157030 143059659088266010)) (.seq (.w4 86492285515006690 263396611240562834 101966919780731350 76354685272924202) (.w4 297732478116235382 97182197179943634 25124590463291486 314759536716088006))) (.seq (.seq (.w4 201753307925124670 191901413148792490 312795336500909446 229754072284728378) (.w4 282819496938768058 207804934134238998 193589064722225502 152495307217113446)) (.seq (.w4 201612553256510438 215795360976932722 137434338826454670 286618331242373098) (.seq (.w4 76070942562519762 200205182591896882 215785899169484658 137434338826454670) (.w4 286618331242373098 76070942562519762 323494121463023998 314764072142438534)))))) (.seq (.seq (.seq (.seq (.w4 228496858012260114 135741430112653430 282818994526034774 156717041060353406) (.w4 200627395075969326 200486661939336802 204431069819508330 139125039564263190)) (.seq (.w4 152599345281566394 138419136020029506 102113084875842534 239326712471423102) (.w4 5422535797708730 191479269438987682 323354079866721862 197390359743370922))) (.seq (.seq (.w4 136305028560783034 92259918825359418 76352928644407250 213712476749891698) (.w4 200486661939992118 220298221809766178 74099453989033918 150669284550550051)) (.seq (.w4 106475449890709478 101966631814236482 307445619845172046 318701840009466090) (.seq (.w4 138846330562090854 266769882769065138 497256333772818 5847922243600406) (.w4 3729695917801646 317861722890640938 46658624371103406 152490917800252914))))) (.seq (.seq (.seq (.w4 151506167641735886 5950882389763046 3731512688574482 193586212929603338) (.w4 60588912645183154 307443072745507667 58055504651682966 774071279880210)) (.seq (.w4 5418580138196994 66535909110519466 5003196669173289 25263803067995826) (.w4 154745088313952079 198657104682096406 101966245392486634 199923754880141370))) (.seq (.seq (.w4 197667226364745274 25264228327034738 65794962637915950 152492885012582610) (.w4 37370399991243594 130114928534953278 132508406248967346 117030194640395194)) (.seq (.w4 152358057227785814 201609564041316106 139125168556283442 72093197076154) (.seq (.w4 6122104426004634 65802092425580238 197669618614605290 118299559288309038) (.w4 138284450140590342 37372763293124451 213889047166000446 0))))))))
def a12 : List (Nat × Nat) := [(1090,280417097219742913574643033031357396795403),(1055,2297176860424133948003476095527761269946957835),(1632,18279055400054733033657478975433326597),(1745,45364043250003883794108398828234489868),(1991,10425440819854954750709970493382670),(888,594273485657797989080775262225),(2064,4746655843561728629186614120308878),(2184,285879223590859377149923736999598342084340136756568096),(724,326692342184210711838977865500083206889484),(467,673473536440529299135042560012),(1099,2676395712185581388693082493826038570814677004),(472,184100979258776108636326685782372933254596830217510924),(1519,50975913448268181910545270940131546931416791523391)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133069616776288189 200627631402323638 213890018034521674 263953273409707421) (.w4 193590314620624426 213857586622697706 66500381004992310 201894036822890082)) (.seq (.w4 139125245869495978 153192925726181050 47218851308706462 5418395700495994) (.w4 152492884852541262 153337103779173874 266742271745134894 271701776607548870))) (.seq (.seq (.w4 193304737950144442 76213999326008702 249604908584343126 199923754936243990) (.w4 317861778767812154 204427436171273190 152490917745989106 150633903807333694)) (.seq (.w4 102254197228897318 133069616776285810 228493654096678582 318704691870108926) (.w4 63550361318393482 201894036822890082 197672036841235274 64673529552768882)))) (.seq (.seq (.seq (.w4 138278651796324374 294775809814338271 102255979587771710 114351625314699654) (.w4 132789881451645050 199223688234213406 242004835289599886 314761422116292698)) (.seq (.w4 204286565536567130 211271588840142 6122104419844254 239750986609397538) (.w4 125049882119833422 317860271091029490 323349101955714338 66539654181200627))) (.seq (.seq (.w4 213713937065642373 4015543270185914 323350497864126226 144720708781543202) (.w4 138558692429076786 85788040006147882 76353577164671178 249742725512105658)) (.seq (.w4 200205178373346870 118294018939622978 148274286369219259 196127235691973718) (.seq (.w4 45248724038129118 197385751390132958 118294018780497594 242043163428589830) (.w4 271701776663779709 193590314425195990 204149594842796266 197667226367104686)))))) (.seq (.seq (.seq (.seq (.w4 314766777043093178 153197413990338862 22589790846524062 11053925368792554) (.w4 228493658352583874 45389281169970774 5559137237532674 125055126232172366)) (.seq (.w4 199923711941747530 53310484974736994 294075197639430161 200768149718115270) (.w4 226139827242602050 226099299826604221 132086176604031954 232713506617364034))) (.seq (.seq (.w4 271698400819351402 282257088390438738 146303750942170982 228493654057747946) (.w4 229619352036510974 47225662953293238 215781306205450 5418563176169474)) (.seq (.w4 199923754935715662 204149427231069754 46658624371103406 60593512558171634) (.w4 125049881959534830 67173974931607794 12175869370630950 41870702013382678)))) (.seq (.seq (.seq (.w4 153052935631996054 34133395984687530 136305406406755242 150664105112704586) (.w4 26283526993290214 153024787500440813 87053509118068826 12033267988502902)) (.seq (.w4 5559506638798986 152630577194532902 194112222991159358 212414074525110) (.w4 111397727229902886 139684347377033170 257624570494914446 130678419654250082))) (.seq (.seq (.w4 97463126692138166 83389291941529714 122516053172750670 200062619734055790) (.w4 25268403035505966 192323642731860178 200205217054002434 201892172808656434)) (.seq (.w4 318704691925422142 271693835089150026 217514205923054918 152634459908807038) (.seq (.w4 106857789119467286 239193194865560930 68754478710067386 307309752807264142) (.w4 70375368884866 74803922888105410 93383998810818182 46658624423399486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 151504677217572338 192317891780480482 152351906707350370 317861465301516366) (.w4 204428209277833234 93424375725363438 38640603323900709 74100136786593246)) (.seq (.w4 77169962943563 150661429119230918 198653075849026994 204290332331151246) (.w4 152490917800252914 63826673669015471 267511026625611382 272540729696131993))) (.seq (.seq (.w4 200205178373346870 263357227408627266 73256068283434046 72132199988789262) (.w4 38636905252456366 75930290986355542 83811714859862142 153196099936913738)) (.seq (.w4 93384002959646690 318704691870112094 192177119985205326 271698138647299310) (.w4 152636813538957350 201894036822890082 46658624371106634 60593512558171634)))) (.seq (.seq (.seq (.w4 323349003052191982 2747491866873314 116041596162181971 83675972418473178) (.w4 153197006054300526 494542142899978 2608060960678754 5002814628105998)) (.seq (.w4 101968959830167818 204430902233734698 197390359743368982 138979040839534266) (.w4 323349003242506338 76353627654557154 247074429788818654 143064074367076494))) (.seq (.seq (.w4 318704275323424630 288307765078991322 58054473831481838 47219151825078062) (.w4 492592089333966 5707184755245078 152348496506585254 246226079360948614)) (.seq (.w4 3735811949793638 229617453602245458 323354079821103822 135888283637323434) (.seq (.w4 60593512612693294 212133587752915182 293797781329611146 51725169680785882) (.w4 200486674767485314 204427436282287718 85360909679527610 139126671721039990)))))) (.seq (.seq (.seq (.seq (.w4 193590258722215530 317859764504828758 58056187536539854 42291875101999126) (.w4 352374154788878 71809951531170 197667226390823066 304947606681097606)) (.seq (.w4 138277990588551457 135741430124318842 204149427229759046 144861364784665982) (.w4 196123701057100082 239332244395856162 120121295578665230 251149739565451642))) (.seq (.seq (.w4 191479462686429042 135890675973166406 193590439147671838 317863853092574798) (.w4 263953329061822778 229894852584736062 204145643360945454 40884473653203182)) (.seq (.w4 86628157058912230 243975439202717718 153621413281991970 140528686653966394) (.seq (.w4 154179411002335706 239746317856473102 246220405534556326 193590331813599622) (.w4 323354079858333002 46658624371103402 200908788502958318 251149739565452630))))) (.seq (.seq (.seq (.w4 229935981379522418 111121616656337861 5565545323892290 138696870138552294) (.w4 118297304483041302 199923754936243766 317861774473762378 106614671311184870)) (.seq (.w4 251149739565452630 3735653220421490 228039286239727886 321943419274071122) (.w4 2463174749261946 200627395081478010 200768136916047458 323354079867901534))) (.seq (.seq (.w4 3735575766437654 318673511435928814 135600649710013482 266767911330054286) (.w4 283522480071708522 153619678257420178 135891745378603294 200904613794743598)) (.seq (.w4 76213015798286662 201892172854791534 307058668819781178 47225568636378445) (.seq (.w4 65794941458776066 204286694377848910 306993360620815662 154182628067970766) (.w4 204428217918235478 285968058 0 0))))))))
def a13 : List (Nat × Nat) := [(1519,42374274424410240307171130907088658495),(472,866625127531888306460490907678),(1606,4928851292018364210876717095752809792875429899),(186,64411069919699004477005723670832491485553834261774227911707607224538602284446575573024782),(1851,42373706415412723090130245003325833230),(1900,326692342366767262922633389762522955251754),(512,10912921834138853618616089846087710),(1631,594273485916052406112708984849),(1633,34231698019780445365230151434305150981),(2261,2297254444803852793955316692211991631269863435),(2181,10345914326698081916516406674572159328006667872418370794291217)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 317860271231672853 28501344206427726 41308503913992070 916548298802042) (.w4 329684066985381862 64246919047742646 135607044755097198 70383776890898)) (.seq (.w4 56224779073820706 212304199895811638 230463618106201526 153478764438165906) (.w4 154187288093853794 204286694498965094 125051282138795798 120966197043992326))) (.seq (.seq (.w4 200205238445612002 229902978959212650 60594496163223218 307063715544897010) (.w4 239189750301134093 309560268351539150 215244612638606 74803927128152098)) (.seq (.w4 140251957389630110 135891912882329182 60593512612693294 76212947057317454) (.w4 201892172854791534 271695076335621690 239155494828712778 212171489758350378)))) (.seq (.seq (.seq (.w4 201751327960924234 120966197043992142 212203057846754274 144889525881345877) (.w4 307450391310176426 212312227322467862 138842061364598630 58055504847118338)) (.seq (.w4 72699054139705134 492639233574470 6122258984665110 200064814421573786) (.w4 201753337989240418 197385751390266342 120122699942008574 139126671721039990))) (.seq (.seq (.w4 44402791579194986 239755680953471262 200909003320271702 229904387596158650) (.w4 148514590864906622 307020186052396490 271693835383020190 46660716125821318)) (.seq (.w4 152490917800252914 4968013581194830 271693835089156934 229901149205635186) (.seq (.w4 204431069819508326 197670456035577622 229619343433994098 165721328302463367) (.w4 167271613929034382 170508640587813546 173464226630537990 203019215152550750)))))) (.seq (.seq (.seq (.seq (.w4 178671668323488678 165442408832373738 163472114058204170 170227333119677486) (.w4 32581714419192334 84518456103076774 182611815322682998 53836996313549926)) (.seq (.w4 136312819769216874 230606056440795594 45811837167405502 159246991369503182) (.w4 47644486780911630 263957997825758318 152211826393683038 244678916123201934))) (.seq (.seq (.w4 55670814334329494 157274145531167990 3729627339628318 138983795392057706) (.w4 43560050278473258 292251120661239158 24424416206853002 229895458198323914)) (.seq (.w4 218500626643620998 85359986181739702 76215064476191702 186693997164958942) (.seq (.w4 206820063711400958 229619343510410834 189790273511427554 191057495024145698) (.w4 197670048154060474 200486674824369726 201894084068972106 323350489383375394))))) (.seq (.seq (.seq (.w4 201612682088486574 135888146198499694 317404254110680366 51721179737687810) (.w4 201756073926002054 3730967349633866 245692554177220846 45248801233634569)) (.seq (.w4 63122668526831134 62705570171424622 493966388435562 214274189715111938) (.w4 251116673655705442 76353783557590418 156151608534442994 140528639409329978))) (.seq (.seq (.w4 130504629102646842 122239912772963794 209208134279927039 72832020931249454) (.w4 38920995794781742 147004900200087826 86206094727515034 113794984780696726)) (.seq (.w4 294637623537109110 110271896078982114 145455516549193666 138698334567076186) (.seq (.w4 200064453641835810 201894054003021382 138556171145907990 138984405253686490) (.w4 24990630264508642 24422496180965482 28222073361044771 108864521019657366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 9227615094899006 145452385373717918 86485817401348082 288021853604090058) (.w4 113789512852507178 120967554246838382 138562184243385926 147004818636346914)) (.seq (.w4 86522913035979838 327992734625107645 110271896016719422 50456668308934819) (.w4 295306819158479194 118856260209543570 149817386480110874 133493268254364926))) (.seq (.seq (.w4 201471867252051006 97745915943261798 73959141682484479 114351632863565626) (.w4 131666549762366362 217267782064608822 114351625287705877 308465442528364666)) (.seq (.w4 273808646963007829 113508746546187410 76070929712096466 140249148505655666) (.w4 152070225671163602 78887337524233183 200623873384450450 156122369476335170)))) (.seq (.seq (.seq (.w4 113224982389531014 308148692941606758 75931845973839002 85219145539324018) (.w4 81848262168617438 147003675992328310 56372624857826766 6122082891662602)) (.seq (.w4 61151183871869082 108864177598042246 138556171145907990 152070930075029358) (.w4 2748764176584254 249149359692121306 63376364741527038 82508416817628670))) (.seq (.seq (.w4 200342359514225722 327822199843132982 301959360751570446 76494813103591766) (.w4 113225832930150734 131663947163306386 76072080752578230 110271582402716214)) (.seq (.w4 81842743150579846 145455520971688054 64678232614700446 775441354655298) (.seq (.w4 5559317621178374 24982727401341082 200343729805665122 135888202030454342) (.w4 140389885918119214 2748764176584402 245661926778406106 197670031091507314)))))) (.seq (.seq (.seq (.seq (.w4 45392094201815063 73351701667682 137008505412194438 9646327100539022) (.w4 326724710021268942 50599566013964222 199923707691339622 138556171145907990)) (.seq (.w4 149818310067163338 2748764178683466 285668039607125210 282672630618457349) (.w4 5422935229663962 5000362004390754 9646327100547002 199923707641660878))) (.seq (.seq (.w4 151222545097887510 200766599230857422 43699074019954914 254215810533495022) (.w4 293792039056509658 200343974429924450 200486653350057526 28256377366320742)) (.seq (.w4 190354168199057541 285769065694825534 151222545097887826 200766599230857422) (.seq (.w4 43699074019954914 297562956946936046 139268456272200374 137007951444903162) (.w4 135882197683339422 86456715639721826 285486761957724010 108869529089805018))))) (.seq (.seq (.seq (.w4 225822209984373602 285771629807603750 85366304112189366 106611020509153478) (.w4 76212272775629126 149823876303490414 138985766757928946 200205199847661682)) (.seq (.w4 135891912882460234 138556171286545710 289039700603634906 120833143288175585) (.w4 119982378943318138 155448165932668722 138698338951829306 33284731711194162))) (.seq (.seq (.w4 291960969721226082 201894036823019346 199782957273515226 249887898690097190) (.w4 201894036760890658 321375912291770295 136032576360781626 285630969739282886)) (.seq (.w4 121108652656760626 76352408944708942 106330430284302446 128426344830143422) (.seq (.w4 59750002455683002 200628004959495114 135888283637192266 201044835706406190) (.w4 98537310 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1507,42041582007678990596003901347811385350),(1404,72543149897527393628979217),(1745,34230602687957805545442803122968862731),(448,2297130581191201516821606224727000241206984718),(2032,5152048986738368046496023983562763),(1020,5111531209252557563609374530289676),(1343,2843689417618594586296909574427111546015604800),(1064,628908300743688153495618330635),(1543,348491517940598358254545756807726804131984),(2191,1265241823133561590831819939870),(2167,275400804022388522106236794527743330910605998849105934),(247,61149355864218100009198652625036894256),(2189,10993610760458644487923625949790236),(2329,5665075332218959395931578337710624599556194489),(200,196660294270624694935942607497071188868595918118974362989496500288),(2114,18776968216463188042613861032793325579),(2028,1442434494245973160808152546413858884376287491232968498258656415039499),(2053,39881018547622156417126226089979551755),(1419,15769820663561660896838189932924891137282988952590285585612811),(2029,84748061484143240009125318505641795731),(2030,500937851964629883305789686075880014094384),(751,113291966977709042599000218034291959796860107195639941904196953176787813653209972381474917240654291934129117930291211)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 7248352188500925 776029733716510 145461108565409966 137289589542028538) (.w4 56512138295972042 2746388925186050 105805310493926218 106475574396262737)) (.seq (.w4 200768136916700522 96060947640456810 121815187650060362 108018936520182990) (.w4 106759110941673594 228069349805591502 285629560972844986 200205199847660514))) (.seq (.seq (.w4 138560711070914122 88174358007846482 19887888080899150 92263149626000378) (.w4 120966197065488722 76071213257793462 193025951475894730 200626033540399354)) (.seq (.w4 46658624367695426 776029742629582 156295077665505454 11049260918448238) (.w4 3730572091260934 5418395501794806 317855701471528782 193449710167987886)))) (.seq (.seq (.seq (.w4 327992515610053567 318704292387692730 128432314910049742 75510234542446826) (.w4 46660574236707774 33707962177486954 6122104418271546 44829329161916762)) (.seq (.w4 56512138156376070 289006440239923202 152495303074054222 72380351346710002) (.w4 138277973380637614 72377645523080742 199501774511866950 85226742328825386))) (.seq (.seq (.w4 318710081937541314 111120203553774606 195415976308969250 61153666489061578) (.w4 10457471336517870 88035531783216466 88316435616306994 318006394458015858)) (.seq (.w4 155444923404979918 52285147559690490 138840760165797970 61159383215313098) (.seq (.w4 292105426828726406 204145832341999654 193303054250741526 6122104494687450) (.w4 33706686449910106 6827136200017162 42291784902181178 197812632299962382)))))) (.seq (.seq (.seq (.seq (.w4 65794941162423878 204290164533960726 6866856173965550 328980663002271057) (.w4 323067648607850190 138000819083085262 306460650584214462 25267032895456970)) (.seq (.w4 37514427515766574 61158811964477642 191201578300805254 25267032797544554) (.w4 76354337608342543 222296424189861058 209216002517830918 52292590754009410))) (.seq (.seq (.w4 43704889275389494 136169483548430574 72381038506872682 294178745999886394) (.w4 109574144177015598 66780885470055215 41312399494682850 260718501626583138)) (.seq (.w4 46660711724943370 25266603440280950 58055706507937346 300829454617321643) (.w4 59749010389148514 213012890960596854 37794400335104098 323351163671217082)))) (.seq (.seq (.seq (.w4 138421218978502314 212676084826166 58055706500202654 195414180822975666) (.w4 6833479984944678 237920961070958610 25271731596625162 197806726715213614)) (.seq (.w4 65794941162423878 204290164533960726 222335950845972718 278175404713253517) (.w4 218497779142828330 121108128689363902 75930205064988826 76071857403268790))) (.seq (.seq (.w4 110975428807958694 200768136916702774 108163071442753130 138277217576585803) (.w4 282251242802057298 151225259668607138 306460118024525998 138556171229010538)) (.seq (.w4 199497363304678618 197806748424672810 193449710216218182 71058128701458) (.seq (.w4 65794962637914266 289014132663320654 239187594377992811 252563239238176630) (.w4 121108128689363010 75930205064988826 108165734234262490 200768136916702774))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138560204218766954 94514957199838290 82550201493037654 121107024756279474) (.w4 75930205114403134 1762463551659350 318709880089157454 71006295694181374)) (.seq (.w4 156291263649095222 200344429719528374 200205178373346870 135891745378735690) (.w4 152490402349383786 195420314223050830 137293575457412642 59462643310699447))) (.seq (.seq (.w4 220291521663535182 193309780053656434 33567150680675706 54959919999288466) (.w4 138698356124223586 193304364227959594 224794515593432926 243972922166281262)) (.seq (.w4 327993460474580314 62282285276273262 156290542168901282 60875348482131938) (.w4 252701421114037962 199360744672792350 58055504768472498 51441272188503406)))) (.seq (.seq (.seq (.w4 56508319991792890 10063312406512906 774071229677622 6122258984665094) (.w4 289006440239923358 197672036841235274 2750284597493866 352017728315415)) (.seq (.w4 197814036801724538 193443761765421306 323354079866326882 289045649133344430) (.w4 92256715800257313 37647306192654430 260579924319346102 60870830019776630))) (.seq (.seq (.w4 135888171964761350 323349028940481838 116187651009848099 76493142155529810) (.w4 92256715787405630 200205182621787106 323349046120355434 37648431395677155)) (.seq (.w4 140245961846233390 53102579566315598 148273822575297606 138843796758012898) (.seq (.w4 139261576661771042 195137185638586026 498416152810938 45671503268742738) (.w4 60448385522926218 4857184958088390 192464384577703694 2613369690460178)))))) (.seq (.seq (.seq (.seq (.w4 56787587294101646 152917515539125750 3733690255877094 220290666976445742) (.w4 22032230952403414 204290332173207242 76072274140240175 143062201762385138)) (.seq (.w4 220329213093026670 138841820857045246 45249037596952334 152490492604916710) (.w4 235073605073961678 153202619536835542 223286289780247962 144758232766945582))) (.seq (.seq (.w4 192177119985210718 4996329215430414 22871798220654182 492961380631826) (.w4 56507838889263106 247492910031636046 46658624370975562 152489182627698162)) (.seq (.w4 25271199017013498 326407609528815858 323206938515022734 138275731343741114) (.seq (.w4 12457224088003198 25267045685207882 146298485446743754 152490926349163758) (.w4 43040354878558442 216947639377789277 326444557897895822 76494318976568962))))) (.seq (.seq (.seq (.w4 109566688120735866 153199200787307374 152915569692575834 152633381810542166) (.w4 323174903609233470 45397394444062106 64246665582149978 273107540810860310)) (.seq (.w4 146297931258201442 61155118195350766 204149427234211522 197667226303272622) (.w4 289009081782173802 198094064463708878 135602758496622074 144754380320347478))) (.seq (.seq (.w4 323349033283819558 269267312784515938 74833611130330 260298664139496686) (.w4 144758232766946450 317862255501443146 3730967349630642 289009081782178030)) (.seq (.w4 193735020550619854 9785719025534966 122514335350596386 152352984745185046) (.seq (.w4 128432730543334374 224832735683483502 40322336365942126 318700646067408726) (.w4 204290164718376518 198374156460818538 19813090030065150 0))))))))
def a15 : List (Nat × Nat) := [(626,1342003474559889747662473420858),(789,7748474737546902769515074610380865),(751,945862965658675306730634092591),(514,945824577910340335370177617982),(658,2843689415458234004820888182794653196549750842),(504,940872213290279999754524434491),(1592,7302519191799695995787896511012921),(2053,594273483960544392115923329035),(2296,41875245919478932635633088070916661306),(2179,156340510816727341520554732555480893307850496173169604192282869764),(509,326705303921838295766295068065886900461579),(305,2676369849727699318916279127929371255105478665),(2248,978287114019017897543069722572940361416700562476341216102431934829800981352505353),(140,117156924240339111518230777656194106549355715300027191878354385967170220818443)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19818669191794949 114775465697939097 106752634131384434 26389187699311739) (.w4 97602464211734622 206962093973641150 199923754840165566 138425187627246410)) (.seq (.w4 6267183191527250 280707867714982034 213852943655308926 146302612882394214) (.w4 34419870067523878 9365758284604362 137152421466017810 153338018420163122))) (.seq (.seq (.w4 205267493072212222 140528664967972922 64670166826294502 45395955584663866) (.w4 12174374735119294 70375187349518 5418562958590118 200486674678089550)) (.seq (.w4 3735575766442826 289009081782178030 193735020550619854 207946610890737654) (.w4 201610470133403198 153339654880171570 137015238964650982 9359646623468246)))) (.seq (.seq (.seq (.w4 280703555621945414 97464213311788794 132789881225940146 201612574655057562) (.w4 152489182636348978 323348904387219354 51017414709120711 69604461235479466)) (.seq (.w4 150660643192639654 146296917937166582 201184353608470214 69736926582478210) (.w4 152493735364337030 153337782135890762 152634481302245494 150627869552480490))) (.seq (.seq (.w4 111678583727923906 148273672185908478 139406746482708742 310685949156067386) (.w4 352335554871790 5699870426071062 219339540963197102 198375530888758470)) (.seq (.w4 204427436277172214 152489182633723182 25272246989561878 116041596162181111) (.seq (.w4 83675972418473178 153196988879149934 56230891098281846 643044912078266) (.w4 2609517037158402 217370998592573198 230467114207608974 71709991667573206)))))) (.seq (.seq (.seq (.seq (.w4 135888279448126158 3735378338579758 323349028940878062 87471884911484950) (.w4 116041540327644142 246926253410421978 122519523506325838 2608061205253386)) (.seq (.w4 5981495928885006 135891521912504338 289009081643238702 60873643183247058) (.w4 61154963505221842 290658281736835310 115900849173270382 246926253446991074))) (.seq (.seq (.w4 144750858498148682 152495298612239898 152352070055825658 115900849155056614) (.w4 246926253446991074 77057359254849866 117490486233861530 1760715430503369)) (.seq (.w4 144748581944099110 55802420585630986 24990630389029258 56514272934166698) (.w4 1900538104841590 204290164719294006 3735575766437654 290697940232380438)))) (.seq (.seq (.seq (.w4 205131153788831734 130365639619970762 149261377368690222 299568907539517694) (.w4 150659496319058182 117454210842562578 147426751856582170 24981670886056802)) (.seq (.w4 70551290447406 148271017861520238 205267484396556550 199923754936243766) (.w4 204427363153679930 151508555520085782 71714621714145750 46659144140920494))) (.seq (.seq (.w4 317865485321965806 78921327940922 231452418239038698 204289765279858794) (.w4 191201578415490350 135609351359857899 106752200270219386 24990737807516618)) (.seq (.w4 138143321806409538 64250939322865126 211121551122970 49901041073325626) (.seq (.w4 200058397696925114 3735773479507514 304773076341823062 191201578157807278) (.w4 153336858861049546 44263806389126850 115580721668755706 206958013812116082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116041604914684238 121107415597780186 75930802059414226 83670977530366074) (.w4 147425836986210958 24981671124733970 138698317387337538 55663624463524474)) (.seq (.w4 153196121183420418 61157978648285302 198089365818508994 199923754935722454) (.w4 204290164719425082 197670456035577622 289009081782179130 71714621714141394))) (.seq (.seq (.w4 237357645180675046 116886377699418666 120826683650416694 76070942546528374) (.w4 113648998728666274 148270133098258430 299560489278443290 144748582137831830)) (.seq (.w4 200205178372820234 204430902207780446 152489182493085462 151512726071742714) (.w4 153054275734540186 247066939430602838 323346568052936946 2604405895897411)))) (.seq (.seq (.seq (.w4 7529774636699414 290167095025796646 239608823076296985 113653577128940994) (.w4 104500950479085622 24422453460406390 302516685071130942 144748521808140322)) (.seq (.w4 116329260188508482 200199242551854638 46658624370844490 152920100955422826) (.w4 73962229628473554 74665912714334462 71714621714144110 11048207512216550))) (.seq (.seq (.w4 49056852314620818 217369336585060510 117453708421824582 46658624368611130) (.w4 19072208294977558 51728631255991614 197673973770946294 45390028551164146)) (.seq (.w4 317857908815633798 152489182750773498 128432730250910574 18933407834508234) (.seq (.w4 219097289658166 318700121945866398 62703075913039942 51727600602520490) (.w4 56514217164740086 153195047439893770 140528639197647110 151512777611615086)))))) (.seq (.seq (.seq (.seq (.w4 200768149757167606 46660711835968330 71745588289672690 36244136018645013) (.w4 321516916148209010 128713549283266450 115342130799515714 83248588856036722)) (.seq (.w4 106330430255859834 60873664699113622 210200653840848586 193030942367092566) (.w4 240879257341592090 20626032890942966 56508229978627514 70375187350902))) (.seq (.seq (.w4 116319699487097006 200349540629676742 199923754936243766 201753337990026810) (.w4 135888279448131178 152489182633723182 200907461366584914 251112993097189366)) (.seq (.w4 106757092307438962 210194735550106706 200205178374264374 200908925945714270) (.seq (.w4 327992447025056767 261883442774216050 137852565553221605 32159514694189834) (.w4 124908753744758130 200486666169028194 129869797501900390 143205082664079425))))) (.seq (.seq (.seq (.w4 144897845004149442 109286003481186454 109323975289146390 34129633382433713) (.w4 323910484244500650 200344184878473818 207242082862306882 6264374371913554)) (.seq (.w4 34131145204761338 97749840393244518 309412186537659454 75932434164681190) (.w4 120967554387871862 128283717665886054 201753299269259150 195136713237534314))) (.seq (.seq (.w4 301956982238941074 283062236763330126 97752066325285786 200205178476104766) (.w4 127899094713308778 111682419117854025 313075231000956194 90568475875674210)) (.seq (.w4 121247672049404622 129834063420788078 120264167505464354 261844427181198502) (.seq (.w4 108016325364748086 61155139675820154 301956535622633154 200067816784859034) (.w4 120301529490200122 0 0 0))))))))
def a16 : List (Nat × Nat) := [(286,73611193194869610602770077307995471998),(934,694218568946618540872752579510319833047166),(2065,15100084288),(1926,3769170344188382944035004344262432573620879436),(834,344405636707633115467956229897128073887820),(314,1639279015607655445995281124503440889145860107),(826,673473536477332714189395968011),(2061,2157966256032015037303055352261436956250806176934766141449),(509,594273485916052406107675697163),(495,594273484883034737979940806667),(767,42374274404595643117356615639142858810),(1860,1361811121569899088331859665043),(854,10619139601880512922114884131236018475117728567661237406550784450182266313275575143922105244686364727206272882983323872362507)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 33712952993320281 317860271295235446 198375444996100374 86210337017140738) (.w4 113931178208594038 76358503556124014 261848095053519842 55102800570291454)) (.seq (.w4 139402339847704866 290697811289118698 25263124477845618 199923707536150338) (.w4 135891912882460218 45389968154363182 11048749931240838 56365533737715126))) (.seq (.seq (.w4 197806726715213614 317855782806816326 153902475940140718 51483556148090446) (.w4 28113891745932013 292242165586141821 195134097558799134 782227413731118)) (.seq (.w4 317855782812450818 197670456035582950 289006620810613014 197253427809388099) (.w4 211688486804902 49893138333499394 323354079866323742 74667072475829930)))) (.seq (.seq (.seq (.w4 127585772565070367 76070938442927590 76353555724831286 104500903227755670) (.w4 50740565528743646 55952289457185110 273109267329122306 62421785619923486)) (.seq (.w4 74662588530886338 317861778768728350 135888279342228454 201043616110282030) (.w4 137153379142145794 148412184871899350 323733313668186806 201891292396457426))) (.seq (.seq (.w4 60870313532428014 55944828033796150 44264004010704906 154046395901871982) (.w4 137854850284982246 197950754253376654 261848275466655234 154322729860797694)) (.seq (.w4 148409586390082546 290697476256239714 5003579059019890 201894036689192782) (.seq (.w4 135888279453246282 152489182633723182 200907461366584914 56402676883851254) (.w4 140105670794485177 295339318095839234 209351246699108746 83672064050797198)))))) (.seq (.seq (.seq (.seq (.w4 201610526089349242 108724363647587942 138700382269312062 201468268048620174) (.w4 319553105673688678 130256013854050838 78323043014478146 92403049630337686)) (.seq (.w4 79167566735809506 76353014543748466 97745550893321498 139406746482708602) (.w4 200627395133113578 135888206324110898 137154994043945066 151647961866248262))) (.seq (.seq (.w4 153906324232540182 219305543257755886 197948044024291794 104503763547656290) (.w4 134480440540466078 204290164719425082 206819874640954670 290699413404979478)) (.seq (.w4 215406896154649574 16543377779950858 60025236774912626 202452610132279306) (.w4 63824599387936246 70534154094258 148409547656730602 74665938557800174)))) (.seq (.seq (.seq (.w4 323771301434302854 317861778767552626 46658624370975718 206819874502415858) (.w4 289006620810613014 217513926519099194 192323642757420722 53103099180553566)) (.seq (.w4 225397734192251974 45670012953363718 195556473369198602 247492910031115706) (.w4 317857316169522406 46660711724950502 192322431438099770 38531077201401182))) (.seq (.seq (.w4 82967350109473089 210194073899961338 153619188380143682 215405604520791914) (.w4 38491705233710494 200627395133116222 200486661939336802 46664177761326686)) (.seq (.w4 192321916181872746 204427839843013982 154143909892002030 327568683973810434) (.seq (.w4 111677831972592478 154326599660013338 138843517482766606 215407464223021554) (.w4 45389564673334686 3730967413334858 215440041509064942 261422442385312733))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210194731054336310 63406488430125582 146438978064287802 201612574731212350) (.w4 201753337989502514 260298406509749222 173003180113989902 171634695116755786)) (.seq (.w4 169945858140083078 168538015103517002 166849191011750342 165019642316263910) (.w4 163049360426865158 161078988343678530 165160448518328782 168679005992850038))) (.seq (.seq (.w4 171775325228831438 174871635874878246 200208777521206146 252131565006918531) (.w4 188097407710208390 186271771877119214 184577244067730590 83108143482605542)) (.seq (.w4 138421631426434822 195983088069444302 323351932378486202 317861452350689558) (.w4 273910365829535406 306742061109153486 162486792676249790 176983587261448218)))) (.seq (.seq (.seq (.w4 179516110433883058 181486512582759418 184723565011735614 187116179625677970) (.w4 189508794239489242 154322416402371878 182893968952074070 180219866598282294)) (.seq (.w4 177545777008153586 176139153741648810 172901302449017714 169804987508265758) (.w4 166708672567251654 162908640119165546 160375283721507330 45670949355324678))) (.seq (.seq (.w4 356944143126798 159109329355740230 195701445468031554 186694456796321194) (.w4 4863387120768502 57633841934436330 8093683372983854 148414254918205594)) (.seq (.w4 163332012258559046 181913071573082954 197669949373748906 158123406595784810) (.seq (.w4 157138205521285506 156998503162122602 178813303482029618 187393389719655422) (.w4 208226936040134390 69741586753983798 144895117808701198 200907418414684198)))))) (.seq (.seq (.seq (.seq (.w4 192181943323527158 323767363094906434 82967066597822935 210201280876710862) (.w4 200064453711823918 200205178374264390 322539560795051614 154181262249500265)) (.seq (.w4 11751964677710210 144893941104583630 322539298801258766 74806577153384905) (.w4 261845359256347710 83670994551375998 317861740112972074 200907186439393518))) (.seq (.seq (.w4 37649561193718219 149397446090228586 304348149416004650 322502490825494502) (.w4 152489182745661218 25266603395059990 41140374150254862 31315381991706454)) (.seq (.w4 76073313298221378 85220837848588674 280708443293290782 86345857468276514) (.w4 153624810593783074 152498769003353670 138421450998223126 76352639860179662)))) (.seq (.seq (.seq (.w4 138700138650077482 56234146607206686 64528140558998970 75514963543525142) (.w4 61155148260249870 25267282056120002 217515653165949938 153898571725344526)) (.seq (.w4 191200697712842318 323354079866852926 152490492605044398 66359939010631154) (.w4 210615328691394790 60029248284072330 202455582249653502 151653575274595102))) (.seq (.seq (.w4 200205732379168890 204146145868322410 311810178442264690 323345150713726254) (.w4 191482692337083234 73114969948751414 72127586172938 317861538247149126)) (.seq (.w4 156718711808005806 73152963360137238 153336309202231477 55105927272665274) (.seq (.w4 153196340477497362 151508564209107742 73119256453779574 318701749640561998) (.w4 246220246615662662 205410558313693894 47817303404380274 0))))))))
def a17 : List (Nat × Nat) := [(199,106390084321065885076414496),(838,1366761973962755727837132644492),(2053,72543149897527388595691531),(339,7938281430631913881060006470512476586043444670505276975093401174242341682942771847173)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 306042299209942605 246367010138432158 156717036766958986 200622713616277526) (.w4 317861778768074298 204427436171273190 25373965757911278 5419177137871594)) (.seq (.w4 124491118525910806 92262213366909998 267196158359834482 97742969494373958) (.w4 200768136916700986 201048250392188522 2744494882755962 204430902200049194))) (.seq (.seq (.w4 323349041870475538 113051187621597406 86204990896147618 140530864056503662) (.w4 317574440982748130 49757387379772462 263959196127663818 47219152021430046)) (.seq (.w4 201894084067792438 193307688532645546 2745714613753210 204430902200049194) (.w4 200911683268317458 124492034704871670 76212676700839951 50598818733297698)))) (.seq (.seq (.seq (.w4 251294450044702566 201894036766262934 271693805062522150 153761944764224894) (.w4 152776674947698910 213260149265081318 145314645810941086 270713311334959562)) (.seq (.w4 140527848994836814 267338575057846290 222578079738955302 291121531285865918) (.w4 55661829414525926 288722959513486582 204286694385718838 46378905990532886))) (.seq (.seq (.w4 271693805062520938 153761944764224894 200911683397554398 124492034704871670) (.w4 44832558889476111 5559132937717318 288727151401173146 155589440357993938)) (.seq (.w4 2744494882755962 204430902200049194 323349041870475538 280280582997052883) (.seq (.w4 293763134959060550 9363524909336978 47366301903035726 201753307925124662) (.w4 271699620552447658 152776674818725246 151930772467032906 146832772025229382)))))) (.seq (.seq (.seq (.seq (.w4 45251339540177090 248621159103530254 76212972822923642 61432482984168814) (.w4 199923724870946674 43705151451633210 204430902200049194 292246031130235118)) (.seq (.w4 148699024277050958 151084324660616835 278730898618257486 49471364103480118) (.w4 633333860861614 56938005763129354 51727819514250838 202459761323214214))) (.seq (.seq (.w4 248757705000427138 5419757009961102 124486846352130050 200205199802835058) (.w4 204145888177886794 201048250328487598 46378906025662198 271693805062520938)) (.seq (.w4 152495307369026942 323349041870475538 196970529983927794 197808414654012830) (.w4 71809758338382 200059076288643226 135888279342228298 319087808276267114)))) (.seq (.seq (.seq (.w4 326447710408740694 137014016147003730 267198537835024582 204286591305455158) (.w4 193592706847281478 204430902206861586 251149739565452246 201897794875363186)) (.seq (.w4 326412106193770042 10353931488268118 70701815898982 86346827960490066) (.w4 146868135515071602 196123700974522706 200622868099958234 153761614008751682))) (.seq (.seq (.w4 106614886165190222 251149739565451642 201897794875363186 50881357948753466) (.w4 200629894829903906 152776674818725450 146825938571830246 110974892000216542)) (.seq (.w4 18789814193292710 271695054984910358 153761944764224894 120966197065487950) (.seq (.w4 323349041812937698 145282344551257706 8800854134169778 200205182530689494) (.w4 193592706707822162 200907457069392714 52886357125828854 228066652774797645))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200625900383833166 153760454410573386 228110152081544782 32441663962678029) (.w4 176138316221449346 177545746941154946 174168124532134858 172620042219754498)) (.seq (.w4 171212714579530786 183597364445254730 184578257536226002 168116549944545982) (.w4 167409757229222358 181063879131335314 201471845789668726 323349041876243454))) (.seq (.seq (.w4 167165691587268418 176133956829909869 176701128761742054 177545497833444054) (.w4 178952829768372910 180219419920241282 181345246813557314 174167587664237074)) (.seq (.w4 183597342962160714 160375992401334750 159953801410450186 159390868636242718) (.w4 158968673350259506 158687219847598918 158265028856714086 157842837865829202)))) (.seq (.seq (.seq (.w4 157561380068197322 93948052510806174 91274066001070550 96337746566255194) (.w4 164317346482427466 161360471910715942 159249345158648282 157701181245559202)) (.seq (.w4 147710103915926050 176842845477999482 179234639752008622 181627245776016374) (.w4 184442085739926590 186975437842224270 189508794239620310 191057495024276762))) (.seq (.seq (.w4 186694096024572230 193308465918711162 323349041870475538 139264844090938974) (.w4 152776674818721010 96478328340849638 41592680318704210 140105163972745878)) (.seq (.w4 167131713854441078 111677776216658810 306319882950349138 284364529920838698) (.seq (.w4 52851408888209162 185708766099603506 188523593164985518 147713544185517282) (.w4 242427361123959486 27945528986108054 57915261069231278 2322346814145794)))))) (.seq (.seq (.seq (.seq (.w4 47217442375925762 183459371326702918 200062576873514098 181909360721598022) (.w4 207521573558621866 206819458080249602 193449375198549678 207096629474301522)) (.seq (.w4 271693805062520938 190916203483829498 190633676241573662 163471607253111418) (.w4 160797504776770062 158827115513319882 157419693383553434 202596401374892406))) (.seq (.seq (.w4 156998799469385086 317860601946248882 106611570292887390 76213398030585174) (.w4 120684713484815726 323349041812937698 280668660138055274 164352320394693014)) (.seq (.w4 149677022644740989 139832120013423330 150385627761935186 96900713606220118) (.w4 201894054004332094 97329841027356406 100279152048541370 76072458711664750)))) (.seq (.seq (.seq (.w4 126070142931242346 31882390656455505 170791129178117006 168960760144925598) (.w4 167553419619799990 165864612707767262 163612842957149186 172619496766378814)) (.seq (.w4 182752875082880058 183597278537650954 184300940209099550 185004601880548146) (.w4 185567530358739782 186130458836800346 186834120508380030 187537786475058030))) (.seq (.seq (.w4 188241443851797542 188804363740057778 189648775727745526 93948048074934818) (.w4 82685793524451962 155313467189300266 176842845477999166 179234639752008622)) (.seq (.w4 181627245776016374 183029110218359610 284224964857499494 198513635552599374) (.seq (.w4 156011940404858746 283937936658728198 2322664669256294 200768149801080382) (.w4 15177318 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1404,8855364977725511303185),(182,702372050612552222097392234285396765294604),(2051,699639489916870562055032609061452004859918),(884,8855364977722222968849),(171,2297176860423931084288219316898191573549940747),(361,73444715015891590195228874170637721658),(1413,3702250403108699171064545952519012987026366476),(1620,716027544716633279910977319258950428213265),(680,1038581663664369280614272805480831350210577),(1167,125133231182997845550801043),(115,58751521662600454925300543807761772857776236450990660239557938813825028121782068061473083589722136303618986000735859107689899779234985095868969299854264901883760827486146863615274229344189613476297031391431616413700)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201612681934214193 180079764764956426 161923443339761406 159812307997495786) (.w4 158123406595789230 157138205521285506 199922393433444714 85359835889078818)) (.seq (.w4 95775543830972970 76212865578636226 200203322994527598 124488207610348762) (.w4 299419481087348538 147708140824497986 186271733220054138 188101406470378690))) (.seq (.seq (.w4 46373167995101886 2752535018407526 317861525431058538 189508794257184434) (.w4 191057495024276762 187397783466348870 186692932090664694 201049633324602746)) (.seq (.w4 186733330546888950 155869403418003757 138698313091846462 9930237397897250) (.w4 494035301500854 201753312219829434 95774409892370090 76212865578636226)))) (.seq (.seq (.seq (.w4 201892172854791534 2745117650523706 204430902200049194 153761605345936678) (.w4 155595161206462030 186728116456590802 145320602868456781 501186223605066)) (.seq (.w4 151088653829868622 148689270454162618 218500381746990038 251149739565452490) (.w4 43705099913334642 193592706669675182 193445093126513482 152776674818725238))) (.seq (.seq (.w4 197669601438540774 196547956799541486 70375230610902 5002896023027870) (.w4 204140480681411078 46378901677217454 271693805062520938 316560512128718206)) (.seq (.w4 138279343509016474 137012555608695870 200058402222447062 271695055037337926) (.seq (.w4 106614886165190014 120966197076757846 200205238445612002 155309812210012006) (.w4 50177671376995718 200907456925863970 296291264489525494 45251296679366522)))))) (.seq (.seq (.seq (.seq (.w4 12315919657671402 196543568242999454 177965476841197698 24137812947572802) (.w4 193308843731779662 318705739727704142 200063087899383918 153761614008746090)) (.seq (.w4 152495307369027150 251149739565451462 323350411920215922 199921749186123370) (.w4 50879988767426739 151081708867754598 78328467786106186 106613185065588394))) (.seq (.seq (.w4 115200302321306274 139126671721039990 24137813026739818 204427109816664142) (.w4 146865468416525606 124489023928472762 323349041870475538 197675502720717126)) (.seq (.w4 145314749123299507 9640786533093574 146861959527210742 95778576303985850) (.w4 106612163063387074 139126671721039990 3735704759899706 124483045175657690)))) (.seq (.seq (.seq (.w4 317861525431058510 193448331384657586 152776674818725238 115234851017401318) (.w4 30755730413782173 96902328513922038 76353001658849558 281970802867112046)) (.seq (.w4 151086175683152974 284080705712752682 45251356887294618 501465478010470) (.w4 61996150005761618 137431881808421182 318702862252445798 202456776159203458))) (.seq (.seq (.w4 200205238503282422 24701274024511150 3733690237649038 43700405367541202) (.w4 204427109816664142 197808272903046398 152495303074057418 152776674818725242)) (.seq (.w4 284119837043794918 232290181699014833 133773312846531282 164318540369694618) (.seq (.w4 318841834418801046 1762626775753674 52712200341098574 155312487920895446) (.w4 44547664990642970 2190315250062902 19211008649659646 56506104001005238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 92401559324004162 5700020772741986 135888081636491274 124483045175656554) (.w4 204427109816664142 115199812709319974 200907457059165942 197670464769298758)) (.seq (.w4 200208777557124070 95182865258976942 318562232051894742 134336486138251386) (.w4 146862204316354862 109568418949699830 145318532985720210 45247156337971534))) (.seq (.seq (.w4 196541420805883286 92403298777372102 137430911283307362 19212559098256106) (.w4 12455334333972642 291121531292418058 24141016993175162 3730877031321042)) (.seq (.w4 193308843731787306 201049813713229182 197670550623688270 200205199847659070) (.w4 204290332331153002 197705133700093618 83396657841244461 81700609584597110)))) (.seq (.seq (.seq (.w4 145311879914785022 50174450321658190 200486674824627590 207242284659576598) (.w4 323349041870475538 14012297564098406 117554787308208522 285918187251639402)) (.seq (.w4 293793941562661786 292241796162064462 200627395088031814 135888202030323250) (.w4 81559691713120378 85359698422205714 44547665010821238 197808272903046398))) (.seq (.seq (.w4 43700405506217646 204427109816664142 251150293816378774 80996917847854442) (.w4 207521590737311298 201894251500998638 152776674818725434 152493817015378918)) (.seq (.w4 59893526441203186 110839523338293582 311665047151775874 138841142224687442) (.seq (.w4 155308300333811714 285908643545153922 353237479654642 291121531286390350) (.w4 106470321798844274 76070938251562346 80996917853227278 43699074002128878)))))) (.seq (.seq (.seq (.seq (.w4 193445093189156970 200909089109775742 200344562902439690 201894084068054586) (.w4 204427436282291018 197669966492405998 271693835382198519 204427109566711458)) (.seq (.w4 195844496860349742 71848650521909534 301813362766315534 317857032785826082) (.w4 215297826598885034 291121531279973841 147006210022770338 204149427179425878))) (.seq (.seq (.w4 271665442174998190 153903962156113858 72132199877515238 120830798251759902) (.w4 81700600994662510 204430902207780410 152774707707056366 226276828153184626)) (.seq (.w4 3313595467506181 317017843320426486 25267033052880486 138136375830746702) (.w4 77619136688888094 327005875694405954 200346383902378262 136449141938263606)))) (.seq (.seq (.seq (.w4 197666216872317174 56477487725614670 244678160123889686 193445501087587882) (.w4 273811434586051966 201894036712918382 200909003257488202 77765221481749291)) (.seq (.w4 215265455311096134 135886698790462306 13581590822850342 72099348823348722) (.w4 76352404811490282 293792008836160410 82686854400647270 200627395133115434))) (.seq (.seq (.w4 83533856361223730 146756620953783598 200342338039122225 291542484277499462) (.w4 262406380628415990 204149594733221242 317863908928329390 193592706670597810)) (.seq (.w4 271663316313121610 246230056375754638 317860086501019730 13019641581082290) (.seq (.w4 118298425514173371 200486653350057526 231025205560314234 58898722893275530) (.w4 317861525323849258 72238136252896946 256953670603706218 0))))))))
def a19 : List (Nat × Nat) := [(1563,33897626352153218582575523846752043025),(1404,1080977170131845137),(884,8855342418490319642641),(1085,1080977170132500497),(329,280426567969220306926899965555980946915345),(1738,90723887872836087076011106109338353681),(1529,4868288396927455301163032638922769),(1042,50059252403277109777804049394094284350945566621720),(549,124527476766909944200060956),(1112,42208100538515167444315312495327289361),(2286,343038524943117906289658779765197687234577),(1994,11115391880230829068807913090449438),(1075,2832537678738332229636671377115920371280257041),(1825,3298325536807708013824139921262154891768791260137743958046)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68471105220189317 301813826609808434 154182628065347854 152498768957610034) (.w4 272085369861115670 321382346134454350 151367865502339418 204430902319456042)) (.seq (.w4 152774707707056366 200908796920922506 43707293679585478 246365743226494506) (.w4 321415477767508246 231022522087055729 156579674999031434 321374825649480522))) (.seq (.seq (.w4 140106374195549774 92542876594016090 72130198546485098 76070929591373162) (.w4 81566585128945346 217936705998620946 200629856262099298 317861778768074298)) (.seq (.w4 152774707707056366 200908796920922506 321800478413491158 3735807946826671) (.w4 302094833631437318 146441847158938454 107877816833876910 146721191804478394)))) (.seq (.seq (.seq (.w4 200627403614260502 204430902207649374 152490492541734678 14285278264623822) (.w4 200908796921446770 109572493901404134 291542098866015950 3730877031324958)) (.seq (.w4 193447923572610550 291826846654207350 120972227395524658 215262466013858070) (.w4 323354079868032570 136451233590744746 13867296342345006 215299304061469078))) (.seq (.seq (.w4 251150495538289953 76070938293378858 271696214574694506 142360399910478642) (.w4 200203498989757350 204431069819508330 138419483894812910 13581564924068234)) (.seq (.w4 77344944965260878 274372085720254790 143763355353548050 196119221231882234) (.seq (.w4 3738427765497118 193590318846254634 204290332331152954 291825154398820018) (.w4 142500952737914470 81842541298260962 215262221425641590 201894036823810982)))))) (.seq (.seq (.seq (.seq (.w4 13867304917077782 197666216871526806 279860393573262247 144754616550626870) (.w4 41034453827691494 41060800090151330 196401447808473641 51582482308859306)) (.seq (.w4 2604895518000458 13581603589006178 257304566324596582 41032930130331330) (.w4 317863909115363434 46660716020045482 152915943308595438 13022682304680178))) (.seq (.seq (.w4 138562029738987538 13590966723352550 41064309202685734 290562408230756853) (.w4 70581669558688042 212728993653655306 51300762304840226 148266946130149958)) (.seq (.w4 4017291414799950 197812537988157202 191197798739024770 204286694493848718) (.w4 152771314698356014 146297055226695930 206964344448680306 116463770062755378)))) (.seq (.seq (.seq (.w4 138703364114421350 197669966378509222 301818034565254934 73253864836892082) (.w4 265222058173208490 110834180276687110 204286694493851482 60593512610861306)) (.seq (.w4 323344502041024206 153195039050864543 286618391274393398 83389803062171722) (.w4 85499825985489018 290559066914228598 135741430063372190 200205199847659070))) (.seq (.seq (.w4 152630577111438914 60597356559142974 46062836159812934 196117876896366614) (.w4 212732661490851026 204149427221370182 323349046001861934 135886277897819578)) (.seq (.w4 212764551674664426 42719812752842141 271699646467997802 19216690908567454) (.seq (.w4 114634238543599510 317861774472320610 152771967581755050 152911678395846894) (.w4 215262217017041894 136445409723879270 271662036349031922 228497356324012550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 199923754878961294 204430902207780410 152912052186711342 138703364114031590) (.w4 72239656696876822 196123683880895538 194013046776337910 60875103407643770)) (.seq (.w4 138137983318558778 218778953308639494 114633010068004650 200627403665643494) (.w4 135888279342228298 25267032800300838 14289513102512374 321096997068673086))) (.seq (.seq (.w4 114675736508957058 97464213430146809 111260734893000826 149256287789846694) (.w4 138137184354900870 138421420986275398 317861538247151678 148271610606327470)) (.seq (.w4 265224393596314598 153337713471724710 75930471470795118 153196095488854334) (.w4 200627403595515550 143063821074110018 194012544151519626 152351906896350994)))) (.seq (.seq (.seq (.w4 144748942854788478 41870027841536386 13024670861297430 135889606300734962) (.w4 317865485436915962 152771314599794350 132367263991042286 116604619247001154)) (.seq (.w4 75226448968749318 200205178372820890 265754923188293694 209771818549186394) (.w4 77337790395124082 109427647363221162 60307961752520458 205553555040436226))) (.seq (.seq (.w4 197810682383111886 193871811052638442 317861735818270078 136449141941671594) (.w4 152771314698356014 143060092994523386 144748904194179466 323350411790590886)) (.seq (.w4 279860724232525691 199923707766179958 60351065955964474 296186178221184753) (.seq (.w4 81700313272092926 76078381430671562 83391211791779950 77337184811944254) (.w4 73944376215318 60876971946873066 199923716150857990 136449141938132538)))))) (.seq (.seq (.seq (.seq (.w4 152915943308592430 13867008450564338 321096997068673086 3739411312869762) (.w4 204430902216695338 130255089223438574 201327448923113746 153197427081415922)) (.seq (.w4 135466831246727598 1198216423474954 152348333511216386 60876971946876050) (.w4 200486661939992126 25263803068518166 14289513102512374 321096997069459426))) (.seq (.seq (.w4 3739411312869762 271695561960259658 152495307369027450 75930290953945163) (.w4 286368157866592378 197773759692605441 71846490200278598 59602341623694666)) (.seq (.w4 119847465502450050 138139988844808302 117172697370528050 280703246510133090) (.seq (.w4 318700121980341538 200627395133114034 204149427229496882 136449141893437102) (.w4 152634472745599694 144748904194179478 323350411790590886 286332946770401146))))) (.seq (.seq (.seq (.w4 246646058463204954 153056693801127174 200342110403495994 144752971525199430) (.w4 236375476194354150 153194708137607754 201326779120813834 77337777568162658)) (.seq (.w4 119842199838988362 78744950530318098 200343424855252938 200205178373346870) (.w4 144752971415487790 211459925421132986 323344815577696346 13863039900132262))) (.seq (.seq (.w4 152774690584727334 108161356600021230 329118174916185858 201326779032603974) (.w4 82828227704327950 200343390437836950 152634472899352134 201370029294555154)) (.seq (.w4 271695656155292041 317860266932897418 323349046021789362 135325238072542906) (.seq (.w4 286332823163833678 146300985108530478 75230640856173858 13591035326959858) (.w4 197669966378762610 119882954781298454 0 0))))))))
def a20 : List (Nat × Nat) := [(2257,1356848781503847830229454290972),(2281,8855365007414607224849),(1529,544755884492449864327879589916),(814,8855364977724169396241),(2034,1022605575433491940715627937822),(559,1332090585254837009440408993822),(1502,72543149897535639899349009),(534,2509114260738983400874040855389313495373938712),(840,9408920454762003439633),(1082,326704971614839354071278330569340146286609),(851,4868328012518947172450661589975057)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152493730843528525 156711822716472655 329116568598544390 318704180636616458) (.w4 218778785810026326 329159501261510206 84939856797308841 269865514879746154)) (.seq (.w4 317861735818265866 84974912381982378 296186178221184753 77063543888742654) (.w4 63406488429208418 81700704003098390 75930196469025138 83670977378060410))) (.seq (.seq (.w4 117167616349774986 118294538471411554 114632980122371770 152634172091863058) (.w4 13018632436257018 200340585633350038 204431069710194226 46660509798436630)) (.seq (.w4 63367826294378742 318701835588928198 84944074469081090 83389579893743834) (.w4 118714392964040822 200064453693476154 136451104737662534 146301242820068654)))) (.seq (.seq (.seq (.w4 197666221289177462 52147901679339574 25271250556883182 269731377666958310) (.w4 148271541767577034 135745527426649138 200205199740307814 152917511244158530)) (.seq (.w4 152490926507495486 24982706141956459 218782350852558678 76217890615926974) (.w4 55668512163957114 200064453602116798 46660587166963270 152634459766982710))) (.seq (.seq (.w4 323348844381541866 322649437721562902 279859856599228634 148269785193974974) (.w4 4013339919059062 85219158471282450 45396075673486598 323493855135465474)) (.seq (.w4 200064453712612666 200205178374264390 136449142047446634 146301242820068654) (.seq (.w4 197666221289177462 52147901679339574 290697940231983366 212552428853330638) (.w4 150664057635807522 208085051705335090 206962094026594378 76212852585340690)))))) (.seq (.seq (.seq (.seq (.w4 85641366632990846 200627395133114750 153339603340301922 72833347889374182) (.w4 138280494540202774 286333029330389354 146300766123005510 73958974151263690)) (.seq (.w4 152920981471957234 152498936463165122 68477895760972159 107461097646002342) (.w4 295907245987533058 102113588537007030 76493150723574974 118997169280190586))) (.seq (.seq (.w4 85507896268623154 60870555110022266 200064453725849654 200205178374264390) (.w4 46658641550844746 151508572838498550 13163419792773090 290697940102746130)) (.seq (.w4 153378545806672590 219277474339021 63404186331316226 107453834771501242) (.w4 218786151744474966 200627403811135706 323349046021792586 117868507748011323)))) (.seq (.seq (.seq (.w4 78041361881959726 114351535142669486 200066249140017126 201471824357824098) (.w4 144753130576483942 9930163272000486 292953373446053550 24982723242040194)) (.seq (.w4 153196971685254866 295907245904700258 200347723985133758 204290164718245430) (.w4 46658641487140530 151508572838498550 13726322500767806 197666573612421362))) (.seq (.seq (.w4 206641454184080358 81003463433324674 143065775280297534 83670766918509542) (.w4 81032153759549714 213291797599688433 217653010504812802 116748148471040254)) (.seq (.w4 79168318350100754 76493142126823558 83811714866415738 200627395133114698) (.seq (.w4 143068528354858546 323348844255972418 139127831516844003 289190222181504570) (.w4 150668305364225337 153196971685249734 294924437221090146 153337859638759266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 13159374056787986 152915904772505998 135886698790983230 290697944569024294) (.w4 223390246248841934 3309154236963294 217936388160299090 108729436012487474)) (.seq (.w4 46658624476745558 284227648097326670 143767701779580570 114351719992334386) (.w4 82687507208539422 201471837243113566 46660716125820518 317015540104140366))) (.seq (.seq (.w4 114357187267071026 116182479681820494 138699112018545614 137996386616942838) (.w4 201471867308152382 201049633369429606 2752684397008630 156297272299947226)) (.seq (.w4 137993208407464794 3348646604645194 118714483131351841 76070938253135010) (.w4 271696214574698658 153903962111807570 135886698794525514 272157249474076742)))) (.seq (.seq (.seq (.w4 290702308097991701 81700433492386790 85359698422205602 145988986820298870) (.w4 295768402523136086 81841175294052550 142605231305856566 97329647745570046)) (.seq (.w4 361569716870058 3731276713100582 197812718234305982 193590318936432170) (.w4 204290164719425082 290697429130876594 206819874686051302 28227737577299510))) (.seq (.seq (.w4 118714483131353278 76211667151555746 81700609589708914 138705099296411714) (.w4 200339915707058478 290697429130876486 318664960201139174 76073060030293202)) (.seq (.w4 2752651253974310 51722545317609578 317019484138964178 142361877379096658) (.seq (.w4 317855718517182502 46660716020045482 200912632585326830 261849701462605919) (.w4 361011470337298 56795846782421114 81989566326964302 271699757886932414)))))) (.seq (.seq (.seq (.seq (.w4 193590318936433458 152071484128301070 317861778767550006 135888283637323434) (.w4 323353250893333806 189090540619798094 2753278090874870 51722545542798234)) (.seq (.w4 293797798560335058 193590318936432586 273814458212093906 85079426001869794) (.w4 75930196510312650 83670977378060410 200627395081207902 201753307924731442))) (.seq (.seq (.w4 204286694493853290 152490492541212338 46695793128841286 117588570286400533) (.w4 293799203061960550 317015541307346910 79026704718956814 113788808470793518)) (.seq (.w4 120967554246838382 200486653350057526 323353250939213406 272120277153846862) (.seq (.w4 144613900646160434 135886406780260210 154285871608960618 135890349462717218) (.w4 272157249474076742 145735084692546401 85365591141716006 77620197419583686))))) (.seq (.seq (.seq (.w4 81700609584597110 290697936091023546 73961963396735974 142926583923541294) (.w4 78643181397544726 143913047763655577 244681798216388562 79167433617901842)) (.seq (.w4 76352404638468214 83670977378060614 199923724870944954 290697935982892610) (.w4 73961963396735974 142926583923541294 78643181397544726 110418539072528637))) (.seq (.seq (.w4 156438911821488946 74663636447334390 54255966342023222 251150293679932718) (.w4 292241796162064350 207523557838753234 152771314827071738 200203224160472870)) (.seq (.w4 135927097254549058 271699758097964693 193590314550502242 145597701408367630) (.seq (.w4 204427436277174214 56506554694047310 212474193182722 61439482657341858) (.w4 271277545632899938 193308843991044226 291718110932181090 0))))))))
def a21 : List (Nat × Nat) := [(1841,560827714006753750321557359371103368642588),(575,124829560769458201085214744),(1016,562188843474427588565727644103047079247896),(2054,2810094001818107936290934330271682397712285741),(980,4594296552745625797336885822720684347598536728),(1015,80256318919592906320173451277962018840),(965,131955220963345),(1404,393408290919714308235406505856085078016016),(2072,14412578694311268207300103972671422068123399062196758000414377108215971870)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141797712041414689 197668080943567174 292247629010896402 357975087845214) (.w4 14566332244885926 270013279104960019 46242175814800886 145317364634424698)) (.seq (.w4 317860365668913426 138424238487443118 14847815946019814 44825334570354246) (.w4 142743451770880006 83530188400960306 120967554246838382 200203322982996962))) (.seq (.seq (.w4 323348603867436650 217937904334969475 138034423066336870 203303408862436893) (.w4 47223657259272154 213285942001666 19642385527832994 269871420392411158)) (.seq (.w4 292242814352557754 59608457685438302 19352004053604995 225256369762408146) (.w4 267758992423985786 317861722968888822 46515464521193134 200912632443510898)))) (.seq (.seq (.seq (.w4 199360744732662403 317857436435028610 44827069750640642 494541875511302) (.w4 59463758928249258 199395920634515734 198129244453410293 324754243608711117)) (.seq (.w4 138419002865027182 137432612160964583 76213818992824246 197809037587063418) (.w4 71150464862326610 197667960912942626 200200745794077994 152495303074059882))) (.seq (.seq (.w4 56512232941625458 213285942001666 14988557602062754 14746398825054618) (.w4 54716120313958441 49752242024947021 49899493773252026 195695930820464926)) (.seq (.w4 14566332236235170 135886698794254746 200912632443510898 271694269176119715) (.seq (.w4 56934350837454342 135604815745974866 251150263580557326 120833104563996978) (.w4 76217405452388674 81840372346980466 153901148785019154 200627403679668274)))))) (.seq (.seq (.seq (.seq (.w4 204149427231069754 195699710438741678 323348603868874258 60596084222563918) (.w4 142079264358342738 195696995876016462 135891745241368082 292241843442618146)) (.seq (.w4 152495199999954782 3027679508858379 145597701567226722 46236411860815814) (.w4 200912632443510898 204430902200049194 271280014098010350 44685529089900558))) (.seq (.seq (.w4 193449577072105062 317861525431059674 324761479519246002 311523789963724454) (.w4 323348603868874018 193592706707822158 81665087103378250 82974423876963958)) (.seq (.w4 318709953118932894 200341973021163606 317861525431064134 80433906721593010) (.seq (.w4 81848575503043314 311532105014640726 108724144440807330 138424238489933578) (.w4 271695055044420582 108761132862608766 155587486027159073 108721086551097358))))) (.seq (.seq (.seq (.w4 193592706670990834 52288123905319754 200912632443510898 223428817034121454) (.w4 47641351419664606 271694269176121339 56934350796953094 150802411353997906)) (.seq (.w4 82687412738395118 251149636706307954 117729363656640158 76219075975515498) (.w4 81700609816201330 154182237126199370 153762356919996694 136305853103149006))) (.seq (.seq (.w4 200627395133112738 201894084068972090 204427436171273034 207101547170697454) (.w4 323348603868880966 248196596231149134 54436457819473698 271695669105466781)) (.seq (.w4 231484222593112498 210194713873554693 247495203625050978 200065175416019378) (.seq (.w4 201471824357824098 138424191242671718 11330787426116582 139120667244561978) (.w4 152493765249271498 110413267983246154 11333604846405990 85364951328034578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120825502526671086 324894813369077882 154182237158967574 200063032151838786) (.w4 201894045413086790 138424238423609582 291436309579768806 225673343316067029)) (.seq (.w4 299004170676280622 60588276918066718 633320845545330 44685529274056710) (.w4 269027923367895434 74663052329951894 193449577072236202 271693809357489442))) (.seq (.seq (.w4 269201869587682686 68895761793487045 318701621033109398 59181941633127926) (.w4 120826383140330466 81702649694060666 143486351471879186 200066553966956478)) (.seq (.w4 201894084067792454 46238168547530410 200912632443510898 317861525431059674) (.seq (.w4 634719994353330 197808118337051562 120830798251761746 81702658283995258) (.w4 156293471502148626 68332807405113334 193590318918337754 14707456237707354))))) (.seq (.seq (.seq (.w4 204290164719425082 292245541502785202 14748383272177502 46233843371549501) (.w4 64255973032362291 47639654882673942 3026184810471506 156298891752441506)) (.seq (.w4 204144483668004906 292242805646626582 43705121501286238 317861525431058554) (.w4 140777117086848690 135604764143061210 45108325960582922 207101547230991934))) (.seq (.seq (.w4 193592706707817762 59463867500667722 263954737862582935 79769201419814458) (.w4 83531296483517077 251149739565451502 79727802236342130 201894084068972090)) (.seq (.w4 46238164333044554 323353298065491354 324761479369430606 117872085478481470) (.seq (.w4 292247499935385290 271699852636917598 272438831819855230 139120787755834669) (.w4 268598860362481666 318701869892044762 155589620691706894 43703433324994110)))))) (.seq (.seq (.seq (.seq (.w4 193308843731656234 204286694493853054 12881627117459122 292241843406438626) (.w4 272438724450783070 15983078727156845 22029636783375818 4293032620923818)) (.seq (.w4 20624761773432198 212332487968326 215682148731781122 318701861321250598) (.w4 46516018438546446 144893940952141750 317859807444799762 135886698794522286))) (.seq (.seq (.w4 292241843406438766 272438724450783070 146441675525918841 299842912432789070) (.w4 50457986801669842 146864059623999562 292242805737330278 193592706854233062)) (.seq (.w4 317405027253166922 318706306781872214 59471499576935834 148693561074978954) (.seq (.w4 193592706710184978 215687006470611786 12877722862689854 200912632586764706) (.w4 223038388394725214 205271899845232169 141936035533491478 271700526777700294))))) (.seq (.seq (.seq (.w4 272403990929409314 14707460530045310 152495307369027174 138424238567788310) (.w4 211282604478374886 201753453958603082 317861525431059746 219177803552434)) (.seq (.w4 211327030411203922 271695132346750566 264557532471956862 52292856813522909) (.w4 47221672918457314 264517688010154066 50462603954031894 142078826038757018))) (.seq (.seq (.w4 317861778767548350 292245541502785194 142115578191487974 45115244907400209) (.w4 47641080770265090 264519706447125838 74667136900210238 292242934566291098)) (.seq (.w4 59502904396948454 143632517506474849 43707204314664998 204430902200049194) (.seq (.w4 323348603868874138 325882135262107214 120970135522189042 58343967706646134) (.w4 197806542160462342 519 0 0))))))))
def a22 : List (Nat × Nat) := [(980,1010266069408217973392484909080),(1416,7707939632828075312391742664089692),(1407,106994547235385596592308258),(388,76169853609946073988309020),(105,102163529578531792655925325),(1390,2810220599487870912093185447719551710028562448),(1404,2810220600318800750439630818248616207840411662),(1980,824512498800133581172244062239),(502,3702250407429095830326975123563373685995864076),(510,48232364230729082103914338327281893541044453605435),(386,10668864398629391018978457827270690),(1644,280413940303260355062142766796397714096142),(2070,343044506874853607231879965287047395254296),(181,91880723694654925561987088),(76,2297254444803852789008997217830644459902173195),(1034,41875550155621778226489287885606739996),(566,87733591298502773607825327317966258255),(1532,60755643540918497668481040),(104,623994322949972424306688417825),(1935,2981831158845334082771661806477344),(1879,277694838568339046256225389421215856828448),(1009,41875550155621777009004190015892750368),(1912,23021327151004638511867390905451489714741849620496),(129,35340723531045227545030494793210287687075897020716370645440610407083040435239943753098438257062199307)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70728784860611829 324761480389132374 204286694385849914 193449577152712470) (.w4 193592706707817762 50459043362841418 200912632443510898 324896972658807110)) (.seq (.w4 10346355066700295 52284245619054454 2894320774218246 155589831075631138) (.w4 135888201889684962 200912632586765602 317861525431059674 14711403444639410))) (.seq (.seq (.w4 275358931517017950 278314832395175658 204282059931975930 43700401211250038) (.w4 204427109816664146 147186143516598599 201753222118187333 52288746630350114)) (.seq (.w4 200912632443510898 317861525431058550 281652800309892786 49760613041768122) (.w4 52285877494154770 156293527178514210 46241965155357006 152495199999959154)))) (.seq (.seq (.seq (.w4 50493798061510598 57076655768274201 58907523200779710 264656849041294578) (.w4 156293424009379922 204286694384144718 292242805646759286 43705121501286238)) (.seq (.w4 317861525431058554 270537407767975602 197808118581102538 317300679813701714) (.w4 201753294980186194 46238168547530410 193592706671117530 259283322190504778))) (.seq (.seq (.w4 197806542088117790 3032970863117558 145321367660725926 156297195088454458) (.w4 271695054989624730 193590314550494498 204427436171273034 138424238423609582)) (.seq (.w4 142110127877989350 56231655338089805 64528140558992702 74662657249314582) (.seq (.w4 63402829128042283 60595724400658038 58372653614829426 19352003980500637) (.w4 265648883557277226 197808200068964986 492587718215290 49892296770782770)))))) (.seq (.seq (.seq (.seq (.w4 200059780711259470 204427436171273034 293192896325420330 281547873183534862) (.w4 213291131859437890 147566621772155802 205555393200197922 237503988677809862)) (.seq (.w4 200064453767267850 201894054003021382 138421558427722570 200907186339385622) (.w4 210578538945380418 197386176460822758 47921129960833090 263957392282944842))) (.seq (.seq (.w4 57632858620495386 204141249425376814 98170980213921454 153898412953243770) (.w4 154179737481453638 323348603868874026 153760127999484770 271660296947830710)) (.seq (.w4 57637917980697338 318701861493479410 204430902154699790 74662657185746870) (.seq (.w4 153760402718525226 200911683140521926 152498936449278022 193865892403381863) (.w4 296613858254194222 59608689513399758 64530416934393522 50744735950246166))))) (.seq (.seq (.seq (.w4 154187786309542002 7108464200619598 35262345083686746 262694637359800214) (.w4 9085859719353742 323350536577818474 136306536142673578 47218812507586906)) (.seq (.w4 198089717814854850 314620353877968454 152495302825280974 315049158096036682) (.w4 317857320585598378 55839877127149234 120967240762196069 266775573690388330))) (.seq (.seq (.w4 4296739239952386 271703340099241518 200204993684642194 204427436277175914) (.w4 153906311332831302 200907233610237226 153446076609136330 251115548475588730)) (.seq (.w4 80294982752734570 135747576261452178 207527126951597626 269865513870923518) (.seq (.w4 302376192391054602 50738143075574510 54818714359603951 243414954419881738) (.w4 210341756272051846 205415965702168882 153479013676029258 324894358262716818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55811306999060466 57633550011409250 141512964097509162 142079186889806110) (.w4 204286694493847970 290697429130876594 200912632443510898 3592703748506019)) (.seq (.w4 139122376943672290 52290395896352834 200203314218862026 152495302968153706) (.w4 243517459316281622 45254182944966242 57915437162635702 492583399392850))) (.seq (.seq (.w4 323354079958475186 152490917659743918 55663899332354355 50033523779378090) (.w4 299036632023376178 8938357654757177 295625560645509858 286900227029016570)) (.seq (.w4 299003376186494754 106611020474554418 76211667185240302 139126671721041254) (.w4 200627395073352082 201894084068316730 207101547234272074 153896892611368710)))) (.seq (.seq (.seq (.w4 193870543949727018 135886363792577930 200912632443510898 45396075636493671) (.w4 138703243719409666 251149739565458502 201894036766262970 152490488306803530)) (.seq (.w4 154322137327902199 83813703415302270 196260951036855558 45671022417612646) (.w4 197813787693613066 144892571016437238 317861740112973158 46518436461876910))) (.seq (.seq (.w4 210338097101476114 138424238423609270 146405856456942566 98168927174992030) (.w4 80574808501455070 83670977371506798 152495225655334470 138424191245293322)) (.seq (.w4 135747438716330982 251431420742240587 288304990599060450 494305698448906) (.seq (.w4 211319037477322754 324754277970022246 200064453717986330 317861778767550022) (.w4 292246086864933142 80613527822471006 76211804590645149 302378739540495726)))))) (.seq (.seq (.seq (.seq (.w4 205549655176056606 200064758638120722 14716767904798266 46517886824157462) (.w4 323348603868877074 215648700682671694 302623244282429562 318707105630455490)) (.seq (.w4 150804464627425750 200062027225045986 201049736448644666 323348603867436790) (.w4 271695140943761686 302695806867678026 128288686988665697 110271840327371798))) (.seq (.seq (.w4 60873673269649618 323350536518438778 317863909071982870 231447332061943474) (.w4 300162531930219338 118575377926133637 201615688467025054 323348603867436646)) (.seq (.w4 204430902272794962 302697284289368302 251155061078429341 75931562307423918) (.seq (.w4 295622562582169714 110277058588511258 139402339933032146 148411841195221330) (.w4 201753299336108018 323348603867436650 80578343281037590 152495307369029162))))) (.seq (.seq (.seq (.w4 3592703748509563 146441602311724002 52144835309539618 61159597837452734) (.w4 271696180268568382 317861778767547750 135886698794522286 14716935349411954)) (.seq (.w4 120723711845929234 216528819998891105 22730141669072050 38773738535321610) (.w4 150808441741968098 295482602516975766 113511190591906362 116463963257244626))) (.seq (.seq (.w4 85078137506433134 110411143040928118 52288446038352914 200625526826927550) (.w4 200768145506244194 204145888177886814 138421631439148718 154041499737853842)) (.seq (.w4 271696180325847330 205305464925791050 209497872628649117 318703231495250958) (.seq (.w4 200912005271326818 137440025195257926 295341534298939807 118434631806688190) (.w4 113507105859112298 123178142 0 0))))))))
def a23 : List (Nat × Nat) := [(129,594271974500649590278121717790),(2129,32155333275724668053242839124511773303949593141277),(2254,33898295716246559340827662943915343901),(458,913667453450708553023162540064),(354,384654080240978260459148637598626900131052781484376095),(396,2810174312112301375160164636922140474860625949),(1090,280417097219742913574643033031357397065739),(104,76171182000729055701500051),(1494,4178674088584131622442450159239173),(594,8377145258359969061267800720539663),(572,497710231887217860190813675531),(2132,2297176862750364102455863620868268943678226443),(857,4868288396928230077924929738211360),(1458,191585054900126776739717040103146351392064691329171460),(2151,18481350843769894329382509192120505745273148924637416434049071),(939,22548918899779570437152638222228200385443848008159331588751486)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201753299336105645 290239921743533674 150809944861114642 295627591984548890) (.w4 148411841249218222 260298179030751218 148556560069625622 323348603867436598)) (.seq (.w4 154320075600105750 317863908959917646 290239075589756594 150809944861114642) (.w4 295627591984548890 136307253314522798 104499451467993210 200066631206508234))) (.seq (.seq (.w4 290697935985386314 141516241389162334 104538900685459738 144898059728789337) (.w4 109005787085479886 295627592011811862 110274404290727598 204290164659260134)) (.seq (.w4 323348603867435246 200907474190668054 144898837343929743 108863773835469666) (.w4 153906143888083954 150104930384650983 143204897770644322 243127466563013362)))) (.seq (.seq (.seq (.w4 138425020086426314 8946426766004502 263681410689601558 241298643693015230) (.w4 323354079684141798 191618787132774058 200907293727200586 288863984769475303)) (.seq (.w4 150809944861122510 138137128424639514 191618787132777290 110413027721319754) (.w4 148413915908479690 27065525803098062 71221355813546 197807332332471878))) (.seq (.seq (.w4 139123609436491926 295485007848481338 106470407583112162 113788580836085098) (.w4 210333703474711710 104503437175494026 301954538415132962 200205199773732762)) (.seq (.w4 204290164719425098 323348603868877038 153901135782023058 120721727614816182) (.seq (.w4 324755897121448801 38783093247510218 150101000445300758 310964082590548350) (.w4 81842743141668914 76212599166405926 113508256910477422 200768145506634910)))))) (.seq (.seq (.seq (.seq (.w4 152495303074059878 153906311332831302 38814493623259062 144892613765176009) (.w4 133489900707057730 138143673990814411 25966893407863622 150801012407078750)) (.seq (.w4 27945881308569806 139687993821822978 251155456333385586 76494512249703990) (.w4 217934494023223410 200768136916701158 133494204547798634 215645844574507290))) (.seq (.seq (.w4 38774004835097290 204286316419421578 200907465600733422 45956663547823183) (.w4 23153234537946722 153474903229536478 150104474887061954 20479003274711190)) (.seq (.w4 103797039447081446 137434660652257102 243132152349795170 61153765445012622) (.w4 215684622875954242 317856010452537410 153906311332831302 133490927378829238)))) (.seq (.seq (.seq (.w4 260261969095231730 25972047486460318 266767911351027478 200907461469996746) (.w4 27975649729119530 138418315639852169 23996439922773131 238340669686480906)) (.seq (.w4 27942445322147318 112946363692155402 139123609436491650 295487846819372110) (.w4 90426643148643298 76352421860019154 81700613885200498 103798267994246046))) (.seq (.seq (.w4 200768136916047430 207383022211110506 154041254913184022 38781469551302222) (.w4 103833735821599562 34692252607644225 305759698907366046 135602999082820450)) (.seq (.w4 293791373122151438 215684622880416786 12877890493026370 295485007845986494) (.seq (.w4 85079426001997354 89301185588431414 76352404638599490 113930460820736114) (.w4 205268085731691678 200625990528343594 201753316514928186 201049835235255114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 323348603867436806 152490488251486486 207418004673203922 138696809858795049) (.w4 109003708153792010 324895861581219530 13444899252277270 217936246305390818)) (.seq (.w4 79167433583827938 75930200770153834 113508256910477434 200627403642309798) (.w4 290702982569596474 141516241389162334 200907474200888618 153441463865385350))) (.seq (.seq (.w4 66928031097492994 56506730850621554 64246665581887502 240733224090404634) (.w4 113233035472736078 110411886369381118 7952078397837334 204427436277170542)) (.seq (.w4 46519871110582110 61159653673078482 215969635659780334 223993438901437086) (.w4 138841675067365810 110408669410037534 201753307874656666 323348603867436718)))) (.seq (.seq (.seq (.w4 85360909620282666 295482958935689334 14994665172700114 139120667244561978) (.w4 81700433532623842 154321072031078450 61156548469395382 200907461367112070)) (.seq (.w4 318671450005639406 223991510461128006 4434422980745650 56090479863858638) (.w4 139123609347358734 80433886453113038 76070938293373906 139970083002321174))) (.seq (.seq (.w4 200627395074393802 201894054003021362 207101547234403146 153906311332831302) (.w4 154323309622005686 79171166115403342 295622420877448967 207383271267172714)) (.seq (.w4 200907083360569546 265221508558655779 256495732599750670 150807281976018014) (.seq (.w4 120832915667491810 324754075880725482 217936422463146262 148408074472065766) (.w4 201894036823021554 201049736450745162 323348603867436790 46519871099048214)))))) (.seq (.seq (.seq (.seq (.w4 52145097077886870 299247614874292514 63830406078732986 274511492591453742) (.w4 277465760105693186 138697514489421082 326731805245245638 81842176233244790)) (.seq (.w4 39764991352183218 136304650473504894 207527126949762614 46518058634385150) (.w4 52145097077886870 148411871353311522 292241843537120614 135888176374026078))) (.seq (.seq (.w4 56508062495703407 14566787458859022 271696180387152287 63965194919155826) (.w4 204290164584030210 46518436574729906 152498936449278066 220225116113011358)) (.seq (.w4 82689263818579337 55529737525861378 51300513224530142 14425835427135490) (.seq (.w4 324761480355316126 200627403663281178 153900723722199882 60871220762316726) (.w4 148412335211480522 292241843537120614 135888176374026078 56090723489907054))))) (.seq (.seq (.seq (.w4 231450829042162554 139123149875643914 325040893990997042 76213037246122222) (.w4 217934494022961266 146437801297772926 60870555137278318 120687105827080246)) (.seq (.w4 153760402706728234 317861778767550006 290697429130876590 200912632443510898) (.w4 58906602932240802 200207081102839666 193449577072108518 193592706671117530))) (.seq (.seq (.w4 261037510314500938 261003760457025549 212551619774518 45810067560269070) (.w4 52144650336404742 193592706707818198 73293700848493386 9368769231523873)) (.seq (.w4 49752808860753558 155589620802196982 47359670270363682 45248491928356090) (.seq (.w4 204145883699021526 193449577008535214 193592706707817762 152490660108772170) (.w4 1880250851442 0 0 0))))))))
def a24 : List (Nat × Nat) := [(939,5006865788588126306194677265241090325369479294),(802,1109271655860864836063565447313),(857,72543150140765757529808972),(520,62265103624930354698756143),(437,39881018555066120103197643638313648175)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61613966894499541 299287381055967213 266066543232616722 151083190729778070) (.w4 49759388714082038 48626316254977358 4159012254188874 155589620694843910)) (.seq (.w4 135888279342224998 14715938980697682 43700401211250038 204430902200049194) (.w4 138424238439073226 120684275500000230 118439562331325799 76070929897294194))) (.seq (.seq (.w4 200486674712824038 76078788613740134 141234371272838190 318710082104659882) (.w4 56787587330679306 197810682558218358 200201184113925410 207101547234399914)) (.seq (.w4 138424191245030994 43704893746914278 204430902200049194 69068440812065006) (.w4 44685812612531441 218214989670973454 201753067398956402 43700401211250350)))) (.seq (.seq (.seq (.w4 204430902200049194 7952107431363974 501091738649002 262272966335996738) (.w4 49752808993921638 290699413451642426 193449577183121246 193592706707817762)) (.seq (.w4 73959141606499146 140915518112990914 85361480996686046 135741434295160110) (.w4 64253919852431114 47647304177880430 291123550003725962 200486661939988394))) (.seq (.seq (.w4 135888275045160550 14715938980960010 43700401211250038 204430902200049194) (.w4 73961233122526666 200912632443510898 60908801728120514 148838602284535889)) (.seq (.w4 48627059288772546 46236411846395606 200912632443510898 317861525431059674) (.seq (.w4 61611518604023474 291926220508565585 151232157326704738 295627591984548890) (.w4 48628961906462382 290699387585367102 271695055158447966 152495307369026942)))))) (.seq (.seq (.seq (.seq (.w4 36627037839757010 296463839324209338 8796181326135590 276095923173787038) (.w4 63551327571613853 23573621657764466 145462105149081250 63824835390283430)) (.seq (.w4 2041030755288098 211108380475410 45529962652566810 193449783089110646) (.w4 323348603868874018 135886376522290766 317861525431058554 152493610617870002))) (.seq (.seq (.w4 16396588524736838 221732619680810766 70388090734358 45529962652696582) (.w4 156114445175292574 272264271449230862 131804675915847278 113508699298270354)) (.seq (.w4 75934280989085298 85079365908891762 3591389446867318 45396213162648126) (.seq (.w4 324761480389001302 200627403671931930 201753337989764706 193449989386081898) (.w4 323348603868874018 4296567212021326 204430902200049194 155589947112490698))))) (.seq (.seq (.seq (.w4 3449466613468226 140248590207094722 145489257830351266 106892705899940225) (.w4 151230804551733098 137150505887794442 200768145506637366 61150569727595898)) (.seq (.w4 147003676133888134 317861525431058514 113614880618518194 108870568569669746) (.w4 145456349734708066 3449466613468226 135886376676429522 46232713879429190))) (.seq (.seq (.w4 323348603868876134 140281970708387406 331655693188271261 108870315059126342) (.w4 45918615366083598 51722768835346450 44545212779402742 4300570080904438)) (.seq (.w4 204145832300712078 46238168537306798 271693809363911898 152495307369026942) (.seq (.w4 80298736721233179 331650900004767938 207101547230336566 324761622196199494) (.w4 98588013035424499 323348603868881934 61576334103615054 293793807369605010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 248614570807729810 78885962936288498 331647893527659766 136165064027217250) (.w4 200486653350057526 200908998962386534 193312808072323142 4293827025245562)) (.seq (.w4 204430902200049194 2924956611839690 85220167940645021 199923724870944962) (.w4 78922706458973762 141236106158218637 251155065380212594 83390649179120794))) (.seq (.seq (.w4 200768136916702774 204286694493853290 295445718402924666 120968181312064470) (.w4 18647723883437574 197807929434900106 140950190424661622 2887663350253762)) (.seq (.w4 141098516867778250 200205199753154494 204286694385849930 193303389350858518) (.w4 138424238340117882 271695055044420582 152495307369026942 98626074957253990)))) (.seq (.seq (.seq (.w4 120967240762196069 138839128076783526 45395676417953650 4294359580082482) (.w4 141797325503006370 204286694385849914 292242805646757654 43705121501286238)) (.seq (.w4 193592706963931222 141129170235761482 45108325702894833 263961532493529102) (.w4 61151158107440394 193449577072101026 4292585777333538 61191861682773546))) (.seq (.seq (.w4 3596470393179501 291119976590937154 200203314218862030 292246048462935658) (.w4 23614845038563166 44685598016609613 266769298599510022 46238164252427526)) (.seq (.w4 204427109816665306 56789644619973895 61440797991180470 4298397017638150) (.seq (.w4 61473336659484202 255659708632472733 113507324911095886 145313773932577046) (.w4 270711803798429294 636602475282494 56789318301319178 194859936952032686)))))) (.seq (.seq (.seq (.seq (.w4 61151158154626710 200627394950529526 204286694384801346 292242805646754210) (.w4 43705121501286238 193592706963931222 141093985863672650 120684275443501810)) (.seq (.w4 139126925149245355 197810815588042866 209770951026215286 44688608581454914) (.w4 222580480509280374 200627394992865586 201753316514928186 193592706847282862))) (.seq (.seq (.w4 192639090973811530 76213806052480841 45250794157047926 291119740294601698) (.w4 200486661939991906 193592706854229610 192639090973811530 251146157610700141)) (.seq (.w4 291119950821133378 192603489847674318 200203383028647586 323348603868878442) (.seq (.w4 318700134853056078 317861525431061234 141128199524783794 141094093104418957) (.w4 152498768908460898 200912632443510898 98626074957253990 291084806350508121))))) (.seq (.seq (.seq (.w4 4152084513621690 193592706669938126 142184354445072050 72840748177264730) (.w4 269021068532581622 109005645188892062 324896527265373930 204286694385715942)) (.seq (.w4 323348603867436622 43700401211250038 204430902200049194 98202947731132654) (.w4 140812094211170021 85358147907297438 83530072418879686 201753307925122210))) (.seq (.seq (.w4 271703589086240838 152495307369026942 67766471942705062 291121531446822478) (.w4 116463963333922674 110270817997359222 3027679344660622 201894084068972130)) (.seq (.w4 206819874686047918 317861525431063930 113894809407002290 110275813018372218) (.seq (.w4 97745507948891858 301530457774918363 149121279685232030 98174124172316618) (.w4 98207874121406054 0 0 0))))))))
def a25 : List (Nat × Nat) := [(2337,545854957920321836628798934597663852019742),(437,72543150140765757529809023),(345,60755643667058326542114846),(1961,15870266574494608632483610273446549373390153531387860725383179),(322,2053723629977234615437325678182980571653412006273799520267),(996,72543150140765757529809011),(560,1346946470189234430999130169488),(592,222978674355599518584684831816568772715791319321888239616807534603),(434,21924821814418318032489695088853473455841036574754),(321,2297254444803791941780186373499837061747818508),(436,280426567969207928433275263440498809126924),(700,72543150140765758469439635),(1046,628934295600640237975297310750),(1002,34231758785305213358534509997100122143),(694,5172640908858150531087628732989587),(697,104088509146497050005128152830200611447743297329076791819347476484)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 204430902200044261 50603284371837166 278452447303897122 4155791325077714) (.w4 133492872902938402 141802054126993926 140247915898538726 193585826382546646)) (.seq (.w4 290702200711220582 204431069819506526 138456635361923310 222578070916367613) (.seq (.w4 251150293816382966 209771827067161962 261287438638841942 59747369691846010) (.w4 141379725694144726 200486661939990750 204290332331153002 200906911560177330)))) (.seq (.seq (.w4 67766471952928606 291121531446822478 263924768783013550 302093020948530494) (.w4 222578187021911830 193309170161746626 204427109816664150 125750086299326123)) (.seq (.w4 34274330918716578 211321949457682330 42159628877760038 31032627064931894) (.seq (.w4 51722545294411430 197813332511752594 137433148957335634 332923219866095474) (.w4 81561431332428734 120825502526671078 85641083164756094 111681598738073970))))) (.seq (.seq (.seq (.w4 3032085986478254 193590318708366890 200486661939992118 204427436277175914) (.w4 137152966819386958 251011724078452590 200062555239424246 200205178374264390)) (.seq (.w4 296925071626409566 56506731002402293 41870684833513478 147564203857347730) (.seq (.w4 139121998810251666 332923219838048306 106470356000644066 76070929703438494) (.w4 111681598738073970 146438114765768878 200627395083309330 317861778767812154)))) (.seq (.seq (.w4 207101345373951662 20587340673519418 41173126349129714 147845777358521202) (.w4 273807775180849554 251156207980453846 77619974045370638 85078133211336042)) (.seq (.w4 3032257782155638 24842471017481434 155589779723191970 200062821638806362) (.seq (.w4 201894045413086790 137154813658473290 141515876205891663 61682532821045182) (.w4 56795979655218914 204284710037689846 294040082980736830 200768149755464786)))))) (.seq (.seq (.seq (.seq (.w4 136305406679486663 278737709262405718 224688549203743054 80434728105222106) (.w4 202454568578779254 3025982831926242 46238495027823834 200064247604647290)) (.seq (.w4 204290164719425082 201049822353233586 13301288357664502 138421450995339342) (.seq (.w4 206853560069459734 56794789949276749 63404087671726550 64529957363065466) (.w4 138984504197063498 59639814963660074 137149294704793889 191936606110946618)))) (.seq (.seq (.w4 200064754334113957 200205178374264390 191655431791121994 288310221797660149) (.w4 492604884846370 42333033807283386 154041740183413681 136030013105834958)) (.seq (.w4 267618748872201542 199923754935719958 317861774473762362 52288136727564094) (.seq (.w4 498433280508282 56787587300394578 83812853054603619 138134890722301254) (.w4 205553602453767314 54962222076068194 494288518456346 56934230578364426))))) (.seq (.seq (.seq (.w4 200345851534181966 204290332331152966 46514145824542574 52323316747272898) (.w4 106329695816452413 210197286585830402 70384068142106 271695669097463926)) (.seq (.w4 200345735466654614 199923754936243766 317861774473762362 154180222786541234) (.seq (.w4 136163926001387166 191618228831424287 80434728052006874 120965823375015942) (.w4 60589290709649162 200203232615010162 137155002639914602 42292021180698910)))) (.seq (.seq (.w4 153757125538023522 154006183448221262 217935095271329270 88174357960526670) (.seq (.w4 210195658792439978 310122531019891306 42295800831345658 24842471000183070) (.w4 200064651294737706 200486661939336802 317861774473762378 200907091943555450))) (.seq (.w4 151930772403195742 35817959416567375 3026262003484062 278171595191255127) (.seq (.w4 82690939010619458 83249920288951686 106330430255859834 132513358376149158) (.w4 110974200436034858 201612574731473098 6128031569466 0)))))))
def a26 : List (Nat × Nat) := [(983,8855365007417695010963),(1079,5172608722417129030127439980265517),(1581,4137893842118806109419130136576012),(1450,39880977767391105818375690004633853986),(1043,190835578535968906934677010826025890316853860263772176),(1007,4868283428845766306922948599324688),(997,190835121872435954686553866307080202850684964119502862),(1073,8965456470707487187321815825252410),(267,200104975155188916724181604051864103534603),(423,326695499344106957695153528575043750436896),(1363,6085460726003823269364703307251717),(1361,8965456470706159021748508737241146),(300,53340141426121734413407865002191593506),(1427,42374010654041121014803988321690984493),(21,21269615559047116921627166180532002827),(1426,104913621866765621706015148485613441361088870856788055145482502172)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 38 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d4325c6468c6f187e2dec5400a7e14e229a85318a0e13c424ac48d891911b41fe03e206be0b6815dc29f053a0a461428277047c07940f101de036506a40d441a68330058c0a900ff01cb039407180df81940276042c06d0047007800ec00d801a else 0x286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f7) else (if page < 3 then 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437 else 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477)) else (if page < 6 then (if page < 5 then 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7 else 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7) else (if page < 7 then 0x2aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537 else (if page < 8 then 0x2b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc1577 else 0x2bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7456e4adc15b7)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f8 else 0x2cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316442c865908b2096402c7e58f8b1e963c2c7658e8b1c9638) else (if page < 12 then 0x2d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d1679 else (if page < 13 then 0x2df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b9 else 0x2e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f9))) else (if page < 16 then (if page < 15 then 0x2ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d1739 else 0x2f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd1779) else (if page < 17 then 0x2ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b9 else (if page < 18 then 0x307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f9 else 0x30f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d1879 else 0x31f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9) else (if page < 22 then 0x327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f9 else 0x32f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939)) else (if page < 25 then (if page < 24 then 0x337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd1979 else 0x33f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9) else (if page < 26 then 0x347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f9 else (if page < 27 then 0x34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39 else 0x35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba else 0x36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa) else (if page < 31 then 0x36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a else (if page < 32 then 0x37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a else 0x37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba))) else (if page < 35 then (if page < 34 then 0x387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa else 0x38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389c7134e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a) else (if page < 36 then 0x397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c else (if page < 37 then 0x39fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e761ceb39d473a4e741ce739cc7394e721ce339c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a730ce611cc1398072fce5f1cbd else 0x3a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d00)))))) else (if page < 57 then (if page < 47 then (if page < 42 then (if page < 40 then (if page < 39 then 0x3b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d41 else 0x3b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b52769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d81) else (if page < 41 then 0x3c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc2 else 0x3c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e03)) else (if page < 44 then (if page < 43 then 0x3d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e45 else 0x3d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e85) else (if page < 45 then 0x3e107c1cf829f043e067c08f809eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed63daa7b50f699ed23da27b40f679ecd3d987b2cf651ec93d907b1cf631ec5 else (if page < 46 then 0x3e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f09 else 0x3f127e20fc39f863f0a7e10fc19f823f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f49)))) else (if page < 52 then (if page < 49 then (if page < 48 then 0x3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a else 0x40188029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc) else (if page < 50 then 0x409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a0254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d else (if page < 51 then 0x411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e else 0x419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e))) else (if page < 54 then (if page < 53 then 0x421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce else 0x42a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426684c9098212f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f) else (if page < 55 then 0x4320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a92151 else (if page < 56 then 0x43a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c92191 else 0x44228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d1))))) else (if page < 67 then (if page < 62 then (if page < 59 then (if page < 58 then 0x44a48945128224f449c8935126224b449489251242247448c891512222434484890511fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a212 else 0x45288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd138a27044de89b9136a26b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a2253) else (if page < 60 then 0x45a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b2295 else (if page < 61 then 0x462c8c5518a231346248c45188230f461c8c35186230b46148c251842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8116fa2de45ba8b7116da2d945b08b5d16b22d5 else 0x46ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317))) else (if page < 64 then (if page < 63 then 0x472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a36f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac2357 else 0x47ba8f711eda3da47b28f611eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e223c347848f051e023bf477c8ef51de23ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247408e7d1cea39c47368e691cca398) else (if page < 65 then 0x483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de else (if page < 66 then 0x48bc917522e245b48b4916522ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a4424882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e else 0x4940927d24f249d4938926d24d24994930925d24b24954928924d24924914920923d247248c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9195232246348c49185230245f)))) else (if page < 72 then (if page < 69 then (if page < 68 then 0x49c8938d27124e149c0937d26f24dd49b8936d26d24d949ae935926aa4d449a6934926824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d1259a4b2496292c1257a4ae495a92b1255a4aa4952929d25324a54948928d25124a1 else 0x4a4e9499292a5244a469485290251f4a3c947528e251b4a34946528ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e093bd27724ed49d893ad27524e949d0939d27324e5) else (if page < 70 then 0x4ace95992b2a5644ac695892b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a528 else (if page < 71 then 0x4b50969d2d325a54b48968d2d125a14b40967d2cf259d4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c525884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a568 else 0x4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d525a9))) else (if page < 74 then (if page < 73 then 0x4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42987d30f261d4c38986d30ca6174c2c985530a26134c249845308260f4c1c9835306260b4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb else 0x4cf299e133ba6754ce899c5338266f4cda99ad33526684cce9999332a6644cc69989330a6604cbe997932ea65c4cb4996532c26574cac995532a26534ca49945328264f4c9c9935325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98ed31d26394c7098dd31b26344c6498c1317a62e) else (if page < 75 then 0x5dc4bce13df300f5f069fb57b6af8559faac7961aaaf25dcca2d966ca8f65cc4b8c546728c95efcbaf56ab2b155662a6ed6eeaff64f84a611461ade75a38c0bd7af28285304b6056e9ae9054c4a6257fc29905f9aa531526aea46058b389387adf86072c0f1816b03b4d1a9a29344a6874d0c9a11341a67f else (if page < 76 then 0x51fca861550af4a5670a20942c28c05f88bd1d3bbae4d5d0ab3c949627424f56b58943c28f45d64b1c93afa87a58eab1f95652abb55dabbf157729355c4ea4957742cef5f8ebb0148daa6a5a22ae1563da7a15df29eb151e27bd5c74a7d5781aa305e0eaa7140a2fee5a5ca3b94c428f853caa82d4b42ee4 else 0xb221385ac895044b11d624a89d5002ac9d56daae55612b281691ab2d559aab8158628aa506ea2a14a329265070ba7d427b017)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9974 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9974)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 27, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4891) : wantedMask i=outRhs i := by
  by_cases he0_38 : i<2432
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
    · by_cases he19_28 : i<1792
      · by_cases he19_23 : i<1472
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
            · by_cases he26_27 : i<1728
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
      · by_cases he28_33 : i<2112
        · by_cases he28_30 : i<1920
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
  · by_cases he38_57 : i<3648
    · by_cases he38_47 : i<3008
      · by_cases he38_42 : i<2688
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
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases he44_45 : i<2880
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · by_cases he45_46 : i<2944
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
      · by_cases he47_52 : i<3328
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
    · by_cases he57_67 : i<4288
      · by_cases he57_62 : i<3968
        · by_cases he57_59 : i<3776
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
        · by_cases he62_64 : i<4096
          · by_cases he62_63 : i<4032
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
          · by_cases he64_65 : i<4160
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
      · by_cases he67_72 : i<4608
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
            · by_cases he75_76 : i<4864
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2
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
