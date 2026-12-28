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
def prevDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3400cf03380c803180c502c40ae02b00a702940a2028409a0254094024c0920244090023808b0224088021c086020406f01b406c01ac06a019c065017c05e017405b01640570154054013c0480114043010803d00f003b00bc02e00b002b00a00260094024006c01a00640180058014 else 0x5dc17605d017305c816c05ac164058815f0578157054414d053014b0514144050c141050013e04ec13a04e013504c413004bc12e04b412c04a81270494124048c11d044010f043410c042c10a0424108041810304040f503a80e8039c0e603700db03680d9035c0d603540d403480d1) else (if page < 3 then 0x7c01ef07b81ed07b01eb07a81e907a01e707941e4078c1e007681d907601d1072c1ca07241c8071c1c607141c4070c1c207041c006fc1be06f41bc06e01b606c81b106c01af06b81ac069c1a4068c1a2068019a06601970654194064c192064418e063418c062c1850610182060417d else 0xa582950a502930a4828e0a3428109c026f09b826d09b026b09a826909a02670994263098825f096c258095c25308fc23e08ec23908e023408cc23008bc225088021f087421b08642180858211082c203080820108001ff07f81fd07f01fb07e81f907e01f707d81f507d01f307c81f1)) else (if page < 6 then (if page < 5 then 0xc0c3020c043000bf82fd0bf02fb0be82f90ba42e60b8c2df0b742da0b5c2d50b502d30b482d10b402cf0b382cd0b302cb0b282c90b202c70b182c50af82b70ad82b50ad02b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a20a842a00a7c29e0a7429c0a60297 else 0xff03fb0fe83f90fe03f70fd83f50fc43f00fa83e90f983e40f8c3da0f643d80f583d00f2c3c90f203c70f103c30f083b80ec83b10eac3aa0e5038a0e1c3860de83790de03770dd83750dd03710db83690da033e0cf43370ca03270c983250c903180c5c3160c543140c4c3060c14304) else (if page < 7 then 0x12ec4ba12e44b812d84b512cc4b212c04af12b448e123448c122c489120c47e11f447c11ec47a11e447811d847511d046d117845c116c45a11644581150451113c44e113444c112c44a112444811184451110443110843910d843410c842c10ac420107841b105840c102c40a1024408 else 0x160057715d856d15b056b1548550153854d151854014f853c14e853814b052b14a05231488520147c51d146c519145c515144850f143850d143050b14285091420505141050313f84f013b84ed13b04eb13a84e913a04e713904e313884d613404cc132c4ca13244c113004be12f44bc))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x195c6561954654194c652194464a192464818d063218c463018bc62e18a4628189c626189461b1868618185c615183460c182060017f45fa17e45f417805dd17605d717545d217445d017205c517105c317085bf16ec5b516d05b316c85b116b85ac16a85a916a059e163c58e1614581 else 0x1d7c7591d5c7331cc87311cb872a1ca47281c9c7251c907231c887211c8071f1c7871d1c7071b1c687191c607161c547141c4c7121c4470e1c2c70a1c1c6fb1bc86f11bc06ef1bb86ed1b9c6e51ad86b51ad06b31ac86b11ac06ac1aac6aa19cc66f1990662198465e197065b1964658) else (if page < 11 then 0x1fc47f01fbc7ee1fb47ec1fac7ea1f947de1f747dc1f6c7da1f647d81f5c7d61f547d41f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c71f187c51f107c31f007be1ef47ba1ee479e1e587951e507901e3c78e1e287891e207841e087811e0077f1df877c1de47781dd07631d84760 else 0x24fc93e24f493824748f123bc8ee236c8d623548d023348cc232c8ad22b08ab22a88a9222488822188852210883220888121d087321c487021bc84f2120847211884520ac82a20a4828209c8262094824208c822208081f206c819204480d1fec7fa1fe47f81fdc7f61fd47f41fcc7f2)) else (if page < 14 then (if page < 13 then 0x2848a10283ca0e2834a0c2828a08281c9f927d89f127b49ec27ac9e827949e327809dd27709d727109c226fc9be26f09b926dc9b626d49b026b09ab26a89a5268099e267499c266c99a2658994264c985261098025fc97e25f497c25ec97a25dc97325bc96d2594964257495c2568941 else 0x2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a0ca8029fca7e29f4a7a29e4a7829d8a7429cca7229c4a7029bca6e29b0a6b29a8a682990a632988a612980a5f2978a5c296ca5a2960a50293ca4e2918a432904a3f28f4a3b28e0a3628d4a3328c8a3128c0a2f28b8a2928a0a272884a1e) else (if page < 15 then 0x5115444510d43850dd43350c943150c142f50b942d50b142b50a942950a14275099425508141a5065418505d416505541450214065015404500d3f94fdd3f64fd53f44fcd3f24fc53f04fbd3ee4fb53ec4face9e3a70e9a3a60e943a40e8e39f0e6a3958e4038a4e0f37ccd90349ccbe else (if page < 16 then 0x54054fb53b14eb53a94e953a14e753994e553914e353894e153694d453414cd53214c253054c052fd4be52f54bc52ed4ba52b14ab52a94a952a14a752994a1528149f527949a525d47851dd47551c946e51ad46a51a1467519545e516945951614575159454514d452514544a511d446 else 0x57f15f957d95f557c95ee57b15eb57a55e8579d5e457895e157655d157415cf57395cc57255c757115c357095c156f15b456cd5b156bd5a956915a3566d59a5661593563558c55fd57d55f157955dd56d55ad5685599564557154e551d53d54f153854cd532547951c54615165441504))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x5c0d7015bed6f65bd56ee5bad6e85b9d6e55b916e35b856dc5b5d6d65b416cd5b2d6ca5b156b45ab16a85a996a45a8d6a15a8169f5a7569c5a6d6975a596895a216855a0167c59e567259c566f59ad66a59a566559916625931643590563f58c562f58ad61d586561358396055811601 else 0x6059811603d80c602d80a60258035fc97e75f997e45f897dc5f697d55f4d7d25f417cf5f297c75f197c35f097bf5ef97b85ed97b55ec97b15eb97ac5ea57a65e957a15e7d79e5e6d79a5e5d78a5de97775dd97635d8175e5d5d74a5cf57355cd172d5cb17225c6d71a5c657135c39704) else (if page < 20 then 0x627d89e6271899625d8966255894624d8926245890623988d62258866211883620987f61e987961e187161ad86a61a58666191863618585c616d8596161857615985561518536149851614184d61298466115844610d83f60ed83960c983160b182b60a982960a18276099824608d822 else 0x65d997265b596c65a9965658595a656594e6521946651594164f593c64e993964dd93364c593064ad92a649d923648991e645990d642d90a641d8ff63e18f263c18ed63b18eb63a98e3637d8d863558ce63358c8631d8c563098c163018bf62f58bb62e98b962e18b762c98af62a58a7)) else (if page < 23 then (if page < 22 then 0x6bddaf56bcdaf16bc1aea6b99ae16b7dadd6b71ad96b59ad36b25ab16a99aa36a85a936a11a7c69eda7469c5a7069a5a68699da5d6971a5b6965a556951a3f68f5a3068a1a276899a206831a08680da0267d59e067719db67619d267259c8671d9c566fd9bc66e59a3664998865f997a else 0x7201c7b71ddc7471c1c6b7199c577155c53713dc46710dc4170f5c3b70ddc3570d1c3370c5c2f70b9c2d70b1c227081c157049c11701dbf96fd9be96f81bbb6ec5baf6eb1b8e6e21b796dc1b6c6d79b4e6d01b3a6ce1b376cc5b2d6ca1b276c89b196c49b0f6c35b066c0dafb6be9af8) else (if page < 24 then 0x75b9d6c75a9d667595d54752dd4a7521d4374fdd3774d1d3374c1d2f74b9d2c748dd207461d157451d097421d0273f5cf473c9cf073bdcee73b5ceb7385cde7375cdb7369cd87359cd07335ccb72c1caf72b1cab72a5ca67291ca37285c9f7279c9d7271c9b7265c977249c8d7221c83 else (if page < 25 then 0x7a19e7e79e1e7379c1e6f79b5e6c79a9e697995e647971e597929e3d78d5e3478bde1e7875e1c7861e167839e0577a5dd57735dcb7729dc6770ddc076eddba76d1da9769dda67695da37689da17679d9d766dd997661d977655d94764dd91763dd8d7631d8975f1d7975e1d7575c5d6f else 0x80320017ff5ffc7fe9ff87fd1fee7f91fd67f39fcd7f2dfc57f0dfc17ef9fbc7ee5fb67ec5f9b7e61f977e49f8d7e31f897df9f7d7dd5f717d95f617d75f5c7d6df507d35f4c7cf5f397cd5f2f7cb1f137c2df077c0def27b9dedd7b69ed87b49ebd7aedeb97ad5eb47a81e947a41e88)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x858215d856e152854614f853a146850e14284fa13d84ee13884d6134849e1218476118845610383de0e7839a0e383660d2833e0c682fe0bd82960988226088820e08081e607781ce06f81b2068818a05d8152051813204a812603880da03580d203280ae0278086020807e01c8056010 else 0x890624088d22268872218885a214882a209881a20188021fb87ea1f887c21ef87b61ec87ae1ea879e1e2877a1dc876a1d8875e1d4873e1cd872e1c887161c287061bc86ee1b386be1ad869e1a0866e192862618285fe17385ca17085be16e85b616c85ae16a85a2167859a164858a161) else (if page < 29 then 0x8e063808dda3708daa3658d8e3618d663578d563548d363358cce32c8ca23248c7e31b8c5630c8c123038be22e48b8e2db8b5e2d58b4a2d18b222c38afa2bc8aea2ae8a962a28a7e29a8a5628c89fe27c89ee27a89d627489ca27089be267896e258894224f893a24a8922247891a245 else 0x921648491f247391ba46b91aa468919e4669192463916e457915a453914a44f911a44190fe43990de42d90b242a90a6425907a41d907241b90624179056413904a411903e40e90324068fda3f38fbe3ea8f9a3e58f663d88f4a3d18f2e3c68efe3bd8ede3ac8e9e39b8e563948e2e384)) else (if page < 32 then (if page < 31 then 0x949a5259492522948651f945a50e9436509942250393f24fb93ea4f993de4f593d24f093b24eb93aa4e693924e293864e0937e4dc936a4d9935e4d693524d0933e4ce93324cb932a4c8931a4c092fe4b992e24b792ce4b292ba4ad929e4a5927a498925e495925248d922e48a921e486 else 0x97ba5ed97b25e197165c296fe5b996e25b596965a3968659f967a595964e590963e58b962a57c95be56e95b656a9596564958a561958255d957255b955a554954e551953e54d953254a9526547951a544950e54294fe53d94f253b94e653894de53694d653294c252c94ae52a94a2527) else (if page < 33 then 0xa2ba8a7a27a88aa21e882a1ee87aa1da866a196862a18285fa166858a14a84da11e83fa0f27e19eea79b9e5a7769dc276f9d9e75a9ce67299c267069bfe6fe9b326cb9b1a6bf9aca6ab9a9e6a39a7a6979a3e68d9a2667599ba6599912643990662f98a2626983a5fd97f25f797c65ef else (if page < 34 then 0xa832a07a816a01a7f69fca7ee9faa7e69f7a7d69f0a7a69e7a7829dea7669d8a75e9d6a7529d3a74a9c1a6e29b7a6da9b5a686995a652993a64a991a626988a61a984a60e981a5f697ca5de96ea58e95aa55294ea53694ca4ee935a4d2933a49291ba462915a42a904a2e28b7a2d28b0 else 0x2abeaaf6a88a966a56a952a51a942a4fa93aa4da932a4ba92aa48a91ea46a916a3ea8f2a39a8d2a29a876a18a856a14a842a0e))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2205 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 29, refAt (2176+i.val)<10943 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2205) : refAt i<10943 := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
          · by_cases he24_25 : i<1600
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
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
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5889, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2205) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5889, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173884420407108209 111255121356201354 109004812002987102 47784240896609286) (.w4 5703143191809470 302233956235673770 45529975494869002 128708648736722570)) (.seq (.w4 219906219229777454 122231112193221010 128851215759248746 70020299138630070) (.w4 107315661483218046 102671413617069062 88738270082441454 281695315094605278))) (.seq (.seq (.w4 128283507042355090 106895132602606198 9784560535672106 171351755672587642) (.w4 223983740750071118 2182975115821218 633514168223038 23715007669927938)) (.seq (.w4 310259836928728166 127723198555423158 19777454948814378 219911721072922002) (.w4 120832597835714434 310294909678452842 302519137575179253 219906188942051218)))) (.seq (.seq (.seq (.w4 165861181126255223 231446508421587574 106611918143164346 103796455562875726) (.w4 70020033700497402 134618807182756954 307867153580101462 127581838290914806)) (.seq (.w4 255762265142794346 281693777377298190 231448432566276090 6123539161746438) (.w4 302378387239144894 297170936859790734 310119060778066478 128851215759248746))) (.seq (.seq (.w4 219906188997756078 213045648464307 139686348821175294 5814899352997522) (.w4 310259480524296714 255790391534223406 128282334741726830 310119318364428394)) (.seq (.w4 80121879513732606 101406035526749466 127158612373736182 122234406534976542) (.seq (.w4 297169678529004266 302518188593712642 131243525597628314 24277236115770870) (.w4 124490114553546218 223988941849300486 70435441542462 57921256929165986)))))) (.seq (.seq (.seq (.seq (.w4 302378408597594746 307872719867809354 219906257782243890 9787073146981886) (.w4 2182975318856454 53269141490566462 147844737981809330 310539035672517734)) (.seq (.w4 124491536312897086 125758341206317162 310119060778058290 310576384655163498) (.w4 212890935041861 281724954658544742 278449853127131781 45529975494869002))) (.seq (.seq (.w4 273672642607386250 219903465906569662 281725272502373774 17383199495096021) (.w4 262265089259799030 37789083141477674 192889423111849026 134619477218234454)) (.seq (.w4 131522908866022866 3738139949469590 20059024317678342 71165462651438) (.w4 50314384428696846 61011099214219198 16819532165744366 132508341796536338)))) (.seq (.seq (.seq (.w4 131244419059355210 17663085274371435 133632365025103342 190636931650753698) (.w4 38352118811132898 140389658397314802 307869301206093726 50314384428695614)) (.seq (.w4 61011099214219198 234258951674726126 17103537011754142 20060978366844666) (.w4 45528579654746218 302378421602422410 122231339835005034 6122257967714178))) (.seq (.seq (.w4 61010407740473514 143904852828690946 26107003828245866 45810054607471078) (.w4 134900926422254862 122234436589003154 3733230784545338 139682788388836862)) (.seq (.w4 6122258090528402 125469349933547690 220189618238195638 234257847900242922) (.seq (.w4 25269214638969606 2182975171792890 633342463509822 58478322704515074) (.w4 6404081878107626 211829957132982 255794446101057642 297311584315055182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122234307660812018 131523188055149930 281695315106402198 198088845939772922) (.w4 128713828360588878 127127023888179602 99295827895329386 128141515477290502)) (.seq (.w4 15411216960654846 224694781172714886 59888768430186946 1618676549878506) (.w4 255794441806086150 140530069466061902 125898279992627074 128851215781134442))) (.seq (.seq (.w4 219911553412301370 125054116905813326 234230962732864874 59466556225159682) (.w4 6545025523975326 17100401784194730 45529975494869002 132506091242720906)) (.seq (.w4 192884543913926470 302378610587668114 20058822389602410 27236636223799402) (.w4 284923597134009707 23716090220319250 55806956060868786 122093814983493210)))) (.seq (.seq (.seq (.w4 162801905758830698 68750712174480953 130964421275094678 45670970687555258) (.w4 26810497974730774 254951584439796470 3733230790713746 125054116905812742)) (.seq (.w4 128851215800275474 290312965278073402 132372461934287973 47785344696651458) (.w4 20064487536397794 162798920851199486 140111975821804841 176417699658768443))) (.seq (.seq (.w4 300267307703804518 15410787304669650 138274760555564382 633376686017898) (.w4 162764625630528246 127582315026514598 223988941953239814 81275970517534018)) (.seq (.w4 26106806520188422 287880626346599010 51730095893972402 308004008347897338) (.seq (.w4 308154194833771986 130961831536561814 184296542012900626 132372835655286890) (.w4 198088846115938362 219911720916156986 176417699658760223 127024746643137126)))))) (.seq (.seq (.seq (.seq (.w4 138274610241670658 81278929906241066 149780425235959302 18088630659385938) (.w4 128000777877127338 287879226131942874 119277501772530754 107316245551713194)) (.seq (.w4 127587984387279622 109010253843469062 183460720110669758 130963218794352278) (.w4 45671035112071606 71814002836134 26670550759964690 290275109321245418))) (.seq (.seq (.w4 125893482514026226 198091702203253306 308004008347895230 128708365146981126) (.w4 307869142181552386 55943844336343146 141802483597771842 130960242437464630)) (.seq (.w4 46513746366104850 162766949118185358 3735588633253226 128849098541703570) (.seq (.w4 192919638065881646 128142653578216069 45673311560737390 140105589144617638) (.w4 128849098541703570 132508071189357102 309135529394933434 57215336182908878))))) (.seq (.seq (.seq (.w4 99294200078863326 308570798071548178 123076104164024726 22729802478850134) (.w4 132508071284510446 234864911549009674 183487666561688129 308574435804387653)) (.seq (.w4 128851881757316394 245555746577130030 35678222489820061 245516847103678774) (.w4 297309406757847698 234828228166618834 107321171864127486 16825854633776490))) (.seq (.seq (.w4 23997221427676046 54115610874282322 634115442148366 70379482054662) (.w4 45811454809015582 131242000833119502 128713502075981722 132508071189351846)) (.seq (.w4 141942984862404282 162807485100789294 48523318716470985 308146120298139273) (.seq (.w4 205273248229556226 132504957600993010 42014068206276282 71337546651339) (.w4 232628262 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2205,1049845998474066041672339038248),(2206,23204159809148676475092368014052921982181389246475),(2062,17614339962878971253473922858021388294),(1370,631398687341627324856633794571),(1303,51180166393659025950784416522948796461),(1744,3187854154463230404806040062332983336105792235510385836043),(1156,272252978727622894223387138590734054162443),(344,22931393974873598673676693950938841099),(1458,1817660475701697648812618638462799123096633355),(1774,10446037693431850999410764347047952)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2182601483688889 164460832769381738 57917567691464954 10064210224809562) (.w4 219906433843009026 162798701974589002 302378623474536001 35824406138621703)) (.seq (.w4 131247107427730458 302375462288952970 152739687605407494 46378042707349402) (.w4 141802091682300290 26396751052345054 46654483832571398 130960238102119722))) (.seq (.seq (.w4 42014059431789838 20059024253067666 220293682025008822 128142653578217222) (.w4 130960238094000750 219911553334839102 132513740653530698 297314608074102475)) (.seq (.w4 254671200413615226 302378623461297710 164488054182842038 96903397981361197) (.w4 40322559858385490 135464164141764014 81139059786714030 127582388026810622)))) (.seq (.seq (.seq (.w4 297281838547275526 297454013874246750 126315647606001210 127722545629037286) (.w4 128111318795226886 133913651016442118 495856151630402 130965456399704314)) (.seq (.w4 46374653958491794 297173470872142566 129548942052626366 120545625181064806) (.w4 128849098618507794 307869966789709358 132649126505287058 235809469367357971))) (.seq (.seq (.w4 14988793772051874 9782421526877178 1618994482320146 99290660981768450) (.w4 636645353131326 297026479911796742 45811454809015582 140389937576221722)) (.seq (.w4 140109089673645714 46374653890465282 71989718522337354 128849098613659338) (.seq (.w4 122375294255039034 27241540917071374 297311150368956822 127582431028511498) (.w4 302381204904546054 14425594874599115 16857246477918646 183315498480374005)))))) (.seq (.seq (.seq (.seq (.w4 8275038339925286 38352672885250165 45530568487538314 16818381114114950) (.w4 205271676237055146 132650049929945126 128711144268959414 162807485022015054)) (.seq (.w4 301252500161238181 256784612134292798 302521950755161854 27101379206123022) (.w4 20060003411231486 65233717815345826 128708365380952502 127582430974906898))) (.seq (.seq (.w4 302381204904546054 13723904481465511 140530395912018950 212869300693077922) (.w4 277888303222425794 124061648628948362 134624807386939406 121671456486002518)) (.seq (.w4 106891404573480450 307867385507155462 278695925919586410 126144481308772246) (.seq (.w4 70019312279159022 88597068659886930 181200497775416082 26530101058018206) (.w4 496212638237534 14012444811001862 140390307081027974 16822427104120474))))) (.seq (.seq (.seq (.w4 302518493366520094 183460728610297338 38352118810349114 120825309327199658) (.w4 20058843858406954 1479025684846082 126312864322093262 254949943863878070)) (.seq (.w4 128708365425121386 284888375412331026 132927071269880582 219911553529876170) (.w4 162772300643896906 48063670133949090 59503484207695514 219906236410438209))) (.seq (.seq (.w4 32299813284581126 248760122912347170 82129517950730706 297035701325335578) (.w4 68893094367921158 126039841868681318 59465404953205574 42013853387001254)) (.seq (.w4 26669773383863814 127728107675652710 302381204743851562 64388863587685411) (.seq (.w4 189469809924441658 306463584205735830 22307985033465402 56226247993003430) (.w4 63966307419098786 165719210730391434 2612480527765426 130960242475209478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47363132003651250 154318662426234610 139685889253904298 128710482601509342) (.w4 135322988560449822 165762804852531758 297030375548199281 155449063574013854)) (.seq (.w4 297311807755455990 26952056088494706 105206330038485770 223988941842620454) (.w4 47359283672712030 131945404807843486 141375516606529542 139686263028649650))) (.seq (.seq (.w4 59745054806966750 31737693090940390 1478235418985122 127582430996926194) (.w4 302381204904546054 128710482713969210 25086950185959710 26107055476903858)) (.seq (.w4 10064012480151554 307867187939710466 310361839061765522 128286719679727946) (.w4 126316506649659450 134620636903181666 67061479788323070 27241541005939370)))) (.seq (.seq (.seq (.w4 131526018333745558 46376732615578102 297311150387696146 20055888941089546) (.w4 307867385507155502 293759260989921386 73685002308750298 9785110340765674)) (.seq (.w4 81704788667600250 289576614421137406 27374272586522882 138279712781569550) (.w4 135322988567662126 16123511258816914 161813724157780526 237783041177095361))) (.seq (.seq (.w4 79027344666598794 73678319339636674 134618124354525246 71286748468809558) (.w4 165022295580975142 68892351347104258 53552089685105474 492587681514906)) (.seq (.w4 281835975392559826 27100434291164166 125051922164155430 122937926377475834) (.seq (.w4 16123511391715898 36522299523006950 105205226184183142 128709370350739494) (.w4 126321123654962734 218398792922372202 132785826761475737 247918240698928834)))))) (.seq (.seq (.seq (.seq (.w4 128711144106427146 26110534555733766 236229963941059395 30896536602971339) (.w4 121956118440116426 30927984360885650 212023571081661537 108299578320298614)) (.seq (.w4 302378387238624262 231203220000017918 32162366541337705 126600519908661322) (.w4 115202866327126894 12034517858456570 8796670740334058 131519189310963758))) (.seq (.seq (.w4 25411717444210366 247918240731044966 122234440795098874 26107325943455998) (.w4 289570592891537174 127582430996796938 302381204904546054 38211334254038498)) (.seq (.w4 162766859028994110 161781713580393486 215827992033856934 109001556365348958) (.seq (.w4 24280874186506258 254946984662863414 139685970970614030 32725398205042594) (.w4 127722481232971542 227083646447193642 307867385506235406 46201378755123306))))) (.seq (.seq (.seq (.w4 132363983729786902 248757807913311934 219911553415446730 30197586613177930) (.w4 14989708639143206 160792819031117731 14995253545344886 120400956871249566)) (.seq (.w4 169100088875745330 211842862219514 179933246092935182 81704788634439586) (.w4 27092716098101654 38211334273434366 289570593007802430 120688454437244514))) (.seq (.seq (.w4 127723202844889590 122943423941643818 16123511391715898 36521621098668590) (.w4 281123156657607159 167408808141848926 131241717366066814 38213936997535186)) (.seq (.w4 224265198442680983 219906322250007830 248761213725087975 12178373514167698) (.seq (.w4 289849598272143378 167414086552326854 9782421526872490 122938128240807294) (.w4 63826020813701978 167451388490712503 0 0))))))))
def a1 : List (Nat × Nat) := [(961,13490217038),(912,699637495628601969748686407397307727429646),(58,10425411105364301912455443831177222),(1156,49267675189409515315765259),(1321,85738512119925911604673710270785626123),(1458,2555890656368233302466256714285070),(1980,21103786585558323672743199559741947918),(422,7464521005814976813299367720788016),(2193,3434642819861389419023919076827209921320034332),(114,49267306083384658080555019),(1149,10425562137978804618886721877417995),(365,211458485023587607239527173323926949821233532241709883560665677835),(1189,42570829690709963233119131494261015756524057886748)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74945132861657749 126314071371876302 81707541708473782 107321171864127486) (.w4 41596992619222378 138278686189618298 127582667219079106 162763517597388550)) (.seq (.w4 219911720811176190 105632446730634679 184720098872330446 81139296071651054) (.w4 300126573502892010 160376473418927642 107318844010336018 122093501603975454))) (.seq (.seq (.w4 71286014032023006 78886572778263190 70160092616264174 141937891183102902) (.w4 122375934199664474 266066354255499530 302378387244650326 127728339775589894)) (.seq (.w4 62983935731666694 68477135508283870 297310660836131878 122377755265140322) (.w4 69878407192449290 127723486318239114 16123511258811946 141097112533272186)))) (.seq (.seq (.seq (.w4 128854398374449654 219906180439936586 213331685156523782 73537740770445345) (.w4 104218246938429638 106754180383312790 213290818355792002 71989701408789142)) (.seq (.w4 302378387388959662 16123511359082434 126313465760124382 213332243341580394) (.w4 38352887636236401 310538013352198166 27238590387129918 16115054575556094))) (.seq (.seq (.w4 128713661042990158 161782048839110298 128850138005702070 66218450950726267) (.w4 64635713587840610 252416522965288866 48767556263940382 24136498581012494)) (.seq (.w4 227085097887138486 289573891412001854 132930541456269946 141097112679419590) (.seq (.w4 58337636738863606 127723202844886030 219911720922189354 90390222932091282) (.w4 92540415553113070 127024815372441506 38352118810349114 79485351563431466)))))) (.seq (.seq (.seq (.seq (.w4 134618648386149769 51722591496671062 309272093097657826 160371598553189858) (.w4 122797334966373926 122371810930262482 90006311902973454 122234307603663342)) (.seq (.w4 53129872897936782 140948639797940466 128145501212184498 132367604387619438) (.w4 185988853659012682 105203469577291986 81139055491092418 289576610311114246))) (.seq (.seq (.w4 297029744134389762 16123511366159918 79974124133622318 90426175024336134) (.w4 80153180289438542 297029744087861186 127581743810809586 289569858458683390)) (.seq (.w4 303644985874784510 219911553340342274 303043043258732294 310118966160066446) (.seq (.w4 139685996731371158 71288646789567654 289570592846186754 127723602275798602) (.w4 65233215289630974 51439554424147462 307867385593143698 128143560046449831))))) (.seq (.seq (.seq (.w4 130960495792038510 192885239773600846 65237501836460806 51439554163442958) (.w4 219911553444020682 307867385508335178 124771056031990330 181623186890230098)) (.seq (.w4 177542525626814002 37649101466313110 226235514793296966 125751022520832618) (.w4 141937689174675190 302378387270868366 219906455285206870 42154719897390834))) (.seq (.seq (.w4 294636412497205879 174167265491096618 134759853871139538 127586657256935166) (.w4 135322992865124754 194675623740381290 116888782912689026 83249336166452350)) (.seq (.w4 70019041563445214 84374703475723222 96760676309475426 27664148770917902) (.seq (.w4 134619142111953698 135041732633366266 120827267778023258 302378623461297166) (.w4 110836134527796663 111397155968458618 70159783376260090 84515445279492038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119703640061577566 134624480828131794 127723490613595894 135322988542627594) (.w4 186022728138563986 219906141678147997 223983774100458858 72307965886526)) (.seq (.w4 164875327116477838 185988480207225898 9781330616718698 219911553417809278) (.w4 125899078700830282 57492060843580963 174163133732552706 127586657172654802))) (.seq (.seq (.w4 135322992865124754 302480539899989746 271414331563644070 128143052973084166) (.w4 266205571296205430 138143072676811282 134622118624300590 154150008725512750)) (.seq (.w4 2049848437968610 134615474208179834 170331637425966666 44543589232870866) (.w4 134052459811766602 121527119697347626 3733230689526318 174134740673037434)))) (.seq (.seq (.seq (.w4 127445077940439762 51446825797883046 302378387270868366 134619537341878102) (.w4 266029530415964718 69878514561913922 177965124732391182 126314079880548562)) (.seq (.w4 266209290824388342 134619623403884074 135639884132453354 130960246684981469) (.w4 45674939361465098 47218224102834510 6263013652889606 2463367967604898))) (.seq (.seq (.w4 47784515610804502 128849098384802250 127583500571705914 135322992865124754) (.w4 297026583103082226 16156337961900662 63265579292364425 2047688143998646)) (.seq (.w4 47217493958002518 12314532379033622 38497670933053782 9781330616714642) (.seq (.w4 219911553417809278 140075981000347210 132508393415184018 140108209196407123) (.w4 228071935442751126 127833107760088382 302522431897797410 128708447017176974)))))) (.seq (.seq (.seq (.seq (.w4 302378387367202382 134619537341878102 46374116981407850 154495808494018587) (.w4 28219964558613177 132651793780376910 27938493963082291 174166531047228538)) (.seq (.w4 60025906950378422 128711393138114570 127583500571709006 134619305423348114) (.w4 20055206120721926 46382397780072554 154182309243356674 27938494095499598))) (.seq (.seq (.w4 122234436665803898 289146950135644902 20055206120721926 219911720947748614) (.w4 61858031385549362 15414605701778746 53552519255628154 140389937578184382)) (.seq (.w4 256783327838016542 184305166549847566 28219964588625370 127864640371230030) (.seq (.w4 99295716225913898 235948179773393158 135041732532445210 141937689168776658) (.w4 71572286632430994 16118353197862406 266205571260424446 138143072676811282))))) (.seq (.seq (.seq (.w4 134622118624300590 131387178343965230 130960779196433966 47785477779561550) (.w4 148240494704790994 174166531047228538 128713167193838518 127583500571709006)) (.seq (.w4 134619305423348114 20055206120721926 286234262309640298 68900073833701781) (.w4 302378387367200674 219906455285206870 177549413874241266 286190535147856278))) (.seq (.seq (.w4 53130225128513562 238338938718717198 16118353197862406 162771029232255082) (.w4 127723486474473002 307872324726099718 62986929140242538 38492933775887934)) (.seq (.w4 126315784988857166 84233862905399234 135041732653814114 71996453149805486) (.seq (.w4 125753075575496742 14997104673856119 123078788306503058 151791937574997530) (.w4 210516217989764958 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1189,291316270170602926571244673024599660806172),(564,33234006323575351194208860793530064924),(642,162609747042562312521375901),(1156,6014075449631916269579),(365,5131878006247058924065704821252113),(1321,626455996932506448618093920328),(1370,21269940085027205588186825899611619332),(952,46952557781509860195354852978356966998295500128267),(1695,221885040845255546226948430999179262828555),(963,631425890607989248749704937500),(1628,3306342279723671654794710363521035),(1620,807234832553411278528432881668),(1928,1272700286254794097866339041284),(1097,777464127550977767986730188826),(2033,284383377022131296594172996075830154576835936824467467),(2054,49269520007968361586212908),(114,49267306083384657073807371),(1693,2687475298907095012166844100031621457732829195),(1495,301274925739219470669248647720055510435041871750398751840897446366541134423204396893299005331776395747339)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126173733217048413 73537491656968130 81704672831801390 28077977464671758) (.w4 135041732730097202 71433344230820782 162771029228593190 127723486474473002)) (.seq (.w4 307867364118302470 156541695734517238 68900073950087442 105205393692231586) (.w4 289569579448471082 157597513598307886 225111302815027809 155027388099921670))) (.seq (.seq (.w4 70375238338214 9782786785876158 124767539492228614 157419512994011098) (.w4 79027280382595918 73537474476968286 134762705745020974 266208891386531582)) (.seq (.w4 127722481295888214 127863846005706282 130012966041358086 243272696521757269) (.w4 126987600659808690 205691702571369406 69878407162302734 132789653663713802)))) (.seq (.seq (.seq (.w4 206813792843140810 211121550990338 242984637339471306 127582430996797626) (.w4 157564846155828998 289569858374804014 775436230298998 240735350096204370)) (.seq (.w4 127582323551704790 219906227778298258 97040763987985879 62140637237153306) (.w4 222857819270743286 90006311877936598 127723198498539714 81139970534346282))) (.seq (.seq (.w4 135322997276745766 79975683206750766 76636357928881414 266069528252058598) (.w4 134617853692808390 71990435910586198 33151268897917186 45248204206576210)) (.seq (.w4 172333078141928482 30646737110240678 97044775442781117 131241992407255751) (.seq (.w4 308857573163861462 26108219332039254 127020619131322370 126594304990055110) (.w4 69878407162302734 126314372003466502 127438944647060018 238345359772421742)))))) (.seq (.seq (.seq (.seq (.w4 141937684871057790 105201884692942226 289569562263750654 127583500571705802) (.w4 135322992865124754 157600197952215146 130963935992025397 60170552761719122)) (.seq (.w4 63829491155802838 211121298933030 44544778758455298 69313679136856438) (.w4 127441530261800058 156436472289627698 128849098462662390 177966408859583034))) (.seq (.seq (.w4 266207139066744378 105205380810478098 127723602171994150 135325806221659690) (.w4 106613055300411950 70447232719457166 134617978228770754 238377434750717782)) (.seq (.w4 238341498592367409 71429083675560974 135041732523139110 302378387270868366) (.w4 219906455285206870 44508723826593522 122379155513212930 157415321078664742)))) (.seq (.seq (.seq (.w4 238342791408588946 135041732609250242 105202554707185602 302378387367200750) (.w4 219906455285206870 277328260021325554 230458996539064706 127863897377669542)) (.seq (.w4 134760919146893690 266207138959134462 127723486474473002 230496929894960902) (.w4 280982397780303753 122237219749568194 141098000555016602 68758210898624746))) (.seq (.seq (.w4 172905236661866034 265079499587264762 104079158831287814 70447232719457374) (.w4 84374712051894214 138137953171605850 302378387238227534 42010447382908306)) (.seq (.w4 198233560683711850 219907292699889226 284050470242553606 122237219530674090) (.seq (.w4 219903500471271659 57499929101767475 291119907861366190 74804395342760110) (.w4 70300538018138962 84515445245413322 82123273091746142 8233145377295878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128849291735928558 10066443435314578 71427485940909226 108442136819601190) (.w4 198233560683714966 88316538496814666 302378387270868366 219906455285206870)) (.seq (.w4 226206752643157746 144608931193227006 78182636432461338 101966593162414102) (.w4 70159783347292206 84374703475722182 126315746327072986 210476631143023006))) (.seq (.seq (.w4 134760249056365006 120824415932976894 68754427098893230 266211992334044722) (.w4 127723486474473002 198233560683712242 219907292699889226 44514655176429318)) (.seq (.w4 28083925720303478 127866431413092774 157559528996146186 162771029232258638) (.w4 127723486474473002 307867364118302470 42010447484098050 177549413751685578)))) (.seq (.seq (.seq (.w4 286190535147856278 266211953695989786 138143072676811282 134622118624300590) (.w4 59744685199394034 14707318788785982 10064012611887142 20055583984260610)) (.seq (.w4 310370081205330478 140534858475573930 256779462483316210 132368635318048142) (.w4 83249623937650358 171490766372672726 84657385358688326 209918865319332190))) (.seq (.seq (.w4 297310643649057718 121671778614316790 14707318788784458 10064012611887142) (.w4 20055583984260610 286193593228398158 302378387270868366 219906455285206870)) (.seq (.w4 296997211069681394 127582379400958790 135325806059397522 224692380412580523) (.seq (.w4 266067788821631658 84233970268571598 28218040473687734 134759098071057742) (.w4 53128593096118014 14707318788785826 10064012611887142 20055583984260610)))))) (.seq (.seq (.seq (.seq (.w4 286193593239408206 302378387270868366 219906455285206870 126282637694668530) (.w4 148273796717286230 138143072676814222 134622118624300590 126314079955491223)) (.seq (.w4 105067568129972862 127438648531165442 44552148999804302 289567831122837506) (.w4 198229059477770622 20060059468235210 128849098465545970 127723602438589994))) (.seq (.seq (.w4 20099671908486918 38773747249125917 44545092290549962 16959878827016726) (.w4 99720419800449026 177124178594956046 211605267048369678 297029396295653262)) (.seq (.w4 68893111590129210 135041732636773886 135463760418377554 15273326872563090) (.seq (.w4 297311150540000774 302378387238227906 135322984165215778 127121977301606958) (.w4 211606104567126170 118856135565184178 137997228479024982 122093660373323610))))) (.seq (.seq (.seq (.w4 127581842585357226 211638127844729234 309274644482692717 211121388324634) (.w4 146437775406075530 127022040843491350 170366485639136350 71728143730150)) (.seq (.w4 27514645091261638 127439052103554562 105066966888415498 127582431009120514) (.w4 219902937706602898 172439792231321350 63833812052417434 280982397772431746))) (.seq (.seq (.w4 39343551961832682 238341069100359050 27945228479433050 134621457082025038) (.w4 128708554247573334 126312361916567118 141942830222612326 127306286073450030)) (.seq (.w4 307867385507021370 298540581536602218 127020756559796798 99574682974621214) (.seq (.w4 201893370916839742 144474979753201118 217513574413181070 90286532703224926) (.w4 236409102574487630 0 0 0))))))))
def a3 : List (Nat × Nat) := [(833,732329528494693197816246375592301762822174),(217,17539447065824996707371640867830210225770712080388),(689,4594244827167478923044230178130639334537265196),(1693,129666629138528110439063697),(58,699636664861079840841786882868611089809414),(1228,85737802186070670292751379891784753168),(1194,84410764923283182458349848414682619982),(142,734140069535145995),(195,475421267141503952233475465227),(275,475421267141427382790117384203),(1679,15579363331327287765588009590607300209210831298409113001532169953876242732913191511194737730829079077800484430359787273538505423629075396607264233481229460993941520)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94086191608962441 70159787695607298 238341421233407942 84233961692268906) (.w4 289569579312550242 138137952982991578 137856495285898998 108441960788070234)) (.seq (.w4 105066966888415666 302378387238227906 25723905812794914 91276312285089281) (.w4 122801848873848486 56789442776078118 637199477186118 149400284957967510))) (.seq (.seq (.w4 243269024385666738 128708270700954718 135463730357014094 127300788678102570) (.w4 307867385593135674 149429443477307826 140112594290020445 212165678596825422)) (.seq (.w4 46375049104133690 127723202844885734 122239736492658442 297312073780366882) (.w4 290662658212176430 70442332098990518 141936636870068170 90010654089846439)))) (.seq (.seq (.seq (.w4 266073123120548298 127723490616479474 295944981502430762 76916290930548929) (.w4 170371759919139814 212165678596823698 210758243671411366 127582431009115050)) (.seq (.w4 239363413049942418 39343118056889577 44550718775690642 297167990632939522) (.w4 126312361828484174 297311150444713830 127723602438589994 135322984165215778))) (.seq (.seq (.w4 27553089434493486 126174596464315957 70019685913528850 297030216651314982) (.w4 43705838736444846 134904143436255638 135463730357014274 28079244479893034)) (.seq (.w4 135322984183169458 243831973177956458 45106367165957414 39343551882396914) (.seq (.w4 127300990541562290 307867385507021370 147431956396218474 272823463078593686) (.w4 494627969636086 44685524794933254 272855662514734322 103374943036448961)))))) (.seq (.seq (.seq (.seq (.w4 127159595838935890 297176048129084846 237921558091340010 127723396124319306) (.w4 20058977170165290 126315784917944242 307867385593142034 106752883443143063)) (.seq (.w4 215261263514110842 127165389822304506 123216914486461590 127582431002824446) (.w4 135322949905359250 74331005292695 47789369065544094 219911553562116202))) (.seq (.seq (.w4 69317029380165194 278316764053209886 112663126518104450 70019032993043470) (.w4 127159363987513362 141937976937615098 302378387245436462 294885736266796578)) (.seq (.w4 127582430974904598 308259285329579782 298160862390718074 125614257866217190) (.seq (.w4 307020585459060166 88035214027071586 34552069268902926 128708653031689634) (.w4 302378387238227534 28079244311989650 219902937706597026 88075513793810182))))) (.seq (.seq (.seq (.w4 131241992305579301 309270912260575718 634115457220818 45106367165562894) (.w4 43841087021450494 136453995181967814 127024613507404734 141937684901463122)) (.seq (.w4 69316939012967982 127580717302088478 126314818663293330 127438635598941730) (.w4 219911720814841606 266068819644551575 70300507982203958 135887944313931970))) (.seq (.seq (.w4 105210380189372198 15692683340357886 71567935701454214 138137953184058886) (.w4 135463730357014354 127300788678102570 307867385507021370 27517995165620330)) (.seq (.w4 289567861455491479 126316455047797366 127582431002693366 127299985351319954) (.seq (.w4 307867385593135674 2464364402480503 219911553562116202 83915916180524618) (.w4 15271205111536246 128144796804126070 27516294271013270 127723391829085582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20058977170165290 219911720922189350 103374904545673999 141936637039019978) (.w4 41311513525063434 135322928418459198 106611866777851255 296044186678527946)) (.seq (.w4 88070617376558938 122236558136384709 170370162248819023 183032953147982594) (.w4 298191434070164418 243546243183742861 91277360127345922 41315517554952134))) (.seq (.seq (.w4 95634999722837126 243831609323358662 135464164136519602 297168621872680482) (.w4 39059740407439694 27092432530505806 302378387144908174 127441903960919894)) (.seq (.w4 219911720916029190 47925150116518675 264799068302021410 128000760692282890) (.w4 12033431187559542 118157219765623102 128143619957922562 109007659494348582)))) (.seq (.seq (.seq (.w4 40744763570200826 127301192255606350 46373799242695226 166703557383758078) (.w4 15270612342080598 138134684734784258 105064462923534066 127582431104016642)) (.seq (.w4 302381204904546054 43982554732072623 496491818850190 132227910716431106) (.w4 299991025479917826 39055119177809922 127301192243281998 266205786023461434))) (.seq (.seq (.w4 138143072676807438 135322984271908398 266036479673049646 211461626235258818) (.w4 108300759406547866 297311854837571834 69315315465914266 135041835712712190)) (.seq (.w4 127582753127993090 135322992868663698 118016502671054954 211467407261240554) (.seq (.w4 108301124488858282 135041835712712182 141937976940236546 273523315269476851) (.w4 27093162815456502 128010016510482691 140109214352346586 274509284933961014)))))) (.seq (.seq (.seq (.seq (.w4 309270645706268262 45530400754310686 105203448003493890 127863867474515458) (.w4 128848660534987206 128144414562255618 266205554200221954 127723486311678734)) (.seq (.w4 302378421597703922 243831553327435298 274553050776148074 253679324957448577) (.w4 187963585354473178 124486167663019438 266205554190913098 138143072676807438))) (.seq (.seq (.w4 126315931046055470 20058977007246098 135325806195707454 71995382685475374) (.w4 120826344307496158 122234324990625378 132229744524329730 20058977115639302)) (.seq (.w4 127579373108134442 127441903960919894 274512386181369418 295945149006157930) (.seq (.w4 128004621978377813 116320876520080458 127156322941601010 204990721122049418) (.w4 135039954539186630 27095898679742210 297311249217424350 132229744524337370))))) (.seq (.seq (.seq (.w4 20058977115639302 127579373108134442 127441903960919894 135325806221659722) (.w4 14012508246221358 271280947282640910 198233058110144514 128291250922394846)) (.seq (.w4 128849098546683514 27522302929338922 127723486474473002 243831553431899890) (.w4 219902937706597926 175120998580293382 302377755958119430 62706193081927658))) (.seq (.seq (.w4 39200503815413354 302378387367202362 134619537341878102 250479535660139170) (.w4 289569557891063213 126598406743039407 297310351562577238 155306577968826306)) (.seq (.w4 167552019420745866 44544804547140558 71287573093748298 135466311619647390) (.seq (.w4 127586657244087386 135322992865124754 250486940266731626 192180903825968665) (.w4 73537745271723930 167587663302428258 0 0))))))))
def a4 : List (Nat × Nat) := [(182,328060949573619996601364943757665198546991),(1961,8985733925225698009182162562539679),(1700,239475540942410727927980830911292136424371230609891360),(275,53173014517079379068950177751432028189),(1938,3579443849707508074275917559154872861088669707),(1061,3813496597516031180072197726527516),(434,85406103543038630878881437260892594190),(1283,347129888754773079713517312384075278270518),(2095,1348718061385318303891502465815522099947702121928398864416),(276,27085941398047392541302129828196229131),(195,7084328936656710524939),(1125,1096891348294152586262581043359),(1373,699662588316164028204890651510935384350726),(625,5132068662312990484302930067578938),(2131,699647630992069830638911663631616687972356),(1353,384636175463101879681520765227822161625671149923156000),(2118,72780405278898360525131859548707405877),(1732,7084283864373197512715),(939,56523296412688009738698817),(2172,631425893485897566857215631517),(1600,1427417846850934950605837933789006223183708164),(1950,58034453416953481569501195),(1518,5132046379694514797844845141663889),(1899,23112314196858995719212315159301729910949373411344),(1779,212282743677969504125117898558138181463243654099394157797150375947),(1190,549028694848363991534713362340834128200921456020963173603303057072322758960693727756504399919)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165158202356208281 74202060883826 128142679529167134 71993704371396014) (.w4 297176047950432234 15551945851997698 135468209989157310 266205786023464338)) (.seq (.w4 138143072676807438 126315931046055470 20058977007246098 274553050776148074) (.w4 55945078039190153 15701329093795394 289570167580857854 212306411870029766))) (.seq (.seq (.w4 123077864970852134 41311012216840442 132231247681488018 19492969145503238) (.w4 134619296730389902 141937689168777046 302378387245436462 135325805958729250)) (.seq (.w4 180781178952327726 262124042397617666 127861719759787370 122375092351337002) (.w4 266208642270826046 101685930130345530 214841658112024850 198935710507274678)))) (.seq (.seq (.seq (.w4 290702269532539770 105485996805132546 78886108924938474 70159787671095366) (.w4 94367374372833222 81278233927551606 138137953125468814 141937684882722542)) (.seq (.w4 302378387245436462 27517179121438130 135325805958729250 53833495009272366) (.w4 281973109377532594 494215505583938 140108174837227338 26108219341083766))) (.seq (.seq (.w4 19493359915696130 3733475603847274 297277848255135814 127723116889708550) (.w4 302381204743851562 38922576608663559 266205420958717958 127579145496629890)) (.seq (.w4 135322992865124754 281871400169969770 84659038887283325 297310643732947042) (.seq (.w4 281830735357609042 94936418884979806 138137953112235406 141937976937484022) (.w4 302378387245436462 20058976914180842 198936294793085358 159570522789845098)))))) (.seq (.seq (.seq (.seq (.w4 84659038887283325 266207856320913506 138137953070940934 127723490613595894) (.w4 135322980133178922 15131365241034087 25973416400625702 243863679818601590)) (.seq (.w4 274544379248841941 133639636161730145 45816888007786506 123505428998720382) (.w4 2046317971317366 2182227829136146 19500519470990654 105063840282514766))) (.seq (.seq (.w4 121387271541822630 103655301302782570 105485021774285310 290697197138151362) (.w4 114493436503203210 95211597648563698 15135162104483386 134624244510556230)) (.seq (.w4 138278707750965078 127723602276978250 98314363472252682 126312507950301966) (.w4 307867385593140758 185707267142746219 270709858194891066 128284305896051306)))) (.seq (.seq (.seq (.w4 218076571583975610 138136750448120810 141937689177427694 69879270475238802) (.w4 71990938369070066 135460672299663466 127300956181827114 307867385593135674)) (.seq (.w4 105625630409295142 70160990264429178 70441911198485430 265223710743169982) (.w4 297309419657037138 124765494971666306 227502843783486542 128849098383623278))) (.seq (.seq (.w4 54115061166706026 266205043113658226 127723486474473002 135325806057688818) (.w4 114498816994550318 138277487936475574 127582667219079106 219902937706602898)) (.seq (.w4 159561967375683334 265367494550691661 276480812587620646 775694727316766) (.seq (.w4 38914656434847762 19495537428860490 39901025759592526 214984637541977658) (.w4 81703594581100586 135462832643706242 27514292808781346 127723486474473002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 219908396609113842 105308014580797190 90854920073317618 309132184623320038) (.w4 138278707750833694 127582667219079106 309168790825406214 68051413940116405)) (.seq (.w4 53833494971652202 181943939528983218 132372466290728781 66081742063210154) (.w4 633342331258142 50179625507685046 198800774616941678 290271763486279226))) (.seq (.seq (.w4 80296292759966770 158549845354940358 38914373061780050 159529853665215598) (.w4 128849098380085014 2744975979515842 69878407289052558 71990938369070066)) (.seq (.w4 20058977014713066 302378387144900714 126316004054077270 307867385593140758) (.w4 94371141113385399 105489080516936814 217233869087378810 138280945368369386)))) (.seq (.seq (.seq (.w4 302378387245436866 200310994445600766 126175034796346578 274514803980305506) (.w4 70160517870718330 88034793192885174 138278707750963858 101827337496104522)) (.seq (.w4 2744975959722054 69878407289052558 71990938369070066 20058977014713066) (.w4 302378387144900714 126316004054077270 307867385593140758 207764905965322242))) (.seq (.seq (.w4 128003462337595990 196548275644473602 233837413756502442 128283408313686338) (.w4 130960263864194854 23715656267534442 128709301446443338 19495249660939854)) (.seq (.w4 73541898476126286 121670052079011778 127301192214972414 127579372863685178) (.seq (.w4 134619305423348114 135325806125321734 50743944607932974 55951254294695810) (.w4 39899535610154690 126173252153183806 182610797598936634 126598857723679722)))))) (.seq (.seq (.seq (.seq (.w4 27374264039448834 214984637541977494 101825817022893146 71989718689580994) (.w4 126312009728068526 134619120702658070 128849098452832086 302378387245436462)) (.seq (.w4 135325805958729250 271383133956809262 12033057402324250 39905178960205578) (.w4 14425878218473550 128854398451912062 135325166107694594 19496070089613870))) (.seq (.seq (.w4 101971335002101299 199779001491988738 140113152858461302 8237809665508542) (.w4 127723602276978522 198237980204535562 19496070070078986 20058976914180750)) (.seq (.w4 13590562993281130 208051289984271078 174025059104263138 42438415362100766) (.seq (.w4 135182478701167806 302378623461297710 141098000587786894 199780569323476058) (.w4 20058977002393166 198936299002987278 128711144274071302 192608316455092778))))) (.seq (.seq (.seq (.w4 281125269783645010 297311154715173034 138275413410783270 141942984862404050) (.w4 95074884396453422 105489767917065307 94366622753819934 200626540349558078)) (.seq (.w4 138278707750963950 68051417308565442 297314066745984430 67911432347518522) (.w4 244538294497247254 132649388602888114 127582667219078730 23714861754556818))) (.seq (.seq (.w4 199776866917352794 126315600401989922 27520250027513394 307867385407016482) (.w4 132927246230984810 2006199738765002 212551491197150 254952868782211818)) (.seq (.w4 183311272342390326 302378601888681610 27514791124864590 128710504154994178) (.seq (.w4 45529301203094926 199776866917352794 135325806126239238 56085702870409774) (.w4 51167141760011826 1937318 0 0))))))))
def a5 : List (Nat × Nat) := [(195,864780745162743819),(1184,170157301932134257338643416783282866626571),(1537,10060706571168318178231062526435406),(2002,82417308156725694044657134536539480075),(1369,3914975519986306001988981021335569),(1732,5731637264177385921512822408939151430862880774),(1950,5753804610046985848421425909492810259535855620),(2196,32071479459752604957757194344296153142),(1126,384636175451967843793108682099903225185413403089649676),(1292,29779489802845869679108397493025729636606878466052),(1413,734174156945743883),(1420,49268339272189571655507979),(1478,32071418612522887123575962337599152159),(1419,1272651629905234732885366538251),(1302,263428364772985066446490160413308246009799903189139487),(1425,42374030951307819190832790153955852346),(160,11068501340776464465932),(1608,3306342279723708570809653019115531),(14,1509908409824255382578372353719970517866980626679419983746427815043103)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183319157911388217 128708232121490510 45534648536993358 72192007275866) (.w4 70020012258563630 302378387388965034 27520280092150414 127723602175659554)) (.seq (.w4 138283977754873606 68611086999650363 192603159204531774 47924978275518422) (.w4 27374264039186690 53129872996371862 83248472854039470 289576360985430866))) (.seq (.seq (.w4 141936658538368554 138281293321539118 68757287757453451 55944712986501370) (.w4 130960779139424054 70020012366434782 2612480527769770 124486528466488674)) (.seq (.w4 141942984862404170 125755016899530286 127297897972040234 48203979205706298) (.w4 126317992505050598 307867385593140786 204848725146638627 155732638789338294)))) (.seq (.seq (.seq (.w4 68752009039251258 230184977744594882 360908273945326 70018324286081874) (.w4 105210251387150134 135037699803512890 128848969616658178 122234406451613226)) (.seq (.w4 23575520105401846 183314605253400866 45537805340053130 199776866912765414) (.w4 198936299004562950 219902937706595086 105447643967590150 204852285644016810))) (.seq (.seq (.w4 65099925376538634 135182478650447210 198232886386691930 125752873778351626) (.w4 98454688590006466 127728498538513166 135325805958729250 81985699781124654)) (.seq (.w4 289567564828052994 2049766902009150 98454856093862738 135463730357014362) (.seq (.w4 198232517168926250 95072101316890122 219902937706595086 229718829005475590) (.w4 2044608491489166 131946989530454550 124491536309489802 27514791124864586)))))) (.seq (.seq (.seq (.seq (.w4 19495868206616074 53129872922837170 126317992505050942 39621479201969714) (.w4 219911720922192162 289569557897843803 219906455285072646 243414923433320850)) (.seq (.w4 14012045188335202 51159380603109746 2642558290562554 200061498778522753) (.w4 204847247704395210 105625626117343866 216530907495074742 68752670487284754))) (.seq (.seq (.w4 192608068353722306 101964390046960366 105203778933032902 284926723935641638) (.w4 183314643975213162 226377459074797082 199776866889959230 135182478711656278)) (.seq (.w4 127723602285760334 198237980204535562 125752873778351626 126314797067472270) (.w4 20058976914183730 199821444459468906 69878579089186185 134618162917214154)))) (.seq (.seq (.seq (.w4 92540414479142742 182610753558777242 131526521082255651 228069375669898898) (.w4 63825857632474230 13581964385912178 24417956377722902 240491894135653042)) (.seq (.w4 89022833102102373 137856177384792322 127582430974906194 31279627549347590) (.w4 254953006283689670 25550814253220322 7530862258623606 26107725403591254))) (.seq (.seq (.w4 12596007355875342 240450722579677870 16396636825524282 127016792484810122) (.w4 107878684364706834 294213856221661502 14707512331931138 199921457030436398)) (.seq (.w4 128849390508376618 127723602438589994 27514791124864402 135325166107694594) (.seq (.w4 199956714533233198 216528540900986373 70301246692988974 151787951807989698) (.w4 135041732590379106 198936299002990426 127586657213156938 134619305423348114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 219902937706595086 140075083352182534 129693557769180278 289567831141455210) (.w4 13581964385916462 126458682868703634 219911720922191382 224691395574599242)) (.seq (.w4 124483169635734046 111818353862613098 291683076940302694 135041732633496014) (.w4 240418227996659546 59746476428034466 23573531489404390 128713257276608050))) (.seq (.seq (.w4 126453472972049954 127584634443077142 135322992865124754 23618109037942890) (.w4 192742127152602953 141937976903409838 199925726227795722 127723486474473002)) (.seq (.w4 20058976914181874 135325805962006022 250976009253626414 54262893987958450) (.w4 53130392746263926 281405026725855238 51159380603115590 302374569072856638)))) (.seq (.seq (.seq (.w4 14429430229571074 50178985652715786 135325805962006022 158689602502369838) (.w4 128283781919874882 300411129091788206 46796862061349490 492604896642322)) (.seq (.w4 14003816108982278 199785766181470598 50178796826069454 94928155420328346) (.w4 138137953143168398 128708653032083190 302378387238227534 126453472972049954))) (.seq (.seq (.w4 219911720922191382 135044893810136627 782764477552787 218638237236404854) (.w4 304213356181391310 108301150277405250 297309406623763982 207522660111549182)) (.seq (.w4 48204211367515690 20058977004486986 105205200477818290 9359483322958378) (.seq (.w4 266205043161239050 199921513046153362 138143072676807438 134622118624300590) (.w4 124065405824508462 127160368902904030 123216966118220026 8237809754379858)))))) (.seq (.seq (.seq (.seq (.w4 47217841809589542 14425878357671938 198229364499877454 19496070070078986) (.w4 128150320248855950 302378387144906290 219906455285206870 270538730762604274)) (.seq (.w4 633342363633546 57499847510131450 281302785234110358 297311249239447549) (.w4 128283781896281914 105484888651405366 106892628718460998 19498234665961450))) (.seq (.seq (.w4 289570592985259406 128849390523322098 127582667219079106 27514791124869522) (.w4 128710504154994178 135325806126239290 187818603286209070 141093642207561506)) (.seq (.w4 309280038787157690 147848728106569366 61150440859960590 128711144034993342) (.seq (.w4 264200045959908942 297879898620628346 290700246602943458 127863227347961166) (.w4 108301644145690578 304206960943763238 297030100735954098 138280627500941866))))) (.seq (.seq (.seq (.w4 135463730357014094 128710482843995690 127303159337781906 199636576081740346) (.w4 307867385573608970 119002829148625002 102671568230125114 209918865280800062)) (.seq (.w4 135041732633496018 181448400037285722 57495221926436742 127862093403723114) (.w4 128283781896276334 264242758418899398 199921512962392482 27520250027513346))) (.seq (.seq (.w4 134619137809649186 127582430996795222 302381204904546054 295478805805695547) (.w4 185426619874648466 32582770969222026 309131390031041130 274512321475315982)) (.seq (.w4 230744096589420154 161077910268871086 105484888651405258 125611702429360198) (.seq (.w4 297169412209973338 135041461988819726 122375173988486914 126602547092325710) (.w4 86632048197831082 163365147873317078 0 0))))))))
def a6 : List (Nat × Nat) := [(562,1082022163810621785085901512849),(1284,16086430126519553859737),(1608,1049833606726160587886711865384),(1708,500954136711253612905426879122484924391428),(794,4198966401709573441571570979053612),(1572,76472195966015849148735633),(1998,2832367522433098042664270258466250873588793350),(138,968632225837426944751182270653850646994006432317572218891),(2161,631420754038468117150283923514),(603,5132046379392283369975980691316860),(142,89616707608587),(195,3306349712201012625107175658848260),(1160,3588048439540714061672669454563308230119964513884948732443195869868242290086103339130722633998342)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85926453758205989 141936753020176326 95218138728435466 20058964122603354) (.w4 307867385593138722 114358290075455054 163334919875662830 127297670368398894)) (.seq (.w4 163370434975438954 289573268546063877 288726743473922322 120686762231924738) (.w4 151650092139613590 86204930794786354 70159787693641010 94367374584907726))) (.seq (.seq (.w4 141937684882721406 302378387245436462 126877897478704678 219906210459615802) (.w4 140074434812120838 243547638791216818 160230964079953154 127863914470507462)) (.seq (.w4 127441641959656750 138143072676814222 118751364062055982 126602207752034345) (.w4 45108209883093750 127723576644665362 69313825166003754 28926443677353474)))) (.seq (.seq (.seq (.w4 135322984160764306 219902409426936366 289570043226002707 140112465641934350) (.w4 46374654004763678 69314095780003842 127582430996926026 15270629637562770)) (.seq (.w4 219911720922189350 106611805480648782 77197680080000078 142781787626735610) (.w4 212168298637893902 189793576263420934 15270101356711214 126320019844172446))) (.seq (.seq (.w4 178532008990542438 138137953050102962 128708558542802682 127582667219078734) (.w4 127297670368403858 307867385540447782 9367629855299690 68475499018912922)) (.seq (.w4 290695419042240427 138283629853870474 126878176625627074 135322988560452522) (.seq (.w4 243413686552994194 187680499623988914 128711144023720014 268774777752456574) (.w4 501057381926517 295482143056141442 132508384972972130 130959160080927142)))))) (.seq (.seq (.seq (.seq (.w4 53136603230576014 9365547703665934 134760261955030770 128849098465677054) (.w4 105064407071917978 51167304873217582 297316991617008794 178529418860105250)) (.seq (.w4 307867385540447782 189929145975019626 197809935239024142 13862889628696950) (.w4 10203478643645834 256776971329539526 130960276749619086 53136680617709634))) (.seq (.seq (.w4 128849098378380558 108301369304090522 296467378287216046 127443243991237178) (.w4 210762512862089762 127301389789761030 127723486474473002 307867364118302470)) (.seq (.w4 278174597269329767 70783251711858 68472720367884134 297316991617008794) (.w4 178529418860105250 135323005773483558 126453086611120686 127297670527131882)))) (.seq (.seq (.seq (.w4 135323005773483558 140076865681695278 46375049224067402 68472720332226946) (.w4 127974051402285478 90005500094909554 8094538067679430 266069420908020106)) (.seq (.w4 28928569686425614 46655905581957410 177966829904403854 126314827366729706) (.w4 135182470125129458 68472673014976078 44544679979975078 258191914171567022))) (.seq (.seq (.w4 132367651628715566 128706054587485834 278167647924199826 127443243991240202) (.w4 219906455285600802 238343808105947694 289567693899505038 278167647923282102)) (.seq (.w4 134619266653815962 302378387238227798 68472672901467670 163329744495513150) (.seq (.w4 219911720922189370 238343808105946282 294641248618356110 127723486318232818) (.w4 20058964285263402 219911720922189350 641756291307911 28928870375824138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88035055004491150 71784090373618 128849386225080710 127306286073450030) (.w4 127443243991238554 219911720922190370 106894956591094151 106613480540704602)) (.seq (.w4 285310321431483218 47788643231798422 128848969616662114 127582667219079106) (.w4 302381204904546054 276483070612965274 45113797501976594 34555943252197378))) (.seq (.seq (.w4 266208822659449942 289572255090807938 142219082495366294 85225682608000406) (.w4 86064429515870422 70160208548530130 175009199319485374 299846134778896454)) (.seq (.w4 229895939329818854 134478786978320114 128708653032214270 68472922123079246) (.w4 163329744495513150 214276680847132678 127579145345109538 135325806059004306)))) (.seq (.seq (.seq (.w4 214276680768365102 163329744569696546 302378387238227490 219906236141604374) (.w4 272930159963082502 633329589493426 44544791643226114 159253304136011258)) (.seq (.w4 239747653838504778 135041732636774130 302378623461297710 159252590940491186) (.w4 282961054992110278 778344840888998 44685533625253894 134760360735998242))) (.seq (.seq (.w4 127723202840956670 20058964285263402 307867385593138746 40604880676127786) (.w4 124910187305341474 271693723532730686 140389649755997426 29632515095567915)) (.seq (.w4 134622724129627534 135322988560453462 258155055681184146 124063366826106410) (.seq (.w4 69879343639499598 134616646964283738 302378387239276374 126878743502458426) (.w4 219911720922186298 69313679171060778 49050800975945299 294637146654974022)))))) (.seq (.seq (.seq (.seq (.w4 105203894892824518 273110160951546822 127723602285758386 126884073608384266) (.w4 219911720922186298 262972259987398227 171348023095923422 4857386880145630)) (.seq (.w4 75430407110718 2753647452686234 190778498313817662 15278352147483562) (.w4 138137952966083626 163335083092414030 126878743502458242 219911720922186298))) (.seq (.seq (.w4 56374716398739027 162199961831146150 28786861673219318 37366406721241534) (.w4 138143072676814222 163327094459797038 135325806059521946 118015613640745518)) (.seq (.w4 151365344283003270 190778498216960038 297311274995616774 127582744535305978) (.seq (.w4 72272610970378642 126312507949911598 307867385593142866 193165735599706627) (.w4 71286013974219726 80011858584046811 73678525530050826 76634833134880710))))) (.seq (.seq (.seq (.w4 81138372592209282 60307385036410646 304914179012887214 153621464795778586) (.w4 266066354255497410 81138424180706522 128283459801256598 177970677990760482)) (.seq (.w4 289570592896780266 138143072676810690 60345306394594862 165867460300575753) (.w4 70379489002402 270994726121708298 142506012280952138 153618127563197966))) (.seq (.seq (.w4 105484991739267018 138282702215514050 81138926688997130 40604971012132214) (.w4 37369675340910142 141939188240417590 105206617757781846 289569557791575598)) (.seq (.w4 302378623461297670 74202156928979 193445810237147658 107180919883631490) (.seq (.w4 212869327478131578 37366685830288242 128290344604336690 71288646985126850) (.w4 134624244605061378 72273031864979286 56200750 0))))))))
def a7 : List (Nat × Nat) := [(1514,10425473002366266194980537760981003),(2106,72844680448239130819231790),(1909,386136041518411360828816677745446209279032943796527115),(1976,1272650117641155587220097458187),(1522,626460229353574815728189825181),(1160,734154915492347915),(1834,29322804019521678935350050261121984524770573787142),(72,320296855652173852298432079872416358002611696970235933),(1703,39190081114559440334871015270976896599491405414429),(1940,49269593772411262976892939),(1152,49269593772419511461879819),(822,42041642840054336608588278822945824846),(428,57223649573499292041660788307821330907135918796961569175549052637463573561355)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 106893887000874517 302378623461297670 59885800644970163 140108209230122634) (.w4 78720351280658 60315005301884238 302382828266522546 128142095300365898)) (.seq (.w4 163335250603350122 125610340892581459 41875748754361166 119560347083934294) (.w4 274372713682502070 147851691749215882 23856398043121390 60165282714943502))) (.seq (.seq (.w4 54121245877405366 99012750921499942 81282597645780302 194010542679853762) (.w4 205973126266817942 72272817122383238 266211004542681650 302519365329947038)) (.seq (.w4 127579145345113682 135322992865124754 128854565955639402 59322554533714931) (.w4 23716090139188574 19779662514814978 205978336034754014 193869805186124190)))) (.seq (.seq (.seq (.w4 138137953137662038 128849098462662394 47782582914453258 273110328390127154) (.w4 127582430895607318 219911720922194322 59749920896883699 131519198143612655)) (.seq (.w4 132370464983418542 130929895224839806 171524172605362954 59889296861499277) (.w4 289854090685646314 124484213268350246 70019474274097258 145741793202607930))) (.seq (.seq (.w4 138137953070940986 127582431002693366 93137162648363410 296325996621537349) (.w4 297029091351398342 138278428515967186 219484015194083266 127582430895607318)) (.seq (.w4 219911720922194322 198373237363876071 7952666828806974 73476276815410) (.seq (.w4 38219494545497370 85783242255565362 204008423514639934 126177912228092006) (.w4 15129630051999782 138137953015106950 72272413389688394 126881543872908030)))))) (.seq (.seq (.seq (.seq (.w4 302378387238224442 128149817813311718 121536216561817706 289540198521438486) (.w4 2744456432785554 127582431005576946 140069229306646278 223987760783364822)) (.seq (.w4 124064891475791326 67070284634325114 47217493919728934 73583595686818) (.w4 303643267937929170 266207581381527958 221312369950918930 47789210166562366))) (.seq (.seq (.w4 138278797944884670 121671692721393230 126881543872907270 302378387238224442) (.w4 7956652410740966 135323005875724694 180188213799100974 226379520722804814)) (.seq (.w4 28648950292090382 101826109073590514 70159783529221042 221312193732478914) (.seq (.w4 85922854503647634 122374087381557286 138278686279012082 72272413395849154) (.w4 126881543872908030 135328322909703726 7960711389809239 128149817813305942))))) (.seq (.seq (.seq (.w4 219911720814841606 251711667515326691 302515474003073110 127582667219082834) (.w4 135319707204657554 270540972653617710 67456699485849458 228067137885243114)) (.seq (.w4 270567823553005326 158686017337984303 14573238617149855 256921016151769902) (.w4 138140598904757326 72192035720946 158683577557786122 205973126111364398))) (.seq (.seq (.w4 135039881442822550 292667393115754234 96904312773871558 82124544327093818) (.w4 127862093425086402 126453924042577986 219765503081651794 302378387137957398)) (.seq (.w4 128854565956292142 209350098796255338 7960041250032966 270567823553005282) (.seq (.w4 215967961694146014 116469203093883286 70441391475592314 42293700505044934) (.w4 127863923102124090 219764094246655958 134903550592485814 128849098465677054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20058964122603458 106898456907682338 96901525553090090 135325806057688634) (.w4 163189113199108654 219906124496176614 56367200448446691 53557578608869390)) (.seq (.w4 131805638094685674 252730802869177810 6546017850433389 130957630926816938) (.w4 128711144110627854 140076698017661346 152946879977689338 256779282093908065))) (.seq (.seq (.w4 228209881289137550 6264641698070754 134623119368060930 127723202853801814) (.w4 163326162608131626 295482211654503106 273104955195330122 47787088469757702)) (.seq (.w4 292355227367055398 86626108239187918 138137953204898830 138278703455735546) (.w4 127723602438589994 142394111054515734 70375229169185 228212097288831158)))) (.seq (.seq (.seq (.w4 68337115257574910 128854398371044894 163326162445861434 14710995555913222) (.w4 273104955239374886 271313404350107398 46801655394015453 494026467902738)) (.seq (.w4 181481410006548486 204706462941253182 86491306477953378 102670130318739442) (.w4 189224969843843554 109145128513505722 289576399827575042 128708648736720610))) (.seq (.seq (.w4 20058964122603086 163334189738164510 127582443879467998 302381204904546054) (.w4 23856724665861859 295482289126182642 56401426892918346 285209255401953901)) (.seq (.w4 211301666325750 14848112138454594 297311249280074878 120827044602383914) (.seq (.w4 273104955301503182 285246415697284870 134623531633283925 135322988560453462) (.w4 103799353435070866 291962541766936518 289569583651686846 297311274988543914)))))) (.seq (.seq (.seq (.seq (.w4 138278703455866710 126884073608384046 127441650558239290 219911720922187490) (.w4 278033868475502907 63832940014536102 219475010323750 44544778943397890)) (.seq (.w4 266206099564863790 289570592845534146 128849098465545970 127723602438589994) (.w4 14851659873976890 273104955333739646 61998752857917362 298897952067751686))) (.seq (.seq (.w4 295478359184838905 155165196461482166 302376385783202214 126452940497423946) (.w4 219911720922193490 29631126535508514 124067931223852978 96765924731719350)) (.seq (.w4 78492724303062 192885394386912058 138278797944888334 127582430996925906) (.seq (.w4 121531805513748026 2467641529402702 126454525233799374 128713828467940946) (.w4 84344652789260690 266207581496477638 134619142113007282 127723391829086038))))) (.seq (.seq (.seq (.w4 298900468757892650 269441923727036665 297035589542281394 155172313179293590) (.w4 120832151039182158 126878777914761618 163326162445861434 126454525233794430)) (.seq (.w4 219911720922193490 51158079426698255 128291487067211670 134622161652620686) (.w4 302378387238227798 10066641003810326 126454525233795618 219911720922193490))) (.seq (.seq (.w4 277147474198994982 40463391811239942 239746621981688874 40463172575501986) (.w4 302382205350514214 20058964123651658 61995304006782522 307867385642683914)) (.seq (.w4 67210638854166634 217658649791635894 134901098224357738 127582431002693366) (.seq (.w4 163326467387367826 61998993485925898 219911721031508226 50033953227047075) (.w4 132508384758007690 239781510818496830 0 0))))))))
def a8 : List (Nat × Nat) := [(2059,85405495157415090082353761539057754118),(1218,86070677030582452535231653605412012036),(443,116744752050116671675318050037606380628987066915536900),(661,626455996563553508212487888942),(1940,734174158758092811),(1922,85408050778171209868894478542171521030),(331,23202765913202511237593920932959269086363090206724),(1127,4259788081074364764469367352678442850125856774),(56,1277592809858525819720817704964),(1086,85406103602461566522171927483469905926),(400,705104279792399959691649193994797187211275),(2026,403605933639949580533472829451),(692,76473450155441879463297068),(440,734154915492102155),(1102,2292152468552248915211441250861060),(2123,42374274293171669004338552511459106833),(1960,29322246431471786405194019050926985536240730816516),(1795,734154916566409227),(40,53198750354701835200634891),(1703,8120729013953469095621514359311434188807070505369019471951532178887428921772885508102)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14285209626154197 278173184094699918 128711144104592814 2463346393550414) (.w4 127162868524948127 177406117483317962 266212275977522482 5708705448796074)) (.seq (.w4 224553661434105358 134760261955030770 14425899766451966 126878176753815050) (.w4 108301395070091834 302378387354624258 307867385593138746 229371906014381098))) (.seq (.seq (.w4 151935063064515349 69878737873214858 111397117338126278 266207611512889462) (.w4 160520170267418538 138137953074349978 138278703455735546 163329606908972566)) (.seq (.w4 105062427103534674 252703233561267758 219906236404534826 258719393080872710) (.w4 70375461821142 229333096673779362 128849098618511274 14430576875340346)))) (.seq (.seq (.seq (.w4 135327429555455714 305154367495152174 266070606383352790 70019032986617850) (.w4 169241728261229658 134901098224356682 108300703608278774 127439030518190795)) (.seq (.w4 121534533085500106 163334189738165986 302378387238227514 307867385407016470) (.w4 56796816251918442 19774237997989906 2469900620471518 125752878007918798))) (.seq (.seq (.w4 302381917629122470 163327055884517810 289570060405873211 127727360529996346) (.w4 20058964285263402 163332566409481990 278139671655026046 266208874337077110)) (.seq (.w4 134617608928696262 135041732633759574 163327957641530902 127722476992004530) (.seq (.w4 127300771498233386 307867385593141818 56648855806188091 777365581532838) (.w4 266209625947045902 211176603435860318 2471322247954750 9366252347924686)))))) (.seq (.seq (.seq (.seq (.w4 128708648736722306 135322988560453198 121528923698438702 15279245450347922) (.w4 125050242749896810 128284142844418619 297176254280437282 125749557996493370)) (.seq (.w4 105065519403435942 307867385507155502 128254246721755242 296472351939298434) (.w4 127582430974774806 246334206337683206 172337051075153558 778104315905306))) (.seq (.seq (.w4 12316478141169678 229050603748262230 120684597705113670 41451075395196870) (.w4 275778967498064138 128849098434746938 126884073608384046 219911720922186298)) (.seq (.w4 50176623367097846 236268042922688946 289567457480611177 128713660950579202) (.w4 68891612700937774 236231776196432418 258787767886483206 295478431991534953)))) (.seq (.seq (.seq (.w4 163327957742723474 135326304275333554 222690282447381038 217654410653402238) (.w4 220170802632646 11188632482682794 121527433345833326 163327055693940114)) (.seq (.w4 9366939493010994 127727661170756526 219911720922189354 213150839911850386) (.w4 277044393674872874 289567667908976014 127723486318239366 20058964285263402))) (.seq (.seq (.w4 15276728659676934 220579220069352542 163193147251164818 286331796756568450) (.w4 223702257297857314 141093642199178930 49049061374234298 2752835666117926)) (.seq (.w4 125752878003981926 243266279891208102 129725980539683250 200482577294366845) (.seq (.w4 65939540040293686 246649906820089090 276486889948250130 132649388611145394) (.w4 49048666169216910 129696585578775846 120826344510656062 127582430996925906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68894838121893398 302381917629123966 127864992516997554 274939752451611194) (.w4 62390283210662446 47781281531760242 127868398659108934 302378202449910330)) (.seq (.w4 135323027216078954 236268042950222382 130958060484232465 270853572103049870) (.w4 29625243701151014 273705941409931446 128283391073130781 275783941151071630))) (.seq (.seq (.w4 138137953233081646 127722476992663062 270893708575182378 273812302188320621) (.w4 63832940014541018 214939503493182 44544778966073346 295478835816241582)) (.seq (.w4 273673119477599754 20057194758737486 128711144274071302 231338124956992602) (.w4 124063353817080081 174059977251030994 289008295693061685 70160264427804546)))) (.seq (.seq (.seq (.w4 174027683336622958 127162855655018458 40888125418709242 231305822393533594) (.w4 135182478622917426 109142401328418310 127582430974774806 297316209932968142)) (.seq (.w4 68900228407172706 307867385407017506 103484298285619306 266069528264772570) (.w4 84233974563538898 134618717080586226 302378614878048086 198095072842582954))) (.seq (.seq (.w4 273673119502769550 128849098465545970 126884073608384046 126316880172614202) (.w4 307867385593141818 83106752026941871 14856191010213438 203862110990704754)) (.seq (.w4 138137661000850962 137997314378632954 105203375048036186 289569583743438378) (.seq (.w4 20058964122605998 39202101680082694 18936353220301346 214969667748326) (.w4 23859851215044610 132370825604170402 244540235921559230 62981943969128090)))))) (.seq (.seq (.seq (.seq (.w4 128708275159893750 105203375049215566 20058964122601474 126318954847340522) (.w4 122098999004305978 127861719742219354 219911720922193426 79694207881762)) (.seq (.w4 270153114394893066 289433179713244706 105203374948032762 289569583743438378) (.w4 20058964122605998 28926538203073934 307867385640586802 292243994114758762))) (.seq (.seq (.w4 135041736931740706 105205492479496014 70162977914849282 225400083484969958) (.w4 127300938795913878 40604017650245674 123223915364287642 127581743799799746)) (.seq (.w4 126878743502332306 205834436167044870 103797220067054414 73678319339636674) (.seq (.w4 134619133748249062 127582431005314902 126316880225575314 231310899045404422) (.w4 219911720814844474 127298980425932307 134760777387543978 127586657241861886))))) (.seq (.seq (.seq (.w4 134619305423348114 228598276172222014 99433425790766446 8659240403274402) (.w4 126172719531236890 81842708765805918 156997352203160966 73678495509318618)) (.seq (.w4 70019045872835978 84233961692399554 86771303857460142 71284790087196046) (.w4 231310899105171458 134617510218370566 127582430996795222 135319707204657554))) (.seq (.seq (.w4 163329692994445870 73679633612970555 105204959950869422 302378623461297710) (.w4 126460722976691119 73678697431766686 302521937930687010 127579145345112634)) (.seq (.w4 219906180407304594 127268933984521990 123077830732875518 231304198936793306) (.seq (.w4 138137953204900782 72131800461151990 219765502992910774 20058964223664534) (.w4 219906223519632938 177299035551895302 300545346844298801 279940618))))))))
def a9 : List (Nat × Nat) := [(1703,802123417206276490117940908441574361427199045734495220894063130689547),(1202,5132046379392283369969382950404208),(1160,89618519957515),(1959,596736368529118524437600657454),(1944,2596428233035621470246938492321796),(1236,603022727829471149935090948808667657642038),(2116,72845418507162066019967133),(1919,631411989510729847626668318766),(291,403612279246011370334914461724),(1678,89616707756043),(1259,6014291643305757605899),(2135,466923916246378438597650159893520660405971824698995030535828273195274320612794397)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 217232511703261533 105344469097062470 86203848429341302 127300054146812298) (.w4 39905982225647358 138278707750964742 87472186692276162 302521937930684302)) (.seq (.w4 127579145345112634 135325806059004306 300585500418318894 266069528359540049) (.w4 70019033004706838 218500712438892586 87473758637859166 134619094939273218))) (.seq (.seq (.w4 127582431005314902 135319707204657554 302520215646446126 27484405391235642) (.w4 163329783047979834 226201169018951166 224832022481274622 292247134913105734)) (.seq (.w4 135041736931740026 126879057096150786 105350881376669174 141942984862404362) (.w4 224867541951122990 125750116282734877 98173380258139642 223392638373268110)))) (.seq (.seq (.seq (.w4 117589644195340058 113086186244475986 70301482942663770 86063604861831114) (.w4 99155807687346566 224832503761805562 127301278151282510 141937891194116526)) (.seq (.w4 297311150461881374 302378623461297710 110974982158719223 101826968107028534) (.w4 85782129885120462 297029495169027042 126032514682129974 297311274995620086))) (.seq (.seq (.w4 126881535281660686 236237106388730426 105350881454006310 141942984862404362) (.w4 307869966789709358 194015691361980250 68751103007596798 127303919509245490)) (.seq (.w4 135463730357017006 20058964285263402 302520215816048390 177267703683553850) (.seq (.w4 126453473072421111 126878743601026746 302524626586763834 237324026298833466) (.w4 289710600327335902 204143628862824702 127723391829216802 307867385407016470)))))) (.seq (.seq (.seq (.seq (.w4 121533532301238678 207660240964851471 80293359350124094 219911553501824966) (.w4 289572366887358214 219489181049263022 56091807158699438 265643922678681282)) (.seq (.w4 125891760161231246 302378387238227530 302519068791737878 50176846825724474) (.w4 126312357660001390 307867385593141494 127271046986801190 188947098358061366))) (.seq (.seq (.w4 188978528913526078 29069333065434861 36527144340882766 126878773716516866) (.w4 236237106388730426 126312357627893246 86203857064106230 85922373485273158)) (.seq (.w4 289576554470380486 302378387245437870 219906455285206978 36493292492104238) (.w4 127302824493778806 126032519127965954 105345624519678418 85922867373606862)))) (.seq (.seq (.seq (.w4 300553971013063622 141937977021107718 302378387245436462 307867385407016470) (.w4 219909534939550242 172304732568100902 11192463594030346 9784491745280070)) (.seq (.w4 124063981056101894 216387644383627962 111257616936542278 84374480156691406) (.w4 126454770098569634 142780387482208646 134905805573525474 128708653032083190))) (.seq (.seq (.w4 163329692915797954 266207602941567014 138143072676813046 236237106361994798) (.w4 307867385407016470 62986929405139050 291650358868640838 138278690533742386)) (.seq (.w4 132371443086887326 14707310371606198 127863867314472270 177547031243458022) (.seq (.w4 165862984874524674 127298980431862046 300548821308872498 289574243749267870) (.w4 138278797944886190 135463730344824394 20058964285263402 163329693076360966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177300762062037398 777906635610273 41878471769661754 125891759989916682) (.w4 91412836372254282 123077560004578446 163327386481790490 151788329803907350)) (.seq (.w4 151647265845610846 135041732673211822 302515843370781086 302378387367205434) (.w4 219906433810370390 172304732689731334 195555811675538698 120682857975978354))) (.seq (.seq (.w4 219770511062933542 126313427164143866 111257616781740730 85781635963881822) (.w4 266207602917706122 134760261955030770 127723198558834430 20058964285263402)) (.seq (.w4 163329693076360966 123222382161502614 29064195299054510 123781827320678306) (.w4 229191461608038514 137856585467625750 163329783112732498 128851215857549874)))) (.seq (.seq (.seq (.w4 302521938080895942 127579145345112634 219906455285211538 175823302965273134) (.w4 119280714463649562 297311824751430074 194010486751560866 290696548734012934)) (.seq (.w4 101826860726160678 70019032973511602 178105913671092626 138281289002328102) (.w4 127582667219079106 135319707204657554 219909534939554350 178145337261100462))) (.seq (.seq (.w4 122380083204653701 135465749063603878 72272426436202026 229230313887960622) (.w4 9786415998114045 56090883581476942 297172461759172146 128284297291957258)) (.seq (.w4 224829308044645318 127582430996926026 135319707204657554 302520215646446126) (.seq (.w4 224868731735841338 184157140357292101 15138117083400586 42856770917305734) (.w4 141937689177694462 121532230820892426 196539904675874362 163327386456231414)))))) (.seq (.seq (.seq (.seq (.w4 127303434344271434 126882055136680182 138143072676807226 134622118624300590) (.w4 219770651561796142 27514619477302654 128849098389128394 127303434344272418)) (.seq (.w4 126882055136680182 138143072676807226 134622118624300590 230001557939102254) (.w4 265649948794359294 14428923423559242 776686918896934 11610844982477150))) (.seq (.seq (.w4 39905776068007962 266208668080473490 126881707081144114 290697068336975702) (.w4 300688266013903794 123216283128111362 135467041926353838 127723602438589994)) (.seq (.w4 138283977754873606 126038793980124543 132931172890778702 62564773815848410) (.seq (.w4 492604874753306 12033431167631362 85786124204704074 219482786987314698) (.w4 43145113400970154 128708141851935854 177262626979515982 224832022640139662))))) (.seq (.seq (.seq (.w4 20058964223664534 127723486474473002 307867364118302470 203723851888235439) (.w4 231304198932990346 208932925559213574 236237106446011938 141937890931052054)) (.seq (.w4 307867385507286570 219911553421086450 219343737362096687 121808745272385578) (.w4 80296954341559718 135463687490570182 127723602438589994 263503007314153222))) (.seq (.seq (.w4 6544316831178762 130678750330814662 270433103455915602 289568840719212946) (.w4 20096987475152398 297031947511210249 126032518977359418 122373902783283770)) (.seq (.w4 203723744385633842 135041736917584614 122237219649031726 251992523769158235) (.seq (.w4 236266784582342394 23862844757574285 6403755436343306 235528453943005746) (.w4 127016736454679098 224867108146449882 0 0))))))))
def a10 : List (Nat × Nat) := [(1643,1341991687938990385448512413853),(1652,345748155015781565783196262851401432145931),(1484,62569475199424824872378531),(2187,10939539467),(142,27917094300814049663077291678773911584),(1686,8721914030949121600633212185714716),(1678,215076402297539161035193152794298213842949),(1597,6543593647581735666290704125458717638308751810285716144998725080831868938)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182469690774591733 105345254990225478 138281233176004550 122093905186464302) (.w4 96906988588698590 120686255306509882 135322992869445602 81984969851115626)) (.seq (.w4 5567886252218615 224831988086670262 117589609760621730 105485854996499746) (.w4 114216591706752962 120686762216856010 205973048763154850 109285685702762534))) (.seq (.seq (.w4 297030375536924774 68330157322735162 134901098224355234 135464164145303294) (.w4 126456479712087594 219906455285211346 278313535166388683 13582582880473710)) (.seq (.w4 31737276434284550 16396924591080318 121949903509062706 310400363942579314) (.w4 116462829375002014 111397138744937318 106893079751494662 51160158048161334)))) (.seq (.seq (.seq (.w4 120682845207201678 289571142626774590 218504127059921274 232296297750530490) (.w4 134900729007115786 135322988560453374 295658009123166314 205976549182087425)) (.seq (.w4 273382573390102706 197249635216596026 127728666049187578 219905351479135662) (.w4 153025178374573830 279865809237380450 109145128513503246 270432231669957006))) (.seq (.seq (.w4 127582430989459034 128283781936259474 135322116680911618 137718020202928234) (.w4 292666731824748310 74663649301302510 73678336519505874 72130468961916150)) (.seq (.w4 141937977081400238 215999817437875634 179795558116034893 126596701620606398) (.seq (.w4 127720157619757314 195880627281792554 215967652341945017 85647783361973574) (.w4 127581795313978890 209391426242678534 14150433479663913 637126208323730)))))) (.seq (.seq (.seq (.seq (.w4 67774422869803022 202594782088595330 73679887070332870 203864013773147698) (.w4 168682716787050498 127728666049187578 123224692747734414 51161085760178562)) (.seq (.w4 99012682178432574 128009973515226078 168715775178381118 83671737643895085) (.w4 74099161710530062 203861325107629618 289573973016381442 127723391829085946))) (.seq (.seq (.w4 85647989527481898 207942020815555375 108021964563616842 112382438632661230) (.w4 70020033700760066 111397138783609314 105064188027805458 28508414628269086)) (.seq (.w4 134759218261852986 127723490616217346 106892736008359690 96906988595908138) (.w4 16396830103341871 120967747481305994 78186171130249222 202594026189555578)))) (.seq (.seq (.seq (.w4 74102099467765714 79452597980301358 72130138372904918 14707512331931138) (.w4 128003818865364358 134900144706492222 302378387238227710 127163564309941766)) (.seq (.w4 99153475456666354 219906455258467850 124207114997631731 70025140448201750) (.w4 127862256702525398 72134184242190046 138137562128654374 127723477728694010))) (.seq (.seq (.w4 295622820456107562 219906236242396590 21187774925999878 123780083685203546) (.w4 145317596514029486 49899554972307762 53130392711142578 254242274883470682)) (.seq (.w4 285067706238045830 128142653584772118 128286079711644402 302378254067632894) (.seq (.w4 237357659184505390 98625924780854790 59891560153814773 56090080469778434) (.w4 302378404334864126 227892501369785906 260583789901054518 70379525578762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 139828095658034858 103903452788232074 120547205823006670 124765486616744010) (.w4 141943152421441166 302378387245436462 6125798155554310 20063928999551230)) (.seq (.w4 131138865787506226 77921499812493 129412112951613138 96901761678382590) (.w4 142638722302282718 309133808151498698 297169412308670554 15410941819686402))) (.seq (.seq (.w4 126593983078141318 127863742725949878 295622103194996950 127728666144476706) (.w4 126321123654962954 237392688788478058 129415518676915921 68336303559874046)) (.seq (.w4 120832529198817682 145987358995972922 221454838198373690 134760249067112874) (.w4 114212381347384754 20058938297879826 297029804315706962 127723086787975914)))) (.seq (.seq (.seq (.w4 295657966096682758 113791626157824205 107036617407402038 123360620035509566) (.w4 69879558240406350 86063115275798918 290695912930872614 135462454684748722)) (.seq (.w4 127723602438589994 113830516954566406 258464399534133413 51160153899342906) (.w4 38354438175130802 109144596097338938 307863704876687618 70723695487946250))) (.seq (.seq (.w4 69879558240405818 86203857064102278 290697068427021858 135462454684748722) (.w4 127723602438589994 295658498672627462 149927162593351637 254250160421405346)) (.seq (.w4 128142653589495718 242429396912119570 99152174153401774 289567831390490030) (.seq (.w4 290697167111395286 105349068881202266 193868027020774922 138281825851476358) (.w4 135463730357019182 219906180569959978 158263580442857222 46515795265130838)))))) (.seq (.seq (.seq (.seq (.w4 62988420552786666 27239414918875022 98731227655933434 185147559733436670) (.w4 127020112318895590 194713474192444770 122099166485482458 123219220942095110)) (.seq (.w4 119704133801411110 88738849859636230 127722476994893058 297311339603889706) (.w4 115305104931098374 125611711001201834 189227469596729414 135464164145303382))) (.seq (.seq (.w4 127722476983880794 106899195625147814 219906455285075514 114071253144543634) (.w4 138142716182596534 283483989656276826 231871220558531034 124064298845538490)) (.seq (.w4 81278912563186878 197247578032775422 125611367417843834 193869427231363030) (.seq (.w4 119700538923095454 19356170034416322 141943152376090022 27236468653231882) (.w4 74523607714041366 116322959458633922 127582431153818538 125898911275880198))))) (.seq (.seq (.seq (.w4 88740760098409902 147570079215455758 21603855274020542 239609385850965642) (.w4 18789844178112150 285632412939387058 51159943399800834 98308994647923430)) (.seq (.w4 307867016201702946 237357646049643882 127728343898721370 302381204743851562) (.w4 271980167789188487 131379096110830718 18789844117818846 139831411490492750))) (.seq (.seq (.w4 235524188923172582 242281147481265190 126456337736335470 70160517889201678) (.w4 115906193032547254 106893775376422290 138278707750964726 27236838034973230)) (.seq (.w4 116322929518382614 302378387238226858 219906180406905486 65233811386371846) (.seq (.w4 49893357448793794 61159155586498562 219906124567086510 138841773662472078) (.w4 101404085611431675 274309298 0 0))))))))
def a11 : List (Nat × Nat) := [(1597,1109271353408049006821164425369),(1534,42540427827316172639177710341499101200),(1391,348490519863350653388159172711878213607441),(773,190088386258758901230342875834177488017212484138410025),(404,365205879871086932026244357438181756479692767558344848),(1525,120900219836853471453356177),(1686,58337127890971726832836636),(1109,21104029974469940420181543907194413073),(815,76776050792956335528296611),(1377,6021463933329155959309322827124947150843379729),(1411,404099085371390859710023178487899543860860109164085265),(446,1544850549294345007827102266404494719777051212227161440263),(2092,335270489673539057293484725945513925386383555961077824)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81280488972030209 123360512661463082 75367332412853070 95077156373334250) (.w4 135463730357014022 135322980133178922 62846475378986842 89334424460925670)) (.seq (.w4 302380556197109938 237357646049649198 215510342668979974 297169687100331670) (.w4 120546188003056358 114774576535505790 119700538931484062 156152153997511362))) (.seq (.seq (.w4 198654716485502126 141943152376092038 27236468653231882 74523607714041366) (.w4 116322959458633922 127582431153818538 125898911275880198 300126750746383751)) (.seq (.w4 127160184247878114 101410012663581146 115903263864854302 106893079602334726) (.w4 42155643063832122 138278789344068134 123365636399501066 112241254490374918)))) (.seq (.seq (.seq (.w4 90007140807019754 294461548195548934 297170743686400746 121808766484155906) (.w4 237357903839958406 61121171914301698 124765078548580214 226098655582685086)) (.seq (.w4 176417252827794998 105063281817359378 127722597416242730 101405490175872570) (.w4 176453390675413838 235524189039694341 914912011552458 226098922006680071))) (.seq (.seq (.w4 127159084625235202 126180055486497974 101405223797461910 135182461532182074) (.w4 27236468822314834 109004824813833038 75365373841973746 294354593738590754)) (.seq (.w4 135463730357013134 302381204743851562 176453459412585198 100981954819855601) (.seq (.w4 127159084625104002 302378387245174522 101017972355435510 26530809840996637) (.w4 235524201925382782 42438965066924430 81983437676677942 70160517897065366)))))) (.seq (.seq (.seq (.seq (.w4 75367710398813606 3870730024585230 289710462755342278 200624294254284154) (.w4 134478778378291854 307867475708546814 302378387245436866 126875676941028870)) (.seq (.w4 193874954839464538 219906455285211394 81986005914912895 260579310286867834) (.w4 131807446089007482 284219527624458250 65233378595635950 148412378023264502))) (.seq (.seq (.w4 138982502571381930 242281452586336258 121668840734523810 120832361609110062) (.w4 135322966984688390 96900854188054634 117730497631425422 70442632757709970)) (.seq (.w4 290696501374420938 210371125386743638 273946330962534961 45528592697856478) (.seq (.w4 36099167945032354 19355156416501882 80716228864678011 127159131956122706) (.w4 125614936542712931 107321730333348930 127581687963132154 126314234527555986))))) (.seq (.seq (.seq (.w4 128113556322457706 117730742373914746 237779235784690986 297311270889529746) (.w4 297030598903925738 29907985553889386 76636718630114402 127016736635292538)) (.seq (.w4 126878979790541842 105063281783675482 109004824997596714 81278929739129090) (.w4 127728339605851654 210374071882157830 247634798596132489 45669592168337894))) (.seq (.seq (.w4 493377968866674 6693721563267078 914976216252598 136730153043561998) (.w4 76640524016094562 126321291155409786 78885636433710442 127582430974774362)) (.seq (.w4 135322945506189714 175716601009379434 96901065891318594 118293451879812062) (.seq (.w4 290696501341261006 81279174633660570 19351574576827142 119278347904552358) (.w4 297311150524276986 127723602285760342 126321123654962954 237357646049643954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78886469836803846 116322959465712630 117729866271200647 123360628477466434) (.w4 280001169641212031 270430994626188798 219911553409813814 47781208485339694)) (.seq (.w4 77759839677093723 142641814769043682 209490085821878218 123365636409069398) (.w4 80434749600106758 105484888673684686 138278913909792838 71483321911423))) (.seq (.seq (.w4 309553928879017338 143206388316309730 19355156419251678 135322992836414214) (.w4 182998260407935230 188382503523257758 126176675314339786 210336087091773878)) (.seq (.w4 76494671175159098 115337981732653614 105766363605829870 137997323113532342) (.w4 127582667232317274 27236391339893138 122935654336237078 127728335310883078)))) (.seq (.seq (.seq (.w4 76532720456371974 136308674958393509 150383901220867426 92821564132232542) (.w4 183601212695189226 134899216999581826 127582431002431214 279998944739926418)) (.seq (.w4 47781208483630650 180781180014108926 297032888016899586 300164589302255126) (.w4 75791550716643813 95074532219619438 126180227413511714 210336576555385250))) (.seq (.seq (.w4 127582645750926650 120826898405597586 125049388132926214 209461727341125882) (.w4 208400800509528814 136304435825676993 36208879741504866 146613598503245994)) (.seq (.w4 196685551410418313 219903049299593022 196717535957156390 68756974207441445) (.seq (.w4 247770094331535087 78870752202334 128143581291288022 99296691208129218) (.w4 5561465381522886 307872483708571170 27236391341067662 47784193501105686)))))) (.seq (.seq (.seq (.seq (.w4 240984124414042362 45671288665480810 212603089519270 219904148824588290) (.w4 124913678930644366 60730560639993494 297172723666060390 15411203851226626)) (.seq (.w4 119140702840753718 302380852547882294 135322966992031278 219911390128180706) (.w4 270432300296214307 219911553356472086 290661734633906734 94371016505363382))) (.seq (.seq (.w4 128150766886522646 3870450699537722 208365568879955466 127723602285764858) (.w4 27241931852812042 208403746894581270 126458652723714789 302378211101318662)) (.seq (.w4 68332180494293098 244820254963957919 42713945841141166 180890329364764778) (.seq (.w4 127723490606387606 302378623461297118 130821768456476611 238204218622545502) (.w4 19352691129523062 162450767514501894 121952669486350374 89160881919823650))))) (.seq (.seq (.seq (.w4 194575446872100674 101682893415058394 93238605503078470 109988797526772690) (.w4 70159787688003254 280003226775259078 94226628317615938 180921041434774142)) (.seq (.w4 127305899606870670 5566602162409586 208365693411854230 120125362745181518) (.w4 90004787146984466 70722995305122286 138278793653193550 127723602443701714))) (.seq (.seq (.w4 122098999004303114 27236391341067782 219906455387311638 297172727961258479) (.w4 57493349427777650 27236833894537322 129126822961448270 128150028244422226)) (.seq (.w4 76637118056041830 120832529069705738 209629947121304326 127727390546141434) (.seq (.w4 302378387244650326 148168101878499954 235524188915962417 14708349806511818) (.w4 209633009476108398 7472397361402 0 0))))))))
def a12 : List (Nat × Nat) := [(634,188580389318157349588269309722912256054663107888422922),(1566,424670588152176783547652290336112907954919208096629597037882691928074),(1304,2843647216789095047194576857977872512518111262),(1041,699651452765921867204329166926415541796874),(1397,702384678542265217662994259599479827456045),(1979,170159960773496566840500125113653907243012),(543,502298646853630346262006252260778309976109),(846,3306342284560776912834323363799054),(39,262725073549235309202454333485186738937873),(1520,626455996563553551643600027706),(635,1337033579113082562825876111377),(1739,221342560134054309170386827539900594338792288678922660284956024842)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 27242099282221869 138137742751369842 219906455285075698 109010248413979026) (.w4 105064329708508318 219906455285075502 107036526225105298 257338889511472154)) (.seq (.w4 42721221721395054 14713465024876094 134619266821587054 120827005952790254) (.w4 127582430974774726 195036202430435078 106758612817876337 236799592552895859))) (.seq (.seq (.w4 146578096275391834 37826925914817362 37791891917578853 134483640369483294) (.w4 80152295410573870 76635275508125126 42155643046661094 193165881525734974)) (.seq (.w4 193731326826843142 138278093529090674 104221416740817158 297311150369081354) (.w4 266071465316260654 138137742586873794 135322988559142642 6236403390814314)))) (.seq (.seq (.seq (.w4 130820711945537398 307867785003994754 219906455284417710 120157454912883731) (.w4 37791896218313017 15414605524962842 120550427064470546 156151200516085106)) (.seq (.w4 138278497360217262 112803878040314414 105063792905489606 76634322001661314) (.w4 194997702257345062 266069528395849986 127582641458974254 27234913854497170))) (.seq (.seq (.w4 89440806388698630 219906455387311638 127018523434325363 183593322927686482) (.w4 125611466205372974 203579983237025126 109004781877398798 112803392676630010)) (.seq (.w4 81278345601552642 38355297122717058 90429731217280570 297313895008243234) (.seq (.w4 127727390480079662 302378387244650326 126875676895939474 69879034271701594) (.w4 220504589696567790 194433107420060513 6403824314817062 128002839711907846)))))) (.seq (.seq (.seq (.seq (.w4 126180038169794878 153196666678220922 148129236699778406 125612093334948890) (.w4 90429748362152934 105066485847755014 173884953104687362 94086191498599818)) (.seq (.w4 69878372799154406 138137952982338030 302378387405999854 126878700604428226) (.w4 89480569234332250 105205604087173781 73538939092769583 103374895879491698))) (.seq (.seq (.w4 158827897116726643 252241611515037738 130678750330029618 166563618663628806) (.w4 73290329126801642 124767694105547589 145458510157647274 198232693101501642)) (.seq (.w4 307869150738974754 116886343120784782 216528510650617286 141937891010748486) (.w4 184720098876395354 121249243998914538 302378387244517662 206925617793538154)))) (.seq (.seq (.seq (.w4 197248943848230362 209630737493985222 124910845356611374 69879343493747870) (.w4 42013844811485602 106753269986820646 290697068307879946 70300662577433530)) (.seq (.w4 137997211302302850 135464164303245146 105208516126117262 126453077882767646) (.w4 89447510857947950 127728498538515974 256320439015771910 195981864049252530))) (.seq (.seq (.w4 23715235590374466 42012006437421302 121388426729685542 237357646139171374) (.w4 121252817431495070 127582388010557478 219906455285211538 256392305494789478)) (.seq (.w4 195981863874527457 61150440859960666 219902916152329282 197251018338768323) (.seq (.w4 285630565923094530 208089381051762378 195980837421258310 121954520599824286) (.w4 72837424979578426 70863573879819358 106757208474060742 135469227908206022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82123535164444182 244816720035776490 302378387236916598 143204751779106150) (.w4 219906455285205074 89447510827929058 33574405929081975 128286101178615546)) (.seq (.w4 127299959682177698 128002839501804994 184862601636025334 83108650185069530) (.w4 69879270443124778 125047975209278858 307867359747182322 105208516126117298))) (.seq (.seq (.w4 126453077882767646 89447510857947950 120691624120749574 135322992806268890) (.w4 165303981046470762 23716364931634014 245803157154793122 305479675745734042)) (.seq (.w4 74522907509852334 106896648856471490 23715493183557178 123360542578118386) (.w4 82123535164444182 244816720035776490 127581262915505526 127721557885526418)))) (.seq (.seq (.seq (.w4 127299959706553906 245837337600527878 69033247979806473 218076644602875450) (.w4 112664106929822714 90848812657873746 42438703124909598 72235146481070)) (.seq (.w4 128567683611564874 237357646150176506 143063339965415838 256357237086818266) (.w4 70019200683280930 138278467195576490 89447510973026030 141942984862404102))) (.seq (.seq (.w4 121252057230544430 246644001145915487 250167235782315386 126453047797286602) (.w4 208119828160253702 127024647860855209 68754994004952674 219906455285337522)) (.seq (.w4 118999655204096654 59465499451400442 126596074739928770 133212085182339282) (.seq (.w4 59743156355796618 8655928934073614 235530536871854170 70863865955027038) (.w4 127299959741810630 122094102909488986 71286044186447382 121252817431495070)))))) (.seq (.seq (.seq (.seq (.w4 127582388010557478 74946395602624914 219906455405006386 268885759963334751) (.w4 42010585022533510 266068007817616859 78465455527890298 305476063800134530)) (.seq (.w4 123078741107215326 195982280625032762 70632906759642 127862308164929226) (.w4 74946395616648310 121252817431495070 122099166517858034 127722481391570454))) (.seq (.seq (.w4 89447510811412766 219906455285075462 48066861391913362 268458689803131206) (.w4 139685971075472222 190665763886141058 42019587167032437 26110933854785422)) (.seq (.w4 122512934046500134 145874924240575390 145913540395211794 126595524784234817) (.seq (.w4 36244355049394854 25405047348330850 268458041227413146 253264632945378906) (.w4 184300003878835498 60589174568715150 54115202817787294 493377953793038))))) (.seq (.seq (.seq (.w4 24136481401012246 145452917939831478 307867007449237714 105208516126117298) (.w4 289569557768506926 302378387236915694 219906455279177218 50634127636106822)) (.seq (.w4 251434856838926365 32019451507311074 494395856586446 24137078454157334) (.w4 249042714667975350 125049250696334938 219906197581799318 61328011993875174))) (.seq (.seq (.w4 304207996006374661 140950409327740474 284504648845823914 61333071555399050) (.w4 125328487922206565 90709226225077770 92119753591693626 127160227234908898)) (.seq (.w4 18795535108870902 135182474348527618 126878610410115010 219906210473643602) (.seq (.w4 126419320560750342 231587452230108350 232010987384802870 128990037807665090) (.w4 171668311778856542 128288751173438985 124765495254781498 215713434))))))))
def a13 : List (Nat × Nat) := [(1052,1143933674213008852826178797710),(1385,5152013910436147800632745159203892552184234001),(268,5742879830306026435388507899164280418807308143382055082339537827762634762),(853,36557684854658855956241788001498374172),(635,58336684871865934821949457),(1739,4198966403824308119127940322697244),(1372,5172611202226438010690550545653902),(1128,89727108951903759323855151152223010832),(520,121985514233898319521361136810954485066046476950552586),(1392,5753918953064624458049606752791686721401200645),(1910,381135028264431363701070759657488273981444),(861,477894122470325739711818334233),(1309,46952892343057605348215728565574962401915267530758),(359,32070931710880258863662859883915739141),(435,13860216601561254545315853655212783317434555413203979981242122425581510661),(1219,1691920971870901722144311418605511363184023157419493958128706425004037),(1645,151398472535023765634627999332978618152268245263075656505733013549)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249039291480742325 70375237026470 61296413908861466 112948742973628310) (.w4 127018123798842194 79173815997368262 125046802563009166 141942984862404442)) (.seq (.w4 82127568035843630 126175013127004198 50637022448258422 18790531312196869) (.w4 189222856832388666 192462885574610462 111400093828061582 127017831733594962))) (.seq (.seq (.w4 212730230599781898 138277483633254570 127582430974906306 89018967779774214) (.w4 90816739007602946 91133538879604842 70300507958347830 102248892826060742)) (.seq (.w4 98872541737716562 134906046070066718 82123535058276098 89025689240799210) (.w4 119278893312188454 135322993013361690 83390442990248279 300267294940010394)))) (.seq (.seq (.seq (.w4 42016855568482658 229474405627789762 47930531730365466 140530645008584606) (.w4 53691847921697678 36523029705593974 70388071989990 145452917939831470)) (.seq (.w4 192462400141854930 129130637785243906 126878610407099974 82124222236138074) (.w4 126314625520306154 121249196937907754 73783173589569286 226382737645309098))) (.seq (.seq (.w4 302378387185667598 166001866844575643 127019390744467514 266069528336209234) (.w4 70019032991992710 138137953025591338 297314431812308366 302378387238226862)) (.seq (.w4 55950956829839110 211198595506754 26247638237119366 42015180561514498) (.seq (.w4 79452185722686986 123360134546522662 71286044186447382 127582388010557478) (.w4 135322795285488018 50602314821865350 192500410861298222 128141575526220413)))))) (.seq (.seq (.seq (.seq (.w4 189221654047690202 166004237644537702 107878684306249886 70020776730757166) (.w4 95070589577139218 212587697929129506 137997314529757666 105204998561927002)) (.seq (.w4 89447510811414062 126180386166607366 235530897775070582 283908573113025950) (.w4 186974415705670190 57493349239555502 94368190554639934 105485154916829366))) (.seq (.seq (.w4 126460753193666498 134618669838833598 237357646150438742 138841773609126174) (.w4 192467910613998118 70019441140764042 127582418080571562 127723602274623890)) (.seq (.w4 289571082522922842 214033246428793326 19632972194587133 139826420768375422) (.w4 56084389589752358 262412680472396902 23715003374829582 128143581275953210)))) (.seq (.seq (.seq (.w4 127018123924674498 79173815997368262 141937976930273934 71290781432483374) (.w4 127582388010557478 135322795285488018 50602314821736554 18474212518732334)) (.seq (.w4 250161463348760254 23714994784894982 214030257135095654 127019390892316577) (.w4 3166685971551294 213996262572359682 235528084543442318 82122499930260006))) (.seq (.seq (.w4 121249196739600422 79173339206978526 237357646203520414 135322988559147566) (.w4 73787502993414250 88599701458324650 126177031796234530 71287435632774518)) (.seq (.w4 127582388010557478 121289758532243206 222436014872527093 192497941219967354) (.seq (.w4 192464534964080697 124764953918637226 128145166355598882 124063353919575378) (.w4 266069528334374702 69878574689224754 83389498093930442 307867471413053758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20479480033120010 126178629523931550 26952064668080026 105208516126117238) (.w4 289576610147143214 219906455283894766 251288754920523975 34411486345364954)) (.seq (.w4 308568405885124826 53133287387370306 8655860222068058 49469852189527506) (.w4 122373657916542518 129271323806993934 42013892049833602 244816720035781834))) (.seq (.seq (.w4 27382514801511938 237357646137197310 302378387238226862 135322949870100518) (.w4 193171266237864042 140675613144714598 247775875303280538 13582664472790898)) (.seq (.w4 14570116073848834 42014132567870978 297314431926734346 105204972685034250) (.w4 127582388010557478 237357646143234450 126980904805797638 128288454988206342)))) (.seq (.seq (.seq (.w4 124204997619944534 128147202167867294 143202754652607546 158824396718018522) (.w4 103656448074779766 70722832092432894 290695414747433030 134619159281212810)) (.seq (.w4 135182470121721686 82124458493546330 105207760321710058 127582388010557478) (.w4 179796047765643666 26955092457097414 126878545892155650 128570406625024602))) (.seq (.seq (.w4 33575363782934999 230180042827564214 294213856248011426 138275087086324366) (.w4 14568836273082306 128002255568178698 126597105323283446 27382514801511938)) (.seq (.w4 237357646137197310 302378387238226862 135322949870100518 310405057166940266) (.seq (.w4 128283515599783634 101971631299563038 138277483833526214 82124089126358482) (.w4 212587826612473358 302378387238226862 135322954266381878 307870443534489706)))))) (.seq (.seq (.seq (.seq (.w4 53130452713638543 14567891548053802 308569037167567283 211116999640558) (.w4 130963021118636286 47930377025556150 45952273913938634 42018899860325106)) (.seq (.w4 139123278672760354 128001250537182722 126453077889979382 126599858441231150) (.w4 20478139951948034 289570592892063126 123363652123953646 127582431163649490))) (.seq (.seq (.w4 135325806057693586 226667146283883099 122098608268188970 27099931543277450) (.w4 31737027329066022 215373540950018 138838762916217578 127443132421967730)) (.seq (.w4 219906455285078618 22976364849602962 212869525032207210 222156597329593350) (.w4 108303211906539774 297309531258555358 287178523743817274 211185592929295054)))) (.seq (.seq (.seq (.w4 31736782651200050 36662440108953246 44544804486581898 6263039430689442) (.w4 260997674326888118 40329757959852378 138841387109384962 174873517039488882)) (.seq (.w4 122943591600950826 135326338634679334 112103350634125418 16396867661695694) (.w4 126593592084726718 126032531970526774 219906219043916766 16396481117790610))) (.seq (.seq (.w4 128007559775194638 297311150473285478 302378623461297710 225503455807996450) (.w4 223281062673849910 307870443535404442 106893801146229218 127728343898721798)) (.seq (.w4 45673311561256618 127585776775140202 55105437859122950 775965340794894) (.seq (.w4 13303550646125830 212867841362169210 45250978804860990 13581449153809922) (.w4 44544791601545234 235528423877316726 45283165213762094 0))))))))
def a14 : List (Nat × Nat) := [(1510,40047212609452502617969601829724028968),(1520,6105285088724741323380756578639879),(1367,3204843565323566230706500942282759),(1686,7121177352522697121820),(1110,49267306168959648204693532),(51,1257824460501575722926077288605),(75,209003988207703027142342840058624406254605801046768315180956098580),(321,527643546004196220047819037559626621523381500397506885360136143564072921276100482459464998916)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131941719766271237 174867723120348842 108306811208926090 127581739486743906) (.w4 156292852833264018 127438936296459822 135325806057691738 40470444167304051)) (.seq (.w4 127015804550677631 148276068757735342 303787213701973238 126315157927436770) (.w4 28781295375680550 127582430974774626 156298053974696338 219906455387311654))) (.seq (.seq (.w4 241155685645722043 303785779246864242 174873517186155646 135322988662558246) (.w4 156298376341166186 69321465003871926 248725686810777706 36100104431928238)) (.seq (.w4 122095580113080018 19918398348791206 44966982613926547 493502513742298) (.w4 6403759731179526 138706065466654898 15695917215846250 28788176072017022)))) (.seq (.seq (.seq (.w4 307867149327997478 237357663349711250 23829091869593350 247205593869516806) (.w4 138841765066506410 299002833836805482 211181126144557358 109142401143213574)) (.seq (.w4 297309179051576854 31881810700475078 116322929421254866 246646234604177346) (.w4 139965088108842622 174873517039493562 49197147642203686 127582641458974254))) (.seq (.seq (.w4 7433130452782854 223570560567283213 500159696937214 7390077537681410) (.w4 290696501341260174 132789804075126214 54262065143939678 135464164145300854)) (.seq (.w4 139967699348688750 40465925703142430 30192961038000386 37366282074005946) (.seq (.w4 237357663367010854 302381204743851562 289435712835396142 163468179991765290) (.w4 13723268919398518 40471298589262006 28788176072018858 235528423866827198)))))) (.seq (.seq (.seq (.seq (.w4 307872483633337194 126882089333359654 303823763999494490 170372047649836601) (.w4 52676205353443378 297309406736485886 131804676031319514 246505707339978018)) (.seq (.w4 285768954066705098 54113665226573074 70375187087378 44544778758456578) (.w4 124486429597045482 174873517039619470 105205144493433390 41034205711633966))) (.seq (.seq (.w4 127442565549858854 170404625038645850 284642178143421433 45678036156619614) (.w4 10486057469675010 44824892188852234 139967699260867830 23158838429322662)) (.seq (.w4 30330584716614346 3308449830863526 128106808837607306 219909242748871142) (.w4 284648348941913486 70388081296670 222123819027989170 774376204083098)))) (.seq (.seq (.seq (.w4 3025952639746050 71287809345788202 44262449041573162 297173750164423674) (.w4 126878743552789894 170363217146744586 156297817752011814 127583869910327738)) (.seq (.w4 135326338634687022 159843210419050602 3448805276326185 159814201962725390) (.w4 128283313723606798 126315613369866190 14851939045674542 156297817752015594))) (.seq (.seq (.w4 174873516944073146 135322988662558246 19958766916411950 78889519342751245) (.w4 90427746901100586 72131173387142910 127723125615300158 135328322909703946)) (.seq (.w4 87189028241184359 248727632686026254 125054563630646206 200481649645658598) (.seq (.w4 65654366911142058 131800668582642710 265925144303046310 139964040136825910) (.w4 201749390826081702 214417478405391594 235528320787615238 302383889091203946))))))) (.seq (.seq (.seq (.seq (.seq (.w4 297168347014300102 121808770882929062 126884116708922090 135326338634682714) (.w4 70589060081752170 223565363859491250 18935349143473854 35819041569177606)) (.seq (.w4 126180227333688894 121808770779251142 174873517035426538 72131173304967726) (.w4 156290232919723566 289569557913079334 135322988559147450 306285159446550634))) (.seq (.seq (.w4 83109346153660858 69879957671841282 291962537550874582 109148143760770970) (.w4 217659598977830462 170366464155124518 105203473754556394 156292853014536230)) (.seq (.w4 135041736931738662 124486528384175950 126321123654962734 219906455387311654) (.w4 22589077719385127 20900245242452506 132508401883349086 51166596310306506)))) (.seq (.seq (.seq (.w4 212728628629537190 72130623552559046 138981995750952338 307868592493498218) (.w4 126313036231282350 289570593000197670 219906455285075502 34836433586463122)) (.seq (.w4 153335759262780930 69879910411213102 124061455590163678 14856186916175874) (.w4 128145359604485642 123076129751109782 135182470125129458 235528453941955982))) (.seq (.seq (.w4 127301093625893738 289570592896779302 27101194364456494 135326338634681878) (.w4 67203509197838442 219911690745224830 80157250882732802 69879317721320398)) (.seq (.w4 73544265028011974 289710595995011118 135463730353611006 127582387993644578) (.seq (.w4 306848379982909190 138844896150881426 127583869910323078 127301093625897362) (.w4 237357663321785382 135319732974460966 34836433839429738 153335759262780930)))))) (.seq (.seq (.seq (.seq (.w4 69879910411213102 266068132421764318 123076129751106802 285636097793396166) (.w4 126453889579032190 126875672805967870 134760360735998546 139826931785207554)) (.seq (.w4 302378387282139686 37369688079409710 135326338634681862 279259000415131754) (.w4 74378113650750 41166168718778294 71989426582261270 138841773661687250))) (.seq (.seq (.w4 127583869910323078 127301093625897362 219906455284157958 122237872643809027) (.w4 174873517039488874 132232265832402474 28367127383838242 37374640073018894)) (.seq (.w4 219906455387311654 146296634195615867 51158470266651022 292526741658996286) (.seq (.w4 138982068762771878 307868592493498218 105205127397314222 279302773497204270) (.w4 289568020211630886 135326338634679334 192180915755915370 69884574735340114))))) (.seq (.seq (.seq (.w4 127863918905853018 126883893300497174 302378387245436462 28362733633211790) (.w4 65236920850686206 166140607375409762 153905194744748974 211683930083390)) (.seq (.w4 241302582194937246 212306416139701650 297176047928021654 122093905186463866) (.w4 139967699348950886 132232265713654310 71287435632774690 279302773497204230))) (.seq (.seq (.w4 289568020211630886 135326338634679334 212311564658251882 41026234171990270) (.w4 135463730494505554 127441650720509482 219903465987578458 65514663427280646)) (.seq (.w4 298160690620602586 128145359420721698 123077864970851298 40744763590910202) (.seq (.w4 135463730357018270 127441650720509482 127966805879885346 211748371063833562) (.w4 175009207891201314 272261982117104826 4358451037274 0))))))))
def a15 : List (Nat × Nat) := [(287,596736365540718959050464124974),(1713,34155733414772882867888135),(164,3501633551638391632377814200283972008421990412),(214,262461423986884948368910548999),(118,705077693244654599632893721814061442793479),(2166,326705636228906581751249886532268793856016),(265,6014075460078082039836),(2180,174240690497449749605711168692702356430862),(1273,3428130835298739523284300923650076),(148,6014075460077142376464),(289,22016009505726308380474263279369032077021794238468),(1014,643114936659218134233846478709252196088041505235027901862214187594536735774638907011445408091551035781095296155231830020)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214135999233593305 297030349778526706 41166980249882134 135041380358753802) (.w4 127438674145119750 135322988560452522 217936342262162 39201835147009986)) (.seq (.w4 127966758536026218 66648514657718766 58198630192318314 67913678736791762) (.w4 352047749727878 132508397588643862 14003816043450058 128283781868494590))) (.seq (.seq (.w4 128144745459944454 124486180464952410 120827405228248942 297309187662613418) (.w4 20899995936431622 37369658010046126 174875724741807978 302378623461297702)) (.seq (.w4 67944735707568730 6268532705923325 285636097793394086 120827400866307710) (.w4 28789069425214598 127301093358633406 235528423782682118 127582422449857070)))) (.seq (.seq (.seq (.w4 219909569299156742 44544430865024907 127162803982241282 215261864801274846) (.w4 123076112555381594 127441650564796158 266066354260479522 115337251608137558)) (.seq (.w4 135468703895193546 127723602438589994 164002741137248006 128004596105283022) (.w4 119418028872372370 184582608382397938 106893053821913542 223565312155258382))) (.seq (.seq (.w4 238487974274207434 19212305699116522 49054627582248210 633638696977702) (.w4 45106367165562894 148268303381103870 138982068761730686 105064802236829542)) (.seq (.w4 296472360539980934 270436157056426238 307868592493494718 20900395459219118) (.seq (.w4 37369688177315366 69879558213537430 138137742619123082 219906455285075698) (.w4 33288265369100690 43842989768775574 44970947047001626 30188206399226954)))))) (.seq (.seq (.seq (.seq (.w4 148407864025088190 70160517828116742 290695414747433154 138137953072520586) (.w4 141937976937615102 120827366569479726 296472360539980934 270436157056426238)) (.seq (.w4 127583869910319550 28784671224963630 302381737312453202 219906455201058338) (.w4 6546193974198535 138701323822760494 44791607378382698 21611156732575754))) (.seq (.seq (.w4 15693108330431022 49196537765462631 26247543725950438 9218964788548182) (.w4 40747770058444242 297176254124724074 15700483008169866 307867149327997478)) (.seq (.w4 20900395459219118 127306286175686182 9260200871789606 88035823820938877) (.w4 74279353387690 62276998028531970 138838775785786926 67914907231002666)))) (.seq (.seq (.seq (.w4 235524665903358210 132232265669612394 127438433535200774 37369688237873754) (.w4 44517073161096966 128150255814901762 50744929278168090 297176254019477546)) (.seq (.w4 270436157031122826 132223508127089458 235528423782682146 126319139379942250) (.w4 127582667219083822 237398186425388806 302379830479100453 269336830335719530))) (.seq (.seq (.w4 128285925092429969 88036777347059186 297171117317884650 262831015489636298) (.w4 247206319685176246 19633470454300674 124064105383788722 27234604662329466)) (.seq (.w4 307867475708546814 120827267778023362 269310416002810286 302378623461300826) (.seq (.w4 38217380421802090 122093815012331626 109286291291014183 51160214040022302) (.w4 98170529467796942 123078818548747834 132090269917190646 37371036841086814))))))) (.seq (.seq (.seq (.seq (.seq (.w4 11752308317166638 10485576433337714 6403557867848066 138278703472771250) (.w4 135463730357019182 2885580332797310 127585776907264406 139967699339125138)) (.seq (.w4 219906455305260566 172055137974787483 127306122837300906 200906469045372334) (.w4 141937878153101690 302378387245436462 135322954211069806 195840120435611754))) (.seq (.seq (.w4 204147906741995422 219485277907649646 266630906190307586 127723194274090518) (.w4 269310416014216574 302378623461300826 169245901930993770 6692167005834810)) (.seq (.w4 14003386534265166 120826842576257414 269310416002810286 302378623461300826) (.w4 266666301108852842 124068151308787817 127582431005708118 219906455284425106)))) (.seq (.seq (.seq (.w4 227651097521329835 204147576141848386 494206900044462 11611210009214978) (.w4 50174132439685686 87612417366101562 125048464801206986 2885580333452846)) (.seq (.w4 127585776907264406 130819483423809938 126884241132295654 227615553373933318) (.w4 246650675610845498 130819483513723906 304169234958844238 297027635527094046))) (.seq (.seq (.w4 261146108435832302 219906455285075502 130819483524473234 114351894929048230) (.w4 123083006076330234 50037466627642014 60587826168666438 49047373364135422)) (.seq (.w4 211129855313190 6966709803876354 237080453135794358 257201661974218062) (.seq (.w4 121530718995815834 302515319280700778 135322988662562278 130819431968612754) (.w4 266671751441225190 60591712857560813 46378042599742006 6966507821269014)))))) (.seq (.seq (.seq (.seq (.w4 47787612174876854 120826842662112738 131520013946913198 98310050152809870) (.w4 159107641271979386 135182478804193950 302515319280700798 219911553411259878)) (.seq (.w4 125612629100432986 95212826010781090 105484888651405198 127582667215675462) (.w4 138278480124125586 257237074157309474 119280654499515917 242705606433901594))) (.seq (.seq (.w4 141237918736652794 159952379634192298 46375049118811418 70383776891622) (.w4 159104084931707218 94365149791587242 69879382150023114 124061623093895238)) (.seq (.w4 138278797944884890 122093905173221314 135322988692316566 130819483423547794) (.w4 27240098059718034 197250833406434714 21785837496111250 11612550038887297)))) (.seq (.seq (.seq (.w4 121530547296737786 159142859887935918 133355244941807165 22878915094712018) (.w4 6685767504565702 122093664662261294 297171156004834666 27237559576632038)) (.seq (.w4 266627770899566342 15129368275786550 219909569299156350 21745438976708510) (.w4 307867810773798530 70019350810100051 121389934304758030 194857836644474058))) (.seq (.seq (.w4 304207111215063398 143913146484198378 124767857327673366 121536049050881582) (.w4 297171156005093458 135323005646740198 70019349786231342 107315365130471650)) (.seq (.w4 124207961248435578 127727824145423386 132646734309166726 259312672808830362) (.seq (.w4 5985026415206654 22870582740189378 11892332809621202 130676254963732382) (.w4 36523424893311798 269310416148300518 219911553418464810 50490173209120350))))))))
def a16 : List (Nat × Nat) := [(289,180355149870867714931550278017343192553534243983179780),(278,1427417850007851423262945739997056979899047940),(442,1825570383402365757307395460136967),(153,21269615549139062582037182118159851527),(1686,734140070810198044),(1913,61963462330702675520495633),(265,49852094420926373936748285293693599754),(1060,49267306168961297337688071),(1450,2654028264496505389786928329357580673030021149),(1894,49267306168961297405026321),(154,49267306227516889727606801),(1130,309514329593100854273058676741),(84,1302468274310115989121111793681),(948,707792270873970903685306366817378188614694878228254093474341922215622021960835077),(358,14190539857158280198576205886511666816455901938055815359165121012992884741)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 27233367616199553 197247526281616794 2888806027432082 52432330510146138) (.w4 197675085977423422 5427466520954266 24277236075010642 492948553269898)) (.seq (.w4 19640359442121042 49049061474507618 122090091147625486 302515319379135870) (.w4 128995135933717990 130819483423936090 159107641167518438 197251726770897514))) (.seq (.seq (.w4 219909569304268946 142640602333941510 298296527618251034 71708497045163962) (.w4 114498066477811782 119700538905529882 123782505921053794 5424378482729218)) (.seq (.w4 6263541986171474 159107641164496898 27240098059715178 149258125917625754) (.w4 307867467121364722 121530547205115438 302515319280700778 135322988662562278)))) (.seq (.seq (.seq (.w4 226767834203890066 91833485420863630 266068102517426114 114491246089669770) (.w4 88035213894159898 95215385809716322 297315170552455422 237079435227106850)) (.seq (.w4 128989853164312006 11611566633850342 134760360735998130 141943152376090370) (.w4 121530547205115438 302515319280700778 135322988662562278 149255866849501586))) (.seq (.seq (.w4 92256517071536902 68190175823071446 270711438787939838 42580660172688926) (.w4 290697197158859490 88035132331199666 130678681516445438 70020347262994978)) (.seq (.w4 141942989127229614 302378387245436462 135325806058605998 206539863056551770) (.seq (.w4 23856853378729294 211129971051526 297026664601428422 126452751438648058) (.w4 302515693045875426 135322988662562278 27237259014381970 67063064661919014)))))) (.seq (.seq (.seq (.seq (.w4 170896799178096642 145592938169172150 219903856748206646 128564526702857598) (.w4 81562976236179078 259315662147620218 24138006213754894 41592371229303038)) (.seq (.w4 19352691030692706 24844077454787646 302515693041946158 135322988662562278) (.w4 27237259014381970 267758064624370371 23859275751427470 153052214007629074))) (.seq (.seq (.w4 304177068959665514 254814296062364678 302378623461301190 88738084282142198) (.w4 24983723884481866 132794511267270158 269310416129035970 60587684158177958)) (.seq (.w4 120827804536471574 101965515170054226 38214113160529862 127582667219079106) (.w4 123079488494309126 307864014058364346 27232847878227238 302381204838875566)))) (.seq (.seq (.seq (.w4 39902987571662682 24847354571853662 27232847878227238 135328490499416466) (.w4 297272904954741166 306599240504123746 197674785331021766 130961466597379618)) (.seq (.w4 267754212024452158 46373730452571646 211129864618574 6263013659312130) (.w4 135041543659917566 127723602443702106 15132967340805898 237361992812920914))) (.seq (.seq (.w4 219911553418464810 20794107924909486 297031947511210249 87046748697986966) (.w4 85929412979789362 127300969059256262 138278338293597294 120827267778023362)) (.seq (.w4 237361992812921262 149255866926304810 219906455170649622 23863231504089659) (.seq (.w4 120830368631422982 234370248356073042 50180055117399606 234125885155118650) (.w4 121530547197906686 269310416002810286 126884073608387162 197250300942418054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145628728395235918 159105871742440301 126456543935136930 125051956562829666) (.w4 269310416113307182 123224898911148634 135319239053217938 307863889468659818)) (.seq (.w4 23861204216881507 237072494555758926 135325806220086834 2885580332797310) (.w4 197247526406527578 300721440562807374 637229276666357 145602004841599690))) (.seq (.seq (.w4 129267995367250430 127728665942758886 302515319280700798 302378387340336614) (.w4 219906455170649622 301535448357306451 301961345905920994 113086186379219958)) (.seq (.w4 101826109073590822 70159783399066546 219483443902482370 85922854503647634) (.w4 29066919290544386 126874933913125674 302519786147348614 127723602285764070)))) (.seq (.seq (.seq (.w4 219906455285075722 127270093560029586 169243197155646830 127582431002824446) (.w4 121536049136865030 270295693503335906 208647215616033946 14433905579205238)) (.seq (.w4 126455508836354362 137575088968107970 85783414131067878 109150832304392586) (.w4 126877047112931370 137856490990800726 237357573138616146 127727489372064686))) (.seq (.seq (.w4 302381204743851562 93945126599101922 135182478704970334 108306690840889967) (.w4 93950363167427914 142923100703625026 105208516121136986 127582431127740454)) (.seq (.w4 94232976395931398 128110481108307066 106048564465704302 127581687963127166) (.seq (.w4 219906455285211538 128110498278738550 137474569607124286 281405284423899597) (.w4 137433994995637022 302378601980698762 27101198653787910 237354214458726506)))))) (.seq (.seq (.seq (.seq (.w4 203859555513731218 222964043505667478 39901154758297462 125893392242902418) (.w4 12180893605135790 257761841830363154 127298224309868258 137574728333332290)) (.seq (.w4 302375797381595766 302515856250708526 203859074486829826 14432303568850326) (.w4 137046683486984794 108300982754677949 302378387248057914 182610740526157118))) (.seq (.seq (.w4 69880039253810986 201472361152318086 121530929444102282 107038103370009986) (.w4 119278348113874486 127582430974905870 135327313743258002 98874903029454954)) (.seq (.w4 112804694061552874 106049861657102274 119278807523594066 9500895214998763) (.seq (.w4 207099098912851114 293091568430681274 22167685608966046 107034186626960950) (.w4 116464453041327422 77197387942530170 105208516121137090 302515856388333606))))) (.seq (.seq (.seq (.w4 203859074486829826 302378387215551894 137049840298429998 9507994768185893) (.w4 127298589410395306 201469397631307322 107035380532449866 105204981536591166)) (.seq (.w4 203862068211949606 124067339461004674 127728498538515322 235492269991726854) (.w4 42714242423660538 53129864339693563 310405320218314074 49472493598999982))) (.seq (.seq (.w4 182612378079268406 83249409184173342 307867054803453894 127727489372064686) (.w4 20481120915754538 26955092368368022 219906455280228002 52815924950794650)) (.seq (.w4 71839819957586 125891244843540474 289570593065864658 135322988560457190) (.seq (.w4 14429408916478058 222444466281093722 139822701170852090 269167634314894074) (.w4 128143014340528030 297032535968648666 52886017568343518 0))))))))
def a17 : List (Nat × Nat) := [(184,34897120860984105454120808885254541682777732276229),(1902,443741167979504070664843731519531154284551),(1663,1260124143245731998620620794088623638245883909),(1913,734140070810198033),(1448,72844274619835424348422189),(667,1094414559971568991166681120826),(1584,21104030036372684855943755479484981277),(157,691536851505712055036156403477251416358984),(2046,10425787448507227708626396191629322),(973,596753293638252653526103990303),(375,152698707661620979194727675009676708466756486834786520860836613006127458238761361236646464269633573611850334214496266)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182612378010979841 266066354264411226 138137952970411830 127723602443702106) (.w4 121536049050881802 125053477093317210 126594197838561862 135322829717570302)) (.seq (.w4 136733368856057962 289571593631764898 266069528314157339 301255493754620818) (.w4 138137953068059674 105203765977878278 246614165179009022 140534596408382870))) (.seq (.seq (.w4 128149650074568446 105204981366066182 127582431127740454 125054486345748230) (.w4 11579948236866622 121531913122023286 191055313200517767 83389102960479330)) (.seq (.w4 140494856100713462 194578547808996730 80158119369835938 39901210649233498) (.w4 108301669969498530 134478885759290842 127581743795343298 127721467674698130)))) (.seq (.seq (.seq (.w4 14996761199446290 237360485123689986 103516612699653539 266069528264510438) (.w4 69878299784710374 134621298307434542 141942984868826966 103837918996401070)) (.seq (.w4 138701062088106489 42155969665503086 124062443303404606 126171616011297170) (.w4 283413821789638206 296049873155984921 128147287842554990 115343247371604970))) (.seq (.seq (.w4 101825713954162838 266073093055777718 138137953070030710 135463730357014362) (.w4 289571091276959274 49476470633209318 128286126972145154 259423252160649322)) (.seq (.w4 71655210681910 39906171174722998 142927460086650142 115336680525860302) (.seq (.w4 70160771211659502 69879382145043546 138137953204772934 135464164145303278) (.w4 302378387217255806 127721467748093410 14996761199446290 219906240638946818)))))) (.seq (.seq (.seq (.seq (.w4 12319062593998598 75628207996950 125756039227311870 243413420265281642) (.w4 67767147195596802 285490454449068138 243410019493159418 219902679912088922)) (.seq (.w4 246646432155996287 138841777967923914 49048666350230054 296749527535256294) (.w4 280670270678172846 94787018500675058 50180008011300866 219623300976674758))) (.seq (.seq (.w4 148552303848527258 135464164303245146 71996453149805486 289576451190623790) (.w4 68194556584467942 135325806059523638 219624760288972230 232429128139607586)) (.seq (.w4 136589883805600706 68188861540535650 226098690017136182 71989718726020610) (.w4 302519094670467326 203859078682968830 289570593000197602 135322988560457190)))) (.seq (.seq (.seq (.w4 27130885636167786 203726497427032457 123076099768912614 135463730357014362) (.w4 116645421337742890 126175017352633117 95214483794759226 294354993148403782)) (.seq (.w4 70019032973511602 203720136551762322 135464164145302246 302515946552888702) (.w4 128283094779626294 127860843660122154 289576610147140354 219906060148219366))) (.seq (.seq (.w4 276341933541789446 9503454922869314 82545060227646846 204003389682552330) (.w4 83248846540182598 122378489712807674 28643942230335894 127860843660118018)) (.seq (.w4 269310020982080258 135325805961874978 257767896704323054 126453073530262150) (.seq (.w4 307867883794533806 128284305909681534 127728498538518570 28930785997819286) (.w4 27095868511686166 127304301930553382 20516618743644826 9503691118420221))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127016861250822386 122796265437203998 82683731868847454 182611291452541226) (.w4 85781631681235958 105350881404453446 134900711779403718 135464164145303286)) (.seq (.w4 128284305869180430 127728498538518570 28930785997819286 27095868511686166) (.w4 127304301930553382 125506785056719514 101685818297619665 134759166696426302))) (.seq (.seq (.w4 135322967080636162 257767896571552150 126453923933786758 293228775352896330) (.w4 209068062360669698 101826109274002502 74663988590218162 85922854488704962)) (.seq (.w4 307867475708153594 121530547205115842 127585175480502166 116604743695409554) (.w4 269310020888628758 92957826289310298 126597049531960886 127860891068334894)))) (.seq (.seq (.seq (.w4 125509366253290242 14434043059969889 131378748222283730 123219482956336794) (.w4 151650929577493062 135041736915357166 68330251865230802 302378387321982526)) (.seq (.w4 302518789714153006 127860843660116790 237361992800862978 135325805961874978) (.w4 63685712973696495 130963622521406862 45532819003219638 166844294812082018))) (.seq (.seq (.w4 51159367663689534 121533532197159322 158825857018928995 297169700080787930) (.w4 23436676725940066 217654440667843826 28643951075067906 27095868511683382)) (.seq (.w4 237363169477463446 127727489372064686 302381204743851562 82686742745613059) (.seq (.w4 122655528144145214 134900746195640398 138278793650048750 72131727418920898) (.w4 127587370293987766 122692035203768722 50181154542002417 41874541833423894)))))) (.seq (.seq (.seq (.seq (.w4 121954675387336818 127300870174346654 157137191862209890 150524578643253726) (.w4 113085030859874374 73537873914169894 70442327799695322 70019032973379534)) (.seq (.w4 85782125605357974 99011316476479882 141937976936959362 72128789661290250) (.w4 128284306063559922 127728498538518630 126877515264364082 219906455417069606))) (.seq (.seq (.w4 95216360612465047 203720136537088174 14434219116792550 127862093457853962) (.w4 219765146637110846 307867475700812214 237357482941681602 127727489372064686)) (.seq (.w4 302381204743851562 139689595929266615 155026340100774754 48204211167502134) (.seq (.w4 288019272077477134 127861762728599506 289570593065864658 302378387238231526) (.w4 42721071191622402 135325806059521454 197251125717012791 47929823069674338))))) (.seq (.seq (.seq (.w4 48204211338551094 307867054944092162 127727489372064686 122231335699418666) (.w4 51159380760789402 125049388219567678 24706414123651382 71092498535074)) (.seq (.w4 57922670066470414 125048984569449950 130819444768968274 252275996036859503) (.w4 166145726752161794 111684669757784546 127158466178255174 114492938330638958))) (.seq (.seq (.w4 94091130880988478 105204981378518770 125049156337344550 108299578320293374) (.w4 128990639265746474 95212903166185054 256077879722315298 307864817037675922)) (.seq (.w4 128148726623306498 87472208267642766 191371929607015998 39478920686542245) (.seq (.w4 273245667018475362 225958330501502726 211323268101251138 69879558248404874) (.w4 127299963816711486 53976926 0 0))))))))
def a18 : List (Nat × Nat) := [(1606,42374030938927814334988115297218183184),(1185,42205585329066435095788882705688772613),(851,2776770843982860628074591041955679404354027560),(2013,1557179363045921913389801883068129744484513200113182810124),(537,4270875841717812355023293956245409618219630604),(1055,7012875299615082780940714062131944385927732307350362290325623866757578762),(2008,190084365880315136711316835851849674416273755855781898),(192,734140070810230829),(621,7121177352522697130029),(1101,628946081520225517476514209823),(1729,628922808406925850705232502815),(411,354944710577880657273059020704287264794909715048797817691663476388383347007376908038866526638886173345355375085669336910644954505221)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 256077879580886637 135464164303245146 127727489372064686 237354214459245314) (.w4 128004591850030270 68050486288385938 302378387238755078 219906455284027702)) (.seq (.w4 198236029150792118 16959874689078074 98027536965895266 302378378690109014) (.w4 128145398050000270 282536188186891051 225958205981000230 115338183624040550))) (.seq (.seq (.w4 212027475188582550 111256534400705142 290695414747433274 57917262594252170) (.w4 68191223795092486 125052686667024270 128283524206104886 307867475711299314)) (.seq (.w4 105204981376028610 127582431127740454 87472079217172882 219906455284023706) (.w4 50884454354229850 198232993802027386 282530797822745126 14429323022238246)))) (.seq (.seq (.seq (.w4 125609426185527135 117730716617089090 118155188269029770 65237076515425374) (.w4 124341976836410746 139830509613685958 138281770121498478 127582667232322094)) (.seq (.w4 122238727326212498 127300062664262042 27094635948351326 109004824832449114) (.w4 219906455285204158 128144788408147055 247741018580520490 233837044162692982))) (.seq (.seq (.w4 122093711901137402 21891402354625918 154186523691778766 352649081849630) (.w4 139122737623145710 12745183435263882 58621207733674402 48204580628268370)) (.seq (.w4 39905788845950222 281092839525128694 53691723583783274 492600539809126) (.seq (.w4 133913698063812434 246502310054400134 54121585246932606 160229632683214194) (.w4 198236567171698570 307867054893636134 269310020961111422 14434820412476974)))))) (.seq (.seq (.seq (.seq (.w4 50176752268414458 126461255673775214 135320398601456054 262799891119282282) (.w4 125615396124297078 77339057510095354 111255125771225722 266073093055777718)) (.seq (.w4 256075646198546706 257342335057724526 307867475711299314 127582667219079106) (.w4 289571091109061010 127300062560460262 27094635948351326 42717957531703898))) (.seq (.seq (.w4 50174132484873327 282425395196005878 113511680014619721 101546704403765902) (.w4 112241696849988894 69878308369795918 136729341210856054 118999024741714578)) (.seq (.w4 127868626142044614 282534392762932334 134478529191415290 237357908146065230) (.w4 127727489372064686 302381204743851562 42751681524990722 304209559437906325)))) (.seq (.seq (.seq (.w4 127582431005707810 256111174165012882 79872010197211789 80153137339765426) (.w4 102389978190121050 74100531805095874 141937860976250610 118996821409467778)) (.seq (.w4 41597112807361375 112664235754856526 83532997355047606 70019045897604334) (.w4 203581915929316186 182046378804317562 102812177769635210 138137953027033318))) (.seq (.seq (.w4 302378387248058094 81700308979355586 118997444187196166 256075611842481722) (.w4 208223951019740011 116324673228049638 69879270443125878 138278789354818410)) (.seq (.w4 81707339846323978 135323005732195078 80440388969204587 290696501341259926) (.seq (.w4 136589905105325230 19354529305659418 138278690683817382 105204981376028610) (.w4 127721467839843882 135323005891053842 109848949144718175 109885005377506202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 258893797580938321 253679329324633726 293937153101202154 307867359825301022) (.w4 121671288887513026 219906455285204990 57499482682755346 19358648146790294)) (.seq (.w4 157105964210390190 70301568844106790 75508207507015922 107175800110385098) (.w4 138137596581580230 105205406583820114 122234406570237990 87472251110098530))) (.seq (.seq (.w4 135322988568186210 179901898471053418 14990052197474082 67204196174501994) (.w4 16397216764989778 226378404233544162 39480660093898242 109427303755617438)) (.seq (.w4 109708520855244194 196263566507838358 83108233570618746 161077162900916266) (.w4 95217335515816110 137715517245166578 138137523587452698 138278793650441982)))) (.seq (.seq (.seq (.w4 105204981376028610 123357235606261290 127721467671547282 57495174830557458) (.w4 42716952424023958 127867251883968950 157102425280679686 104224229924736038)) (.seq (.w4 73537487361870906 137997322968172602 109428191710645166 134618588137201034) (.w4 109461792184930134 74275175079101 26248338399100934 127165510027775514))) (.seq (.seq (.w4 122237417157234926 81702009740135810 301147170437923366 140389662731739641) (.w4 301111707038319018 121387249808114862 124066725366009378 105345254957064262)) (.seq (.w4 109708237345065830 137997322975908026 237357908149473114 69878699210244866) (.seq (.w4 127863923087051814 269310020944596370 135322993018080810 166853630880094314) (.w4 283375390348218014 106049402165464578 70020033734445306 104920963670541486)))))) (.seq (.seq (.seq (.seq (.w4 219625646028032918 105208516123495398 127582431127740454 87470103532216722) (.w4 135325806059521942 122937101705713763 270572316274232215 255058981260165862)) (.seq (.w4 147141733637097010 244672125675312582 127298224319038638 104503252428983190) (.w4 219629721931679690 83109036804738094 136589935176255426 73118959981628770))) (.seq (.seq (.w4 128283975193665190 307867475701992286 237357500121550786 27101194364455854) (.w4 127721467639696786 269310020902914322 191233773315231282 165303702996849509)) (.seq (.w4 59885452827623550 70826162848490 128567688033533958 302382995878909398) (.seq (.w4 121670228030595630 289569875638552574 39900609221696998 127862106314578522) (.w4 256467391321804550 257061070726596186 122236528037400198 195279262200856714))))) (.seq (.seq (.seq (.w4 235495001503236770 122095730567748550 197671197952410734 64673920462299034) (.w4 12175199406065338 24277961918709782 70688762429582 73537569013437906)) (.seq (.w4 127300058419365826 39900789557239534 127865843001001362 105208516134117934) (.w4 87469176075652650 135322992803515778 289568685889755242 170509498528407014))) (.seq (.seq (.w4 46373322653244254 24277236111574530 170539396692117334 297029744188003009) (.w4 197251099906346414 139967480307453870 302378387217261102 71990938406814466)) (.seq (.w4 289574093303516718 107317490134654438 254673549823773446 147991501491078918) (.seq (.w4 121393593721887582 307866934543455138 87477576868891566 135322992803515778) (.w4 289568685889755242 10486384022068710 39900609154975014 5397711493722))))))))
def a19 : List (Nat × Nat) := [(2007,3306423983766264516924348953780253),(1828,631422265195742635436752306234),(1661,309514329593100854273260101637),(416,1280649306360999380953477998745813413146916469524704893181259767930884),(2006,39879395766676701852356468073170198557),(303,58337164784493410631925805),(1819,631407756720695054601254666298),(727,2843607740046239748775554302297803580940460048),(50,2765466649296201813158911185396191864448819212),(1961,545855124398342340490751071737424953327694),(777,5999246225170568138503892367933092104093155406),(741,626473225380003723977164087455),(1738,699662751974778551245983568217469100621871),(1822,2292177235210941841921675404361733),(1981,46952557803288097831794387754497068362809240272902),(1396,85737802186075506586402225355091189789),(35,5731699875634154813095767362850949594135756810),(1358,72542670412813353494364205),(1211,384647958820069197628081802189798534332104465285603338),(1256,48417973545385216904241045988035492945683303481389)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 24277236111578017 46127456986007382 218918449538080993 194573492632487822) (.w4 104224229924739110 193023709464824038 127582748829877534 71989894836986258)) (.seq (.w4 81704823002697262 191200096620315838 46127456986007382 297033291940040205) (.w4 133212085176834598 66076828498857606 24418682227326982 135322988560458286))) (.seq (.seq (.w4 27100185209935978 39900609282639038 118016502570654298 246648339005900842) (.w4 236514342210833762 122093986784022142 135885225632897603 120548554497787842)) (.seq (.w4 226098415129133702 246510775401121334 105204998560095306 236511000712513534) (.w4 127587370165405042 226134089144934802 242705194025558265 123221153712375746)))) (.seq (.seq (.seq (.w4 124767668248189790 196122129034321034 226100794443633326 307864473423256130) (.w4 237363001967316746 121670228119192322 219906455285204990 269310020902914322)) (.seq (.w4 54115061073253690 179655005310452407 71990938384536554 130824717961890066) (.w4 165162630216879762 127297648814657818 128144607855711210 307863403977966262))) (.seq (.seq (.w4 237363001967316746 121670228119192322 135322992776251390 191200096620320874) (.w4 226800775495058103 70019045876893750 92537984622594906 127162735380990646)) (.seq (.w4 107178162446868642 134617703346544010 135182470121721686 121671323319996354) (.seq (.w4 127300711163168766 127582667369812970 222052701982630290 96479428966288921) (.w4 204285603370306294 107737942678244430 69879270443124778 272967142679058598)))))) (.seq (.seq (.seq (.seq (.w4 154044785269080074 235532547046051722 19352691174216158 179373843890111550) (.w4 128144607847713798 237357500121555502 27101194364455854 71989894729764274)) (.seq (.w4 81704823002697262 125053477093311678 71758188188986 68055823853519542) (.w4 247038726838622314 63268223956262134 130965482369648182 19357389835672102))) (.seq (.seq (.w4 301355855301253226 129415308359828066 309136801643172514 158119025698740298) (.w4 198795617227970638 120404600054813226 83108882216064310 98310618207029290)) (.seq (.w4 50174132274007586 45530568295648758 125046003580600994 121669755635045690) (.w4 122093905340990654 289570593000197502 135322988560457190 87469176075655274)))) (.seq (.seq (.seq (.w4 19634793257796799 284508625932587610 284369164229085182 307867097679073590) (.w4 88598112324226606 196539904640222778 89020363409262498 135327313743250622)) (.seq (.w4 302381204838875906 24278859577597019 39902786834862474 132786398144529075) (.w4 222865447115230922 170468861569473062 195281947392021082 255376790490254982))) (.seq (.seq (.w4 56085987384164354 307872483561243758 127862677518228058 42716531515656674) (.w4 219906455417069606 197675249435313263 126171478554380286 14988544657662206)) (.seq (.w4 163045103983985050 127728666205033134 27099210083929486 89020363430889910) (.seq (.w4 289568685896175118 128570406625025510 25971569680289414 9926298765435134) (.w4 67068974727102738 26108219327317506 123357235545702538 39902988597923218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42716544401737266 219906455417069606 197665821732536459 196125290215441938) (.w4 18789178588730102 55802562309325130 121536216717398554 127862677518228058)) (.seq (.w4 42716531515656674 219906455417069606 170792541141962374 54113579322901166) (.w4 195700298658939222 237357483097133594 89020363443995394 289568685896175118))) (.seq (.seq (.w4 129133356578446822 269590219312696966 11610857821766318 129130354437855458) (.w4 309560615209111130 307872324784818174 73397269524713006 289568685896568370)) (.seq (.w4 10491653894905318 155026185500923379 125614240752017246 57217702545264130) (.w4 247772864564363822 47219121767252106 127862677779713878 269310020902914530)))) (.seq (.seq (.seq (.w4 11474028958387974 39904053714949114 55565351486554882 304204091961843153) (.w4 196125290083976714 18789178556486318 163044730351190018 87469176015102510)) (.seq (.w4 88598112325668402 135327313743250622 158229098113996906 25969899979343766) (.w4 127582430974123118 127300968900010386 101793219343489130 126177272284122394))) (.seq (.seq (.w4 242001742789020398 158263164697121078 634751115136910 170792542296933906) (.w4 123357235342148258 89020363430889910 289568685896175118 128564913355169254)) (.seq (.w4 39480741727243810 219906455387312666 200346465602667171 70300512274550046) (.seq (.w4 94085895123830722 179514156149837614 105205376497689030 123365636399500846) (.w4 136765784038903354 248057290051100925 128286951595902870 46374499271642926)))))) (.seq (.seq (.seq (.seq (.w4 39480741713739778 237357762140243006 73397269614363394 289568685896568370) (.w4 219903543297777126 8377730073464582 115478203906067874 302378387233382954)) (.seq (.w4 299246609798598066 221877725013541802 115478985440297426 132086155180969338) (.w4 45531457380487650 70157902096433686 105485532913795074 74523246980568258))) (.seq (.seq (.w4 68336921916672846 114498929766237794 104359847817449022 135041505113344658) (.w4 135464164145303298 237357483097132586 127862248077722370 42716531515656674)) (.seq (.w4 138701036091543098 71996620686563878 219906455285211390 247037292453240870) (.seq (.w4 210057523977848462 16436013174292946 90287705197710581 92683403614031346) (.w4 128005261928631410 211129905907010 55803215169259162 134760360848196302))))) (.seq (.seq (.seq (.w4 138841262560448258 59747335282036594 302375883275308694 18788955177421494) (.w4 19356316176941058 235530717481468990 88598112529486362 289568685896568370)) (.seq (.w4 128142310010199526 18827768883381358 281132566899396097 26389853219918878) (.w4 297026480003812330 18790200653192430 48204211233820310 160940952238753038))) (.seq (.seq (.w4 71995040022331942 105208516123894014 122239736492658222 213995618223589414) (.w4 127869403563629094 42716531515656674 27096096370270246 182715149217761718)) (.seq (.w4 101404901783309466 112241696849988894 69878308369795918 136447866234145398) (.seq (.w4 114352213745666706 127300689895560174 88597962182037814 89018701247352378) (.w4 134478434743813310 87507667419729742 0 0))))))))
def a20 : List (Nat × Nat) := [(2153,7708117872921098583191943062593540),(1853,2555860940669134318508508474327047),(397,284379357312538362124016013995226285944798265464823818),(172,309519165370166289084595781637),(134,3150906624410813269826677454689685962647577507634677366788),(1278,20605001551249929117806746122099834885),(116,408388024033031052080738182337216515481607),(621,279064775489972828721509179762957365911581)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 219906455247719977 269310021084193170 95637575533560578 127160197029893390) (.w4 213010051979740094 108300987051871650 128145389696910574 69174565069725954)) (.seq (.w4 74214951946150 138135101378077202 137997228479024890 289570592911331162) (.w4 15270844386713062 139826931887309910 87472238268586534 127306453739965994))) (.seq (.seq (.w4 126139280115570794 227366998162212222 47924862262379994 48344952935880938) (.w4 265508072863237366 109005095363085714 135463631557040014 269310020961111422)) (.seq (.w4 237354965978907394 127443132421967754 307872483633334710 219906455285205994) (.w4 125757357575019899 127583869716204942 127304301716119954 135321764494510002)))) (.seq (.seq (.seq (.w4 81421530311792746 163615776378523138 218740566590118 122091130547011586) (.w4 39063880874658734 127721467672071718 250200199653826598 250162219347943705)) (.seq (.w4 114351895879814682 127862123698916922 89582196734500218 141939222417442862) (.w4 27100185054481966 235531430261359026 127581202634969962 135322980138295698))) (.seq (.seq (.w4 108339392648782078 286756616337170089 71165506296906 41308542506173682) (.w4 105205071545044542 27095864442036262 235528454033703346 127581202634969962)) (.seq (.w4 307872483719319302 289570060393024519 219906455284424166 288305214036281791) (.seq (.w4 10486358116730358 70375187222198 44544778758594498 139823886548670570) (.w4 114070359877193610 142922190121800558 34554903905247418 127582654340862082)))))) (.seq (.seq (.seq (.seq (.w4 127723142662660498 33850103055879942 293230957287901910 90708466119675394) (.w4 175013228115200302 73537873944185382 90145236863361198 70019032973379658)) (.seq (.w4 171069039253326222 224409788624079278 41450937956372610 286054590857416110) (.w4 128284310219198002 108301369269622726 135041732633759266 135464164145303298))) (.seq (.seq (.w4 289570592892325262 15270844386713062 174873517130318934 135322988522966566) (.w4 122134351042910314 138559817781289209 302378387238229130 15270844518572070)) (.seq (.w4 69317085041728090 87472238187449906 287566102755872518 296189996514610630) (.w4 128290550762773306 49618127507365922 44824892188984638 127862123571250418)))) (.seq (.seq (.seq (.w4 105205144540350466 27095864442036262 139967699440435634 87472238268586534) (.w4 302381204743851562 164278512382321198 281131574796289946 53132398321800330)) (.seq (.w4 11612202188866906 147281783834739446 122231739403148538 235528453926357438) (.w4 127443132216837206 289570592804374966 307867054896913894 219906455285075502))) (.seq (.seq (.w4 238343709533249938 103485457932685046 266069528264772566 84233974563538898) (.w4 27136378746375922 88175912693992973 27094528534710986 269310020868705634)) (.seq (.w4 109009957201969330 105063844448903418 138846605445105562 221170305169035110) (.seq (.w4 15271248029620774 135041732623012714 127585776904380974 135322992865124754) (.w4 235495753130776682 42013819139200550 289571241344434606 134762899109517134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105064351422418686 127585776904375306 135322992865124754 249427690736130154) (.w4 139822697058209406 283663595656517014 297173767494500782 265080345718622094)) (.seq (.w4 111397508311223870 69878299962443822 121536216514234718 237361898142895586) (.w4 127723486474473002 128142657867812594 266947960853828774 353856070032517))) (.seq (.seq (.w4 20196029295565682 139967961354935518 148443327587618694 120684528813020317) (.w4 109004459649338458 220170766983042 242286791074717950 197247526389358462)) (.seq (.w4 125048967394693242 128142657867811754 84094800490468518 266913450856481198) (.w4 266207658736815114 134619305423346266 302381204743851562 6408225550077686)))) (.seq (.seq (.seq (.w4 261285458805456902 124064002374961054 117875766345010450 119278296397318082) (.w4 297030349941181466 42011426655510782 120542120612007342 266913450665123878)) (.seq (.w4 88459187349947462 135041732624583690 127585776904380974 135322992865124754) (.w4 118260351588964458 124907310708230090 92256861876849170 6266728918745090))) (.seq (.seq (.w4 270432085475133354 134901119704043402 127157779152047874 219906455285205994) (.w4 116465402223169671 90708096596511666 69035644396964994 96764146494151934)) (.seq (.w4 211121384259918 5418588728925974 197247526387781250 297176271309181062) (.seq (.w4 42011426655502922 138278707750833582 266209093262320174 138143072676813402) (.w4 47780839130992174 135324770972016678 168119800040888426 141937976909827310)))))) (.seq (.seq (.seq (.seq (.w4 135322988567662126 126561741844322410 127160952867064258 239185506900969830) (.w4 134479800568319226 297030315442900726 102951579532593046 96760577394937118)) (.seq (.w4 127585776904375866 135322992865124754 126141105476016234 37929704714994634) (.w4 231868888545431070 70161501416654998 69879382128266474 168119049746849890))) (.seq (.seq (.w4 107315889021585642 128001521013164806 173038487999815930 126032506093109822) (.w4 124202360577661954 11753437941144042 496491801281418 6693575534379014)) (.seq (.w4 5427462130958518 129412108541696742 138278518766898778 237361898168061890) (.w4 127723486474473002 121530572962598642 127868845110526382 20624753056486566)))) (.seq (.seq (.seq (.w4 126596053254311515 132793660934262214 249457780215058122 70379571708646) (.w4 119134475024928314 198514494505554482 47781006629739046 307867475852329390)) (.seq (.w4 302378387340336526 122234616891772758 219906455339470386 159955716990337611) (.w4 26108219523014346 42018088111112578 214980372504314126 70025020161068486))) (.seq (.seq (.w4 84373299006605250 88317577983232346 134756774425467026 127585776904376062) (.w4 134619305423348114 135324770972011922 130541546325252202 49054202449828786)) (.seq (.w4 260443284218911210 259204443898714218 496277059208089 29907723450124510) (.seq (.w4 127016100952214278 96197953910149306 151792289788137842 83671797713800082) (.w4 70019050152986974 107173845866973226 297171057300670462 69042602))))))))
def a21 : List (Nat × Nat) := [(2032,29322792828313866370938020841860431744417526792199),(1686,89616707862573),(1913,76473450353626657722753169),(192,1062229026972746966485362303116),(1571,6490774670940670680129408296411165),(1321,4888538608602522897917046893699101),(146,4787126560584264545797310637269021),(1841,12655421829802442761926857720348636274517136475772078344241162),(526,761635863319529295772282839669778606526856845766727557441757924338645616333177717816489302316436339659747235990744571920)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 259171802113968185 137997228479024490 135885852609421870 108582882897891102) (.w4 127585776904372810 134619305423348114 219906455339470386 280567306424453179)) (.seq (.w4 38493234235116858 63269198748813218 222864682732555910 38493234425825090) (.w4 121392854840679427 280564815432321710 14991117412796646 73539188169050050))) (.seq (.seq (.w4 71990496199116846 42019209297725714 135041732633364538 88313948663254978) (.w4 211907321864230 185988492903390210 237361898143026746 135322992865119786)) (.seq (.w4 20621849657940074 42018048407085458 73541898345972122 307864057036474306) (.w4 128144036775266210 127585776904375310 134619305423348114 185988492858559962)))) (.seq (.seq (.seq (.w4 201290595010154246 161220842385900714 214981558090927626 13582582874046810) (.w4 70383777155114 65233833811314626 26251327736192394 38493801234636838)) (.seq (.w4 20621849633689146 237361898215116338 127723486474473002 121530929535848198) (.w4 124068873018578087 188244342923532998 260017004641849486 26108318298210398))) (.seq (.seq (.w4 211125560214846 138841777967923202 44544778758587642 40322435228572198) (.w4 185988480117309874 219906455285080622 186023505633812882 43986776626496757)) (.seq (.w4 127582422449849390 5384354893731946 280003291254427222 88321610882682170) (.seq (.w4 96621704128826930 84236010432302938 266209080493017026 138143072676813402) (.w4 219906438111759918 40322434154860294 63411062720368166 69878733647449658)))))) (.seq (.seq (.seq (.seq (.w4 126316016935574922 127585776904377510 134619305423348114 45145679205830390) (.w4 15414605498881105 127165552961462310 41589158593896698 237361898081027246)) (.seq (.w4 127723486474473002 92151978841673478 60174130484157897 492587676009986) (.w4 65233833810788354 74242901350881974 289568840446840322 127862394141346254))) (.seq (.seq (.w4 177549170056044642 131521366972762810 128143418299582658 126316016898478290) (.w4 134763388810499238 91691850286304646 135468703895455698 69878407217614786)) (.seq (.w4 138137742619123082 219906455285075698 165018580353393042 153617929961410062) (.w4 297171057100655534 37647752921554982 127443132217229734 45110082397867674)))) (.seq (.seq (.seq (.w4 91694384500508426 73537745060434130 290695414747695450 135041732623670666) (.w4 71569146866896730 237361898215116294 127723486474473002 105803515212140294)) (.seq (.w4 70375420270325 127020619131323638 78888050270342670 117305845512996906) (.w4 139966642823171642 289576451232042886 14848279630256678 141943152410165694))) (.seq (.seq (.w4 237361898108554662 127723486474473002 121812404512558854 257903446781100475) (.w4 62981780721305450 127019996355038782 120686100743135314 72837725527936514)) (.seq (.w4 79306019229861918 70863573897250894 70019041563446794 84374703475725354) (.seq (.w4 128146115396837402 105208026463933374 135041732633370662 121811523906113474) (.w4 302520649440103098 127585776904372666 134619305423348114 219906455339470342))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185706799055798655 57213064156224294 176984248798744030 127728498573643858) (.w4 135323005733899826 268464320520295003 59744891315486726 105773618021601882)) (.seq (.w4 128150307276916046 135325806113263110 74244631169309274 302378387237571142) (.w4 247776300600822343 60026469371412490 38074535094978210 70302238854023750))) (.seq (.seq (.w4 135886200469790746 151789291928227290 181626352524269238 15411203916505342) (.w4 177544243550553422 134756619975854778 135464164303245054 266210635141023730)) (.seq (.w4 138143072676813402 134622118624300590 292631651517926334 91273864048478338) (.w4 73958020515433986 181765161368363046 96621828680650970 297176271472495594)))) (.seq (.seq (.seq (.w4 42011426655503482 135041732621568958 71569146866896730 237361898215116294) (.w4 127723486474473002 105803515212140294 198514163782975641 289568840543444758)) (.seq (.w4 151508538456082894 127862956791631606 127585776904377270 134619305423348114) (.w4 163859169046499078 61157626318225586 219903783700208358 57497558279815279))) (.seq (.seq (.w4 144611684206445998 78183357828898898 128143714450871834 105208026463930654) (.w4 126453915338612774 101966593162418138 70159783347292206 84374703475722182)) (.seq (.w4 221172865027609646 134478434752336822 126314079903621678 127585776904377510) (.seq (.w4 135322992865124754 221207375115786346 43988120952833265 237362598156633130) (.w4 174873517039619974 219906455285075494 289533343888253330 173744331574418118)))))) (.seq (.seq (.seq (.seq (.w4 235525331490769618 221172852206142586 307868931694201790 302378387340336526) (.w4 219906455285206870 47928799728471794 131941401962284382 49054670700746486)) (.seq (.w4 124204688464740354 104079158748845394 68892149701481294 84798247366887378) (.w4 108443008884738394 139826966123972590 28084316824346882 135041732670980890))) (.seq (.seq (.w4 127585776904380974 135322992865124754 192077163157592170 198795561576894013) (.w4 70019148975904734 134759454518217054 127585776904376062 134619305423348114)) (.seq (.w4 198831016489848326 246649636092058729 42016877188553602 124066656665534734) (.w4 69878299962443822 266214354543511902 138143072676813402 302519339482025518)))) (.seq (.seq (.seq (.w4 36521792897357138 188244324587636082 776068381474834 139971088109082878) (.w4 280567306458959750 71483478707674 127860796361347890 134764982061962770)) (.seq (.w4 237361898328624894 127723486474473002 192045535066263282 126313070519193078) (.w4 209036422420830314 81559545685938102 91975365426219878 127164981632109886))) (.seq (.seq (.w4 123216957436535034 108442132558450414 302378623461302530 133355494217647279) (.w4 297168493237703214 220191323185944706 237361898087586778 127723486474473002)) (.seq (.w4 122375354465980166 139826927407142054 35255506644602762 132508908832883694) (.seq (.w4 11615427814162750 58900651302518786 634132628440594 139123274419608798) (.w4 122239904159177254 50176752330809750 4577655718609990 4609996822610722))))))))
def a22 : List (Nat × Nat) := [(1792,86072624211243855965322267964603850781),(110,3306421507886886999008041060663329),(657,36557826843903064059153832722458804276),(1291,8681349204487598962062866310881312),(27,215077233207060439786019371761976685502474),(266,31904778320354331018462501488130654240),(1321,6014075460078082064431),(1364,49267306168962947544899616),(1412,3306419040469990200369841531256848),(32,149672658450243050184857256303287301094728175435481092)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135324770857195025 102677048329345130 128009406560930926 266207035904696570) (.w4 138143072676813402 297312052412878382 132653768336447594 56648855793507986)) (.seq (.w4 492604874884378 12033431064215554 130820613099684170 50176752156216902) (.w4 297311253540570182 302378387340336526 68613633828392790 28221996052057614))) (.seq (.seq (.w4 192045535078190442 4614828656892010 157702474005945573 283804831231969022) (.w4 70025020196195782 139825265297524674 120541820056966838 108440328578600534)) (.seq (.w4 27655777720672514 50174089457372522 266214354590830326 138143072676813402) (.w4 185988325461003822 219906180467204502 76211859464228614 182754554458872110)))) (.seq (.seq (.seq (.w4 221455924901254018 90286532715156894 82404340005669982 70299657592702942) (.w4 126602443959240650 84374703475723786 51440395981229014 96765860411150554)) (.seq (.w4 198795612970752146 135041732633366266 124486528384044802 127585776904376074) (.w4 135322992865124754 122374997892730610 219908186319819942 119982185682605587))) (.seq (.seq (.w4 101124298539208090 72840474505322646 82127396238330030 90285519091996818) (.w4 83249336177985614 289571245680166958 27797790761748430 84374703475720994)) (.seq (.w4 291683076857727962 121529005275681718 134902743353202194 135182478711918318) (.seq (.w4 266209093246062426 138143072676813402 134622118624300590 126141835668295062) (.w4 126454881716214202 151787956193265606 135041732621306554 71427485941829570)))))) (.seq (.seq (.seq (.seq (.w4 302378387340336526 219906455285206870 70588991187947250 14997611450796030) (.w4 105201717192360346 28085965940007318 127723086787183382 302381204743851562)) (.seq (.w4 192040020328254870 297169403683832599 134756606822653990 138141088531025662) (.w4 127722476988993266 302381204743851562 289570962423054751 84231865683347394))) (.seq (.seq (.w4 177543315903417894 108438679424534514 122377106633728258 135041732622619814) (.w4 302378387340336526 219906455285206870 69879501404999410 176699831566272098)) (.seq (.w4 135882498402885922 111821361308176166 121812026482822062 174166543884160382) (.w4 266210635141941922 138143072676813402 219906455291629102 69878570462121067)))) (.seq (.seq (.seq (.w4 180923584023699486 15692679057449214 71567935658074150 237361898174090622) (.w4 127723486474473002 219908001473040114 73503566832275206 214978710505852186)) (.seq (.w4 302524068391750378 126312361816949146 266209093243571306 138143072676813402) (.w4 185988475784859182 73503566844860522 214979006858595610 71990938419137258))) (.seq (.seq (.w4 179654459895093215 135041732636774754 105204959901192018 109602662755798402) (.w4 128142821076573837 68477006535787226 99575687975996958 127441208172022558)) (.seq (.w4 81420487568070622 266067402305375274 185988475757466446 138141088531025298) (.seq (.w4 127728498538516210 268143156836765446 68894339918529242 128145316512599578) (.w4 178248944679062166 109566619440712478 173885962265628126 135040491359640970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105204685010964226 127303618898627970 138141088531027110 127728498538516210) (.w4 83918441709637382 135041732609247910 65381357479170419 70375232308738)) (.seq (.w4 39337311516820726 69318008465327506 69878733652037170 127443132421967234) (.w4 307867376923908062 120826546277781026 127585776904374254 135322992865124754))) (.seq (.seq (.w4 235495564152215658 174867585596071870 219906455285080622 151751454234845586) (.w4 41174947464546766 156434513757015610 185988475785252598 127585776904374254)) (.seq (.w4 134619305423348114 219906455366471178 130679768246948191 259027349649163750) (.w4 51159831779549138 300410815471095358 68751519621253770 111821610416153134)))) (.seq (.seq (.seq (.w4 50175785984527882 237361898263875130 84233519479721414 138137742621217118) (.w4 219906455285075698 298583606384238994 293372468020709286 123077843521834534)) (.seq (.w4 137154126461340270 297311253557481278 90286532703224978 266069528245373006) (.w4 70159787695606386 84801610326280134 156432288923453794 120826344441318922))) (.seq (.seq (.w4 138278789355474686 237361898168061394 127723486474473002 111821610416148210) (.w4 215015827650711046 299989217071662321 135322988604361834 206785816763635818)) (.seq (.w4 49048666167648254 44544778716643334 34836433608478198 118154707253005826) (.seq (.w4 109004459708975650 123219551672407010 43987313477099770 237925792929616230) (.w4 27938493861665318 141943152362197866 302378387245436462 289570794815819298)))))) (.seq (.seq (.seq (.seq (.w4 219906180335081438 39767730554244870 126598857743602894 120550448452665346) (.w4 175994305922799014 178249472992545514 74804730387175470 72412309041514814)) (.seq (.w4 69878299779992442 84233961692274786 302518128370584018 134759351394310762) (.w4 266214354593844990 138143072676813402 127300788521864750 214985350462117030))) (.seq (.seq (.w4 219906180335078902 129126810070126342 270435628895899218 127862106288620878) (.w4 307869966945294954 214985350462115590 245102971121998443 6974213275713558)) (.seq (.w4 130820831928197526 270433103391559254 185993986218460494 214985350475615338) (.seq (.w4 266212219985660942 138143072676813402 134622118624300590 44972931398146871) (.w4 6685032844829006 27096760807555250 235525559147236706 105063127188706154))))) (.seq (.seq (.seq (.w4 127306453686624514 289571237128377510 237920634733533150 302378387340336526) (.w4 219906455285206870 84944305409199858 127720131849429250 135323005902982698)) (.seq (.w4 134193214697145115 166563223590994322 211884147861818746 139125482099381162) (.w4 235530245090643822 84938963478185882 138278793650441982 111820068536525358))) (.seq (.seq (.w4 126034331479247886 289574642959326006 266210635141945310 138143072676813402) (.w4 219906433817447982 302524515068184943 84938976264783766 128144796740819766)) (.seq (.w4 266211520056334954 138143072676813402 185988475784859182 266035599125977194) (.seq (.w4 84233519319553730 135041835712713546 127407914633727746 119134453728878230) (.w4 174166543921644322 119174770521344674 0 0))))))))
def a23 : List (Nat × Nat) := [(103,8892064783598813978653),(1321,734140070810312751),(794,734140070810214433),(1116,1059753145750383479078880641068),(316,6510970433204569669617324231024644),(1527,734172507678556207),(1234,76472195966012550613852317),(846,10396137269818704266083035411337412841538133673111180361957393)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 185988475770443741 134619623343332750 219906223519632938 62846475215671046) (.w4 127441654896722718 119143120864483254 178250602568945070 266066642172185562)) (.seq (.w4 84233970268571598 111825329865166590 174166543884160382 214981815719234210) (.w4 237361898215116322 302378387244650326 178283343189970478 213572478026188993))) (.seq (.seq (.w4 285630647756588642 122234634068236930 71567574903230246 270435920883159190) (.w4 181766355466656294 151789115769430574 127864129317442506 128150307247035222)) (.seq (.w4 266210635141944138 127723164195688278 302381737393983238 264384087564458090) (.w4 69878570496495114 270435920896531850 174870888608632682 136448729603837478)))) (.seq (.seq (.seq (.w4 134761584754495706 121530233833066238 95777175966910450 127302360473870362) (.w4 134619623370200230 219906223519632938 178286457036672774 285635569711259901)) (.seq (.w4 174870888608636422 122375032307912230 83954544196914982 70160208556526518) (.w4 178246900275546050 127865310427291674 121529005274895190 185988475763627998))) (.seq (.seq (.w4 307867475708415734 237361898168061890 127723486474473002 186023883574677254) (.w4 85361330515549337 14850423064035694 128286079729075630 41031620220625062)) (.seq (.w4 241162523272873986 121530620219166458 132225793312493106 235528458236923758) (.seq (.w4 266211335221744490 126878954017200730 135322988560454822 212769293543741546) (.w4 126174850047872541 231726664734411530 73678495368155350 125608661751105926)))))) (.seq (.seq (.seq (.seq (.w4 69878299780124222 41031620308440038 84374707789826050 151794218204334426) (.w4 212728448150733634 134759931185400794 127862192274870014 132225793149575442)) (.seq (.w4 127443132421967718 138141088531027762 127724946599907058 302381204743851562) (.w4 241162522247537198 138705696207866274 95775750081550886 127869403540559666))) (.seq (.seq (.w4 138141088531030290 127584209111551730 219906455285211538 174873688927275683) (.w4 291647494295069074 138278690526005946 41025452484365999 127863717004255270)) (.seq (.w4 128144405991334162 266066354265460946 132226759528222462 237361898215116310) (.w4 302378387244650326 76814195282349614 121812211081879849 156996428706942474)))) (.seq (.seq (.seq (.w4 152071484264878278 138839875281158986 174867478404603330 128150307280981542) (.w4 73537478847957390 290695414747433306 138278703455739274 71569146866901550)) (.seq (.w4 237361898319318578 185988462899957590 127300956181827114 105522061710264994) (.w4 297169682994895661 218633212334146 62988158594651542 217655956847136314))) (.seq (.seq (.w4 29352603315275778 121531152783311690 124063018829023218 297874796146396086) (.w4 134619623343332750 139826592537054742 135322988604365350 266531014095476842)) (.seq (.w4 177963028654132793 138705631767364750 121531152784235926 266214049641465842) (.seq (.w4 126878954017200730 127728498538517670 135325806029245986 206673003803086259) (.w4 197247526387784966 307869966945295878 289567831159670678 285069445840934643))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72290777499110 121389732543270458 81982411093382934 144188088780396106) (.w4 206673901563353238 68329611861623202 214698798849400870 107877705179666098)) (.seq (.w4 70863573879819090 69878299780123014 126455203903768934 86626872781902042) (.w4 124063353832808854 127862931014618038 134478786916327698 135469227908730614))) (.seq (.seq (.w4 302378387340336526 126878954007498582 71606908213204134 180082255836289893) (.w4 228770408724104866 261427974238568450 237357573291445822 135325806006701574)) (.seq (.w4 204147700585503079 122378227696083246 47782561405141422 29634473525579298) (.w4 134619623343332750 302378387292491286 129130775381872174 298865120190369414)))) (.seq (.seq (.seq (.w4 126876943907491386 29634473457030310 67210127796050026 128150406159339070) (.w4 228777856231737350 138278703455735546 71568867575926166 29634473525579298)) (.seq (.w4 134619623343332750 302378387292491286 298860186338397742 220185499433474407) (.w4 128289850703939382 128150405977933202 134760261913085958 122375045152313086))) (.seq (.seq (.w4 47782561405141422 29634473525579298 134619623343332750 302378387292491286) (.w4 298860186338397742 93142428379451274 263954712304623473 14292781430932878)) (.seq (.w4 93101707584012666 235528428172152710 15138675355097446 127298516425444870) (.seq (.w4 266205863596463922 126878954017200730 127728498538517670 228813092182759530) (.w4 127165539981271289 123219800705008818 93101789422847139 124064496218087678)))))) (.seq (.seq (.seq (.seq (.w4 209215147887365690 70723124177078822 69878304088198066 85922854503647174) (.w4 298863038106636502 302519094737440290 289567844027663174 135041732633366266)) (.seq (.w4 266209093262315354 138143072676813402 185988462899957294 135325806006701574) (.w4 222401321254325654 139822701353173242 157838590205958334 260442751760400386))) (.seq (.seq (.w4 124062250024764818 156996578942717402 151790185382879614 105344254364815790) (.w4 85781635963881822 138278703455734154 126316029837124142 71427485940910066)) (.seq (.w4 134619623343332750 127585175480502274 185988462893539730 127124352339744874) (.w4 44125053130965938 70581209886036438 301675597440289578 134758715706642650)))) (.seq (.seq (.seq (.w4 105204959890968318 127585776904374254 72132071046979986 127722485606714798) (.w4 307870443578265110 219904509663708562 121389318959107846 299426671005733606)) (.seq (.w4 151929874871025666 138278703455736026 302378387340336526 126316004054077270) (.w4 135325806059522034 222405053581561262 70375465484538 139829405809974686))) (.seq (.seq (.w4 184442196407455626 123076147170053658 70583701121473770 74804730387177854) (.w4 84514998568945710 126316029833709918 71427485940910066 134619623343332750)) (.seq (.w4 302378387321982526 85361098612215214 72132083928861618 219906455284420142) (.seq (.w4 125758341305799846 125753582510444023 73537470215818438 217654213099589362) (.w4 124909149024226858 105344615064473566 85394672356101882 0))))))))
def a24 : List (Nat × Nat) := [(1321,89616707862575),(985,61963462402777863086800913),(508,89620734550094),(210,6014287148504572346417),(748,130268251051556701781893198),(522,735039158993265184528316261941110284484612),(606,85164905283156858125961150072552695104663086159220329781238226948)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127724946561240597 307870443609853702 134763418775619963 124068214695497470) (.w4 128143727347435458 266210635141550510 127585776781823830 135325806059004306)) (.seq (.w4 14997847673964587 126317571716353414 15027856697788402 261426853204525901) (.w4 121949491142398826 105204959891495514 105346637975980034 127585175480502166))) (.seq (.seq (.w4 127723005184123282 185991301873995286 127305147906034607 29352998548870822) (.w4 159248378739756558 217654440667843506 237361898069493762 127723486474473002)) (.seq (.w4 126317571716353778 122375375940814834 128149572837868363 208929966352305698) (.w4 29205161566734726 137997314370770098 105064269597969926 156860767768873994)))) (.seq (.seq (.seq (.w4 126456750139182838 126875750119839022 302378387340336526 185988699116736342) (.w4 128110506974449414 208929966280220014 190773524560416262 237361898160070914)) (.seq (.w4 127723486474473002 219906455339470578 291682200809149131 58201817055690902) (.w4 58759548750994478 492604831892854 14285278245748742 200911283707642254))) (.seq (.seq (.w4 295482598212439946 127443132241222182 138278424205005514 109145656980344274) (.w4 289569566399594910 134901003735208298 29634314594881034 127585776904375830)) (.seq (.w4 134619305423348114 295520252186530982 70529816265021 291686465603177898) (.seq (.w4 50032471362968930 122375466045869718 289569566399594910 134901003735208298) (.w4 29634314594881034 127585776904375830 134619305423348114 131420340764218534)))))) (.seq (.seq (.seq (.seq (.w4 139963722304658641 128145239346024331 121395066719895930 151647265845613338) (.w4 141938028469881626 292385815110422282 127723387537264374 135046847932993370)) (.seq (.w4 294391882673491478 60730109569206001 124626952328118622 117449112790303038) (.w4 162062922456700790 83108882155768150 70300950426617818 114632215486465986))) (.seq (.seq (.w4 128144105304951186 177404232017715206 40463357232612562 235528196388752814) (.w4 141943152372552554 108443021616680714 71568867575401502 29634314594881034)) (.seq (.w4 297035392101715790 122375362976620750 134619623343332750 135046847932993370) (.w4 135322992909684246 118011778356189290 302521478514018694 266213976784576630)))) (.seq (.seq (.seq (.w4 138143072676813402 185988462899957294 219903229922709254 204704787907911887) (.w4 310399814346804790 102670637090676974 295482203117128814 108441565653306762)) (.seq (.w4 29634314515059050 135041732633759126 302378387340336526 126878954007498582) (.w4 29667136683316390 111962919112214937 109147087118606586 237361898158361514))) (.seq (.seq (.w4 127723486474473002 135324770971094770 118011000895674474 297032853833189722) (.w4 127862106325978682 135041732588804082 302378387340336526 126878954007498582)) (.seq (.w4 126037131834627238 139967218430805923 123219066345293762 177404631424241162) (.seq (.w4 297029675544676774 68475975989530170 174866795350001574 266214354529095206) (.w4 138143072676813402 185988462899957294 135325806006701574 124063856503195555))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134618025642234070 127582431054597974 135322967047610770 33991013396422831) (.w4 44550267937689122 123078844253668754 111257616820541302 134765128089405786)) (.seq (.w4 15272115605671678 174873516975918598 108441441087332910 190773524574702622) (.w4 127585776904375830 134619305423348114 109183817604076710 124062666633059721))) (.seq (.seq (.w4 120541669756438870 279160047333084854 128283781895094638 86914236072397854) (.w4 134901669507304458 266208758248443638 134619305423346266 68751167325408790)) (.seq (.w4 138980453859393970 127583869910323050 307872483719319302 44547175578373995) (.w4 128146111021515870 289570030286736306 235528423866961766 266214354627920306)))) (.seq (.seq (.seq (.w4 138143072676813402 185988462899957294 135325806006701574 126417916056896330) (.w4 128286131393600878 72134605097339826 86626022240882182 15279249713335842)) (.seq (.w4 134619623343332750 302378387292491286 127758584870407726 46374396395068737) (.w4 70375187353274 6263013659319306 129130633564979354 302382746694782546))) (.seq (.seq (.w4 68751167438919786 47819459621225806 169243411895755001 289567844044579074) (.w4 126312362084601390 71606908213200882 167695823604483269 11751784539950510)) (.seq (.w4 211121318730786 53270773823504386 302657289473689062 128141502521612834) (.seq (.w4 124486154704985382 129130582033370998 174875561435532930 282109749536296490) (.w4 51026734899729894 121529005390499390 125614949370596863 218921073793114334)))))) (.seq (.seq (.seq (.seq (.w4 292104408930782738 136871586345063278 94226207454991054 70301521575610514) (.w4 85922867373737926 126455654932484866 57779961069764722 54678526481341462)) (.seq (.w4 134478778504249362 124486519791488758 126877519413841338 127583869972717394) (.w4 307867514421059986 71571723834557866 92679511332195710 95217142441247842))) (.seq (.seq (.w4 215121118841209642 169383951831994350 101826031982940102 83390107992656018) (.w4 70159774756440014 171209776741681554 4014877538455598 134760249066851686)) (.seq (.w4 87612859758481150 174875561576435222 139547239382584874 126034129813178354) (.seq (.w4 68050486251032118 124524203828252114 139408468761451077 187114825517991242) (.w4 70159783377307890 81280347123288466 124486167596043006 128283983832350834))))) (.seq (.seq (.seq (.w4 282112167604718010 302519004477066990 197252817786049386 219911720862814078) (.w4 187114825726926886 70159783377307890 99013270656059794 120682523084392890)) (.seq (.w4 302519004477066990 197252817786049386 219911720862814078 166422095046938067) (.w4 248477376596221242 128145660184953922 142078362231049762 210900643366377490))) (.seq (.seq (.w4 94226855958743282 70159783359875586 86063604861962178 134760249021499782) (.w4 139404732214611710 99012815351778746 302378387282141590 307865439898113510)) (.seq (.w4 250691403338026506 127160231335757710 91552856652322834 174875561428848378) (.seq (.w4 139547239382584874 51021181581861422 77481335732930546 70159968166283422) (.w4 146054784664412290 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1131,626460229353520771433149636652),(994,26254078526754710600938400413770817543),(508,10939539534),(410,38386973796916739839213573),(2004,8892231453073340112928),(884,5152328786878765180937949317046287),(640,586686847621986180615243832834712878719006),(650,3383934255302206426180905184580017807647761294116220526606),(1037,474339133886709010472805332169831824061478097724665849127126864782385605627084830)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 110411933414658101 28503204907256398 71004612134768146 127299852159093094) (.w4 143486252526281170 134760249068949482 124912168230784858 15133134815299966)) (.seq (.w4 135040293708434946 127583869972712190 128989780116316562 129130637782486658) (.seq (.w4 124491703821211110 219902774497054202 123646720678104454 251572170010757106) (.w4 210899011300298258 70160212993444694 102952618911008710 126877519501795414)))) (.seq (.seq (.w4 137997228479024878 135463605800603510 302378387282141590 307865439898113510) (.seq (.w4 15133134745046538 135501728070180690 283523321887526457 123218211623215734) (.w4 92818948568713158 126596680137905586 122372077226888722 124486442410384338))) (.seq (.w4 123642004658521514 130819483423673938 302378387282141590 47649035179202022) (.seq (.w4 15414605526534130 15133134745046538 125931578862018386 240035781534220465) (.w4 126734939578106022 99294170231275638 125893598307623370 14707529359887878))))) (.seq (.seq (.seq (.w4 128989681332199250 302519223513583190 197252817786049386 47646350981402494) (.seq (.w4 6236244262068262 255509088594233206 47639766536095334 261984885426126967) (.w4 255545548565577894 102250417477847397 126175013199481530 135041732522475950))) (.seq (.w4 302378387282141590 307865439898113510 261671281071820306 29066154824243782) (.seq (.w4 139408279843046214 130819483423673938 47649035179202022 282112197452701734) (.w4 167270367380084842 261705094098256698 139407704256617522 47649035179202022)))) (.seq (.seq (.w4 282112197452701734 136876120776874090 142079663562099338 103092669230417490) (.seq (.w4 101825731123547126 70159783359875218 86063604861962178 126597238473689478) (.w4 122372145947676718 135041732633366258 126459318516256594 126877871777185906))) (.seq (.w4 130824104807301238 302519167677566594 307867514421056362 127580717300129830) (.seq (.w4 292069208538814570 79730735736753970 80576844337976014 70300950338276210) (.w4 86063604861962186 126736751952071050 135041732633366258 174875561428848466)))))) (.seq (.seq (.seq (.seq (.w4 139547239382584874 126456505487001586 218076647826102378 77061010018999090) (.w4 79731964183252358 103092669221376718 70159783353191030 85922863093712838)) (.seq (.w4 47643851148955378 219062013170225042 120682518786412042 302519103225141830) (.seq (.w4 4160983762539370 289574093440224818 128989848831856262 71574408199607782) (.w4 128142649517444851 122371708082789874 123641742752288502 99156782646231154)))) (.seq (.seq (.w4 127583869972712982 282112197389918610 130678750379710570 139547239221104214) (.seq (.w4 261525900585673262 129130582149110442 205554821096640130 224832043984689706) (.w4 96905090108689922 127300165867081274 81285277870000066 87049999884946950))) (.seq (.w4 122375358681518126 140245029670426706 138136870845615462 302519180557356922) (.seq (.w4 47648867664335722 282112197389913622 129130633564987430 307867514421055058) (.w4 85185315328034802 138136475590660586 126280833647447802 77061821721675150))))) (.seq (.seq (.seq (.w4 80574645256785286 169381946080561102 171209295721467846 250586957157174014) (.seq (.w4 123642094860835990 302378387282141590 289567509110785354 128989848831856262) (.w4 51026734899729894 128284305909155422 219910934936227422 143485015574086987))) (.seq (.w4 4016243371345866 137997211394051430 130815622245977530 197247526387781250) (.seq (.w4 129410304820318078 127868845110395706 258289930629095250 47642661435539874) (.w4 282112197389913622 130678698690551846 127583869972713094 71569271472464274)))) (.seq (.seq (.w4 229581969790673454 30048674660320818 231024669708714994 49895350279931442) (.seq (.w4 10349254264950278 49758439746899398 211117004096886 67484534089385634) (.w4 66787727147861882 47500652582739206 307585639941213666 127583869972712982))) (.seq (.w4 51021112777843090 139263732723293078 139547239222808442 219906240704612338) (.seq (.w4 126179269475473515 303363446674363578 202313298576871402 53137144392389886) (.w4 1511 0 0 0)))))))
def a26 : List (Nat × Nat) := [(29,23928396084031025758636957455184134152),(1815,196020922259883743671301621048820583464968),(1706,279798327340365329274402643973),(959,11155954228091525797566903187783726),(917,109962102702177),(396,174245675832687358176520500618966145015839),(1562,628933993110876855395622043694),(377,5860838785367532262945624452102315200443423080013327015467445427943179851932731589451811801094269985930404433366472148002757025829478405)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 46 then (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb1d383a6874c0e941d1c39a87078a8f151a29e053109eb13aa27204c9895c12b4236c4478874108a207c3ec06f10ddc1bb433205b20ad815ac2a0053a0a70145428903c907620eb41558238038c037000c8014 else 0x287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff) else (if page < 3 then 0x28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f else (if page < 4 then 0x297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f else 0x29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf))) else (if page < 8 then (if page < 6 then 0x2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff else (if page < 7 then 0x2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f else 0x2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f)) else (if page < 9 then 0x2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf else (if page < 10 then 0x2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff else 0x2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4216832d045a04b40167f else (if page < 13 then 0x2e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c0 else 0x2e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb811701)) else (if page < 15 then 0x2f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba11741 else (if page < 16 then 0x2f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc11781 else 0x30005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c1))) else (if page < 20 then (if page < 18 then 0x308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc011801 else (if page < 19 then 0x31046204c40187e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841 else 0x31866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c429884)) else (if page < 21 then 0x32066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c4 else (if page < 22 then 0x32866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c829904 else 0x33066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca29944))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0x33866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc29984 else 0x3408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c4) else (if page < 26 then 0x3488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a05 else (if page < 27 then 0x350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a45 else 0x358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87))) else (if page < 31 then (if page < 29 then 0x360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7 else (if page < 30 then 0x36906d1cda31b4536886d0cda11b41367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d861b0b36146c24d841b07 else 0x37106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b49)) else (if page < 32 then 0x37906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b89 else (if page < 33 then 0x3810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc9 else 0x38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c09)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a else (if page < 36 then 0x39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a else 0x3a1c7434e861d0b3a147424e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf139e073bce771ced39d873a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc)) else (if page < 38 then 0x3a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f else (if page < 39 then 0x3b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d50 else 0x3ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced21da33b447684ed01d9f3b3c7670ecd9d9a3b2e7658eca9d943b267648ec89d90))) else (if page < 43 then (if page < 41 then 0x3c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd5 else (if page < 42 then 0x3ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e15 else 0x3d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e55)) else (if page < 44 then 0x3da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e95 else (if page < 45 then 0x3e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed5 else 0x3ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f15)))))) else (if page < 69 then (if page < 57 then (if page < 51 then (if page < 48 then (if page < 47 then 0x3f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f55 else 0x3fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f95) else (if page < 49 then 0x402a8051009a01240228041007a00e401a802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd5 else (if page < 50 then 0x40aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016 else 0x412a8251049a09241228241047a08e411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba056))) else (if page < 54 then (if page < 52 then 0x41aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096 else (if page < 53 then 0x422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d6 else 0x42ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909a2133426484c5098212f425c84b5096212b425484a50942126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116)) else (if page < 55 then 0x432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca158 else (if page < 56 then 0x43ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198 else 0x442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d8)))) else (if page < 63 then (if page < 60 then (if page < 58 then 0x44ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a22444468889110a220443e887910ea21c4436886910ca218 else (if page < 59 then 0x452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca258 else 0x45b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298)) else (if page < 61 then 0x46308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d9 else (if page < 62 then 0x46b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d2319 else 0x47308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad2359))) else (if page < 66 then (if page < 64 then 0x47b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd2399 else (if page < 65 then 0x4834906520c2417482c905520a241248229041207a40e481a9031205a40a48129021203a4054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d9 else 0x48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a442488090fd21f243d487890ed21d2439487090d921aa434486690c9218a430485e90b9216a42c485690a9214a428484e9099212242348449085210241f483c907520e241b)) else (if page < 67 then 0x493e927924ea49c4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246648ca9191231a46248c2918122fa45e else (if page < 68 then 0x49c4938527024df49bc937526da4da49b2936126ba4d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0 else 0x4a449485290251f4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e3))))) else (if page < 80 then (if page < 74 then (if page < 71 then (if page < 70 then 0x4ac8958d2b125614ac0957d2af255d4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7494e529c25374a6c94d529a25334a6494c5298252f4a5c94b5296252b4a5494a529425274a4c94952922523 else 0x4b4c96952d225a34b4496852d0259f4b3a96712cda59a4b3296612cba5964b2a96512c9a5924b22963d2c7258d4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b32565) else (if page < 72 then 0x4bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a7 else (if page < 73 then 0x4c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f825ef4bdc97b52f625eb4bd497a52f425e7 else 0x4cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a628))) else (if page < 77 then (if page < 75 then 0x4d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a668 else (if page < 76 then 0x4dce9b99372a6e44dc69b89370a6e04dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a8 else 0x4e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec4dd69ba9374a6e8)) else (if page < 78 then 0x4ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a527494e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a728 else (if page < 79 then 0x4f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b52769 else 0x4fd09f9d3f327e54fc89f8d3f127e14fc09f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd4f989f2d3e527c94f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a9)))) else (if page < 86 then (if page < 83 then (if page < 81 then 0x5050a09d41328255048a08d41128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fe09fbd3f727ed4fd89fad3f527e9 else (if page < 82 then 0x50d6a1a9434a86850cea199432286350c2a18142fa85e50baa17142da85a50b2a16142ba85650aaa151429a85150a0a13d427284d5098a12d42528495090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41d28395070a0dd41b28355068a0cd41928315060a0bd417282d5058a0ad4152829 else 0x515aa2b1455a8aa5152a2a1453a8a6514aa291451a8a25142a28144fa89e513aa27144da89a5132a26144ba896512aa251449a8925122a241447a88e511aa231445a88a5112a221443a886510aa211441a8815100a1fd43f287d50f8a1e943ca87850eea1d943aa87450e6a1c9438a87050dea1b9436a86c)) else (if page < 84 then 0x51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de51baa37146da8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8ca5192a321463a8c6518aa311461a8c25182a30145fa8be517aa2f145da8ba5172a2e145ba8b6516aa2d1459a8b25162a2c1457a8ae else (if page < 85 then 0x525ca4b5496292b5254a4a54942927524ca495491a9225242a48148fa91e523aa47148da91a5232a46148ba916522aa451489a9125222a441487a90e521aa431485a90a5212a421483a906520aa411481a9025202a40147fa8fe51faa3f147da8fa51f2a3e147ba8f651eaa3d1479a8f251e2a3c1477a8ee else 0x52dea5b94b6a96c52d6a5a94b4a96852cea5994b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aea5594aaa95452a6a5494a8a950529ea5394a6a94c5296a5294a4a948528ea5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949a29335264a4c5498292f))) else (if page < 89 then (if page < 87 then 0x5368a6cd4d929b15360a6bd4d729ad5358a6ad4d529a95350a69d4d329a55348a68d4d129a15340a67d4cf299d5338a66d4cd29995330a65d4cb29935324a6454c8298f531ca6354c6298b5314a6254c3a986530aa6114c1a9825300a5fd4bf297d52f8a5ed4bd297952f0a5d94baa97452e6a5c94b8a970 else (if page < 88 then 0x53f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e853cea7994f2a9e453c6a7894f0a9df53bca7754ee29db53b4a7614eba9d653aaa7514e929d153a0a73d4e729cd5398a72d4e529c95390a71d4e329c55388a70d4e129c15380a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b5 else 0x547aa8f151daa3a5472a8e151baa36546aa8d1519aa325462a8c1517aa2e545aa8b1515aa2a5452a8a1513aa26544aa891511aa225442a88150faa1e5438a86d50d2a195430a85d50b2a145426a849508aa10541ea839506aa0c5416a829504aa08540ea8195022a035404a80550029ff53fca7f54fe29fa)) else (if page < 90 then 0x64eecbe5854ab49651ac38d8b5b1075f86ad7d7e5af2564bac60d7afb0ad61fecced982b0086624b4c180e2f2465dcbf09638aee464a2be2d57cb15c5ae0ae617002f08648ec44d7412e776032b505679af6464f6c1c5727ae80582ebf599ae2a50549aa92d524aa48548ca911521aa425482a90151faa3e else (if page < 91 then 0x61deb56989f322d5e52ad6163cabd557c0cd0d99aab35572aad8d8b82af2602cc2bd852b235605eb31d793b18a5c28af2d76dacde6068bb417ebad3958fab7b978a30b4617ac3f18a6b34a6116c4cd895323e6606be4d92bb26662ccc99d786ad73589ebbf557baf265814c90563d2f816594b7d58f4b0b1 else 0x2c3861b2b12d72a2e7e62d2c75956e2c595976ba857952bfb5e36ab698dfab7f6470cabd599afbd568aadad62631fc6650bde9571303363bac6256e4326855e2ca5562fb13c63c6ca5d76f2cd85c24bd8195eab5c)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10943 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10943)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 45, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5869) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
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
