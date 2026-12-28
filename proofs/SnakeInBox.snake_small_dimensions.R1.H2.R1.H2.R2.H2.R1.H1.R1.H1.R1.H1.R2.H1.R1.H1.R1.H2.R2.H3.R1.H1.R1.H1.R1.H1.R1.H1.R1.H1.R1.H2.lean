import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4d013104c012f04b812c04ac1270498124048c11e0468119043c10d043010b0428109042010403fc0ea03a40e703980d503480d103400cf03380cb03200c402ec0b202c40ae02b40a70254094024c0920244090022c08601e406f01b0068018c05f017805d006c01a00640180058014 else 0x7b81ed07ac1ea078c1e1076c1da07601d6072c1ca07241c707181c507101c307081c006f81b106b01aa06a01a706981a4068c1a1067c19d066c191063818d063018b0618184060417705bc16e05b016b05a8169059c1660594161056815905601450510143050013e04ec13a04e0135) else (if page < 3 then 0xab42ab0aa82a70a902a20a842a00a7829d0a5c2960a502930a3027c09e827909dc27509d027009bc26e09ac26a09a4268099c2650990263098825f097825b09682580954252094024e092824108f423c08ec23a08e423808c4230083020507fc1fe07f41fc07ec1fa07cc1f207c41f0 else 0xd7c35e0cf833d0ca43280c9c3260c943240c543140c4c3060c103030c083010c002fe0bf02fb0be82f90bd82f50bc42ec0bac2e90ba02e50b882e00b702db0b642d80b5c2d60b542d40b4c2d20b442d00b3c2cd0b302cb0b282c90b202c70b182c50b102c10ae82b60ad02b30ac42b0)) else (if page < 6 then (if page < 5 then 0x11604551150451113444c112c4471114443110844010e4420107841c106c4160ff03fb0fe83f90fe03f70fd83f40fcc3f20fc43f00fa83e80f983e10f703d90f603d60f4c3d20f2c3ca0f243c40f0c3c20f043c00ee039e0e7439c0e6c39a0e643980e503780db836a0da43680d90363 else 0x14a05231484520147c51e147451c146c518145c5161454513144850f143850d143050b14285091420507141850313b84ed13b04eb13a84e913a04e713984db12e04b712d84b512d04b312c84b012bc4ae12b44aa11f847c11ec47911e047511d047311ac46911a0464118045f117845a) else (if page < 7 then 0x17a85e917885d5173c5c8171c5c5170c5c217045c016ec5b616d45b416cc5b216c45ae16b45ab16a85a11644590163c58b161c5851610582160458015fc57e15f457c15ac56815985631588561158055f157855d154854e1534546150454014fc53e14f453c14ec53a14e453814dc52f else (if page < 8 then 0x1a186841a0c67719b8668199c66519906631988661197c65e197465c196c65a1964658195c6561954654194c652194464d1928648190463b18d863318c863118c062f18b8629189c6261868618185860e183460118005ff17f85fd17f05fb17e85f917e05f517d05f317c85ee17b45eb else 0x1de07771dd87641d7875c1d647551d4c74c1d2c7441d087401cf473b1ce07361cd47341ccc7321cc472a1ca47271c8071f1c7871d1c7071b1c587151c507131c487111c287091c207011b306ca1b106c01afc6be1af46b61ad46b41acc6b21ac46aa1aa06a71a9869f1a506921a40689)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x208c8222084820207c80920107fd1fec7fa1fe47f81fd87f31fc87f11fbc7ee1fb47ec1fac7ea1f9c7e31f6c7d81f547d21f3c7ce1f307cb1f247c81f1c7c61f147c41f0c7be1ef47bc1eec7ba1ed07b21e507931e487911e4078e1e287871e187841e0c7821e047801dfc77e1dec779 else 0x23908e323788db23648d823588d523488d123408cf23348cc232c8be22f48bc22ec8b922d88ad22b08ab22a88a922a089a224888f223888d2224888221c883220888121d487421cc87221c487021bc854214c852214484f2120847211884520d883520ac82a20a4828209c8262094824) else (if page < 12 then 0x267099b26689982658995264c987261497d25f097b25e497525c897125c096f25b896d25b096b25a8963256895725549522544950253c94e253494024f493824bc92e24b492c24ac92a247491c246c91a2464918245c91424488fb23e88f923cc8f123c08ef23b88ed23ac8ea23a48e8 else 0x28dca3628d4a3428cca3228c4a3028bca2e28b0a2b28a8a2928a0a27286ca182858a152848a112840a0f2838a0d2830a0a281c9ff27cc9ed27b09ea27989e4278c9e227849e0277c9de27749dc276c9da27649d8275c9d627549d427409b726d89b526c09ad26ac9a5268099f267899d)) else (if page < 15 then (if page < 14 then 0x3db0f313bd4e963724d6133c8c612c78a8f2a38a8d2a2ca882a1ca862a14a832a00a7f29f8a7c29e4a7829dca7429cca7229c4a7029bca6e29b0a6b29a4a68299ca64298ca622984a60297ca5c296ca50293ca4e2930a482918a452910a432908a412900a3f28f8a3d28f0a3b28e4a38 else 0x4bd92ef4b952d44b112b94ac92a74a892954a15274499125849452464905238487d20f47f91ee477d1d147151b7469d199462d17d45b9161456114f450d13b44cd126446510c43fd0f443a10de43450c843050bd42e10b442c10ac42a90a04151052414104b41190404054ff23f30fa0) else (if page < 16 then 0x51b146b51a946951a146751854605175454514d4525145450513d44d513144b5115444510d442510543250c543050b941d507141a50154024fd13f34fc93f14fc13ef4fb93ba4ed93b14ead3a44e753974e4938d4e1537b4dbd3624d513464ce53304ca93224c793144c1d3064bfd2f9 else (if page < 17 then 0x54f953454c1528549952554915225465518545d5165455514544d5125445510543d50e540d502540550053fd4fe53f54f753d14ed53ad4ea53a54e8539d4de53714da53614d653414c353094bd52ed4af52ad4a7527d49e52754945239489521d486521148051ed47551c146f51b946d else 0x593d64e5929644590d642590163558c1625588961d5871618585160f582960057e55f857dd5f557d15f357c55ef57b15e657815de57755ca57215bc56ed5b256bd5a956a15a6568559b5669598561d58355fd57855dd57355c957155b156b559555f557955a5559554554954b552153f))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x5e497915e4178f5e0977e5de57705dbd7685d8975d5d6d75a5d657535d257455ce57355cc97135c3d7095c1d7065c016fe5bf16fb5bd16e75b796db5b696d95b616d65b4d6ce5b356c05af56b85ad96b25ac56aa5a956a35a656925a296895a1568459dd66f5991661598165e5949651 else 0x62c98ae62a58a862998a46265895625188a6225887620988161dd87561c986e619d85d61718576159855614183d60f183b60dd83360b582b608181e60118005fdd7f45fc97e65f7d7db5f5d7d35f457c95f217c55f0d7c05ef57bb5ecd7af5eb97ad5ea57a85e9d7a65e957995e61796) else (if page < 21 then 0x6881a1c6869a126845a0f67fd9ea67799dd670d9b966cd9b266c19a8668d99c665597c65e997865dd966659595c6561955653194a651194364f593864dd9226485919645d9166455913644190d643190563f58f1639d8e463798dc636d8d9635d8d0633d8ce63358c763118c362f58b7 else 0x6c8db1c6c2db056c11b036bf5af96bb5aec6ba5ae76b99ae56b85adc6b6dad86af1ab46acdab06ab1aab6a95a9f6a69a976a51a936a49a8f6a39a8d6a31a896a1da846a09a8069f9a7c69e9a7969e1a7769d9a7269bda6e69b5a6a6999a656991a60694da4f6919a3768d9a3068b5a2c)) else (if page < 24 then (if page < 23 then 0x711dc457111c4370fdc3d70e5c3770d1c2f70b9c2a709dc267095c247085c207071c197055c127041c087015bfd6fe9bf96fddbf46fc9bf16fb9bc86f1dbb66e89ba16e59b916e3db8e6e29b896e1db6d6d95b606d7db5a6d61b546d49b506d31b466d0db3d6ccdb316cc1b2f6c9db24 else 0x747dd1c746dd1a7459d157449d117441d0f7439d0d7431d077415d04740dd017401cff73f9cfd73f1cfb73e9cf973e1cef73b9ced73a9ce9739dce07369cd8735dcd5734dcd1733dcc97321cc772f5cb372a5ca67269c957249c90723dc8c720dc8171fdc6e7189c60716dc5a713dc4d) else (if page < 25 then 0x76b9dad7685d9d7671d957641d8475fdd7e75f1d7a75e1d7775d9d7575bdd6d75b1d6a7595d637589d5f7571d58755dd54754dd527539d4d7531d4a750dd417501d3f74f5d3c74edd3974e1d3674d5d3474cdd3274c1d2f74b9d2d74b1d2b74a9d2974a1d277499d25748dd227485d20 else (if page < 26 then 0x79d5e6c79a9e5e7921e477919e457911e3e78f1e3a78e1e3378c9e3178b9e2c78a5e287895e247879e1b7865e177855e0d7825e047809df777d9df577d1deb77a5de8779dde67795de27785de0777ddde7771ddb7761dd5774ddcf772ddc97719dc176f1db876d9db576cddb276c5db0 else 0x7dd5f5c7d65f527d45f507d3df4e7d35f467cfdf3e7cf5f377cc9f317ca5f107c31f097c1defc7bedefa7be5ef47bcdef07bb9eeb7ba9ee87b8dee07b79eda7b51ed37b41ece7b2dec97b09ebd7ae5eb37aadea77a81e9e7a4de917a41e8f7a35e8b7a15e837a05e7d79e9e7979e1e77)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x80ba02d80ae02a80a2027809a025809201f80720178056014804e0128046010803e00e803600c802a00880160007ffdffd7fddff67fcdff17fbdfec7f99fe57f91fe27f7dfde7f6dfd87f5dfd57f49fc07eedfaf7eb9fac7ea1fa77e99fa37e85f997e55f947e4df927e41f887e09f7d else 0x871e1af8696191862a18685ee17885ca169858a161858215f8556153852e149850a13884ce12e84b6128848610f843a10284020e9837e0db834a0d0833e0cb832a0c8830e0be82e20b582ce0a6828e0958252091821a083820a08081ce072818a061818205c814e04080ea03480ca031) else (if page < 30 then 0x8b0e2c28b062b38aba2ab8a9e2a58a8e2a28a8629d8a622968a4e2918a4228f8a222868a0a28089ce27289ba26d89a6264897e25d896e25a895e255890223d88d623288c622d889e226888221f887621b885a210883e20d882220587fa1fb87d61f287c21ef87961e4878a1de87761db else 0x8e2e3898e1e3838dea3798dd63738dba3698d963648d8e3628d8235e8d7235b8d463508d3e34d8d3234b8d223458d0e3428cfe33c8cee3398ce23368cd232f8cb63248c863208c7e31e8c663138c3630b8c263028c022ff8bf22fa8bba2ea8ba62e88b962e48b762dc8b6e2d98b562d1)) else (if page < 33 then (if page < 32 then 0x9426508941e50593f64fc93ea4f093a64e893524d192f24b492ae4a7927a49d926e48d922a48591fa47a91e647891de46791924529136448911e446911644390fa43390aa41a902e409900e3f28fba3e98f723db8f563bc8ee23b68ed63aa8e9e3a28e6e39a8e663948e4638f8e3a38d else 0x9a2a6869a166849a0a6819a0267d99f26749992658995e64498f663898da63598c662d98b2629986e61998265f697d25f397ca5ef97ba5e6977e5da97665c596d659f95ee56a95a2560957655c956e5539546548951254294fe53e94f652f94ba52a94a2526948e521946a518944250b) else (if page < 34 then 0x9bb66ec9bae6ea9ba66e89b9a6e59b926e39b8a6e19b826df9b7a6dc9b6e6da9b626d79b5a6d59b526d29b466ce9b366cc9b2e6ca9b226c79b1a6c59b126c39b0a6c19b026bf9afa6bd9ae66b39aa26a49a8e6a29a866a09a7a69c9a6e6999a626959a526939a4a6919a3e68e9a3268b else (if page < 35 then 0x9e527939e4a78f9e3a78d9e3278b9e2a7889e0e7829dfe77c9de27769db676c9daa7689d9a7659d8e7629d8275a9d667549d3274b9d2a7489d0a73d9ce67379cd27339cb672c9c9671d9c667189c5a7139c3e70e9c327089c1e7069c0e6fb9be66f69bd66f49bce6f29bc66f09bbe6ee else 0xa15a7ef9fba7ed9fb27ea9fa67e89f9e7e69f967e49f867e09f7e7de9f767db9f6a7d59f527d39f4a7d09f367cb9f2a7c99f227c79f1a7c49f0a7c09efe7be9ef67bc9eee7ba9ee67b89ede7b69ed27b29eba7a99e927a29e867a09e7679c9e6e79a))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2296 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 56, refAt (2240+i.val)<10327 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2296) : refAt i<10327 := by
  by_cases he0_18 : i<1152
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
    · by_cases he9_13 : i<832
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
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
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
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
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
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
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
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5273, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2296) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5273, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120405184173253597 156715073013780434 125186569566227958 120825266320642934) (.w4 91694156880090474 54959657958443122 151365172392430658 144753113266589898)) (.seq (.w4 172475477849607006 139122797777195058 3451901856388374 4574168087986254) (.w4 25406851128033286 138697853620915618 126032776742244250 71152599236986))) (.seq (.seq (.w4 139263999067226286 141374546089287934 120404745981202350 142928731394870794) (.w4 65693485575119586 315750467196358173 150947044494348550 199782411853431318)) (.seq (.w4 91834761223414006 102389308153728050 54396716485512670 76070938269255186) (.w4 183878671830288490 126032776853653322 147422925040586146 51017423304196818)))) (.seq (.seq (.seq (.w4 70383800484826 26675472797991098 120405270243249674 141375117183487886) (.w4 139404732215266762 125612578619594006 287043176623574522 141521395164319130)) (.seq (.w4 139832283328613866 123221483520495490 322219040200790342 116323234309410302) (.w4 55242305449429554 76070938231768602 125614004544800878 139686319031389690))) (.seq (.seq (.w4 314199271121030598 13305152687935366 34695637135982594 105065034186820586) (.w4 140530657877101178 322785215686315878 321518634020834198 139686224535293918)) (.seq (.w4 18366648339437095 308285474690601775 87900326202900550 77196786719329198) (.seq (.w4 199499257522621950 321518634020833098 124908259951714558 139686224535293918) (.w4 190492616587642699 322222347346711994 92960034008534526 75930673226386658)))))) (.seq (.seq (.seq (.seq (.w4 56929982685185570 74662957855999558 124204645318200842 125612574368272234) (.w4 141515330685046750 65693490032478794 47929672554972501 125468602641351526)) (.seq (.w4 193727293878898206 60030528256017970 109991542172358194 54678174287333934) (.w4 160092760658609734 153337266809275970 107176740742171562 77760359513269118))) (.seq (.seq (.w4 140952887538421074 125614004544802730 122520743475875806 141521395164319618) (.w4 139832283281820566 301813546488799458 142922744275471838 323067167404925666)) (.seq (.w4 60590957018384203 124912129636110386 120832404449070462 142922752816516554) (.w4 287043176454365922 9826290450369946 123218684078134853 195135360251660726)))) (.seq (.seq (.seq (.w4 212378798362594 27656529473635478 48313957465785406 41307915307648354) (.w4 48872354609434534 7530905186665418 1337927412810382 105489806418447878)) (.seq (.w4 125468667148570534 314200804410983454 122520743475875718 51159542719025026) (.w4 52285529599313322 72693135425343750 196683910709579194 37090141538421662))) (.seq (.seq (.w4 181341450074656286 140952878935774666 125893916155645866 122520743475880882) (.w4 322789038194232774 139832283328613870 200062223601733506 139832283328614274)) (.seq (.w4 38220057372694071 6272226475447862 161641504386777094 125191547317718434) (.seq (.w4 60026679891004910 278873839374898738 66924148283870258 54397820291581630) (.w4 102248927154079258 94935044566092642 140389920386123938 189929473341460378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125893516725522402 122520743475880882 142922744102331350 296186307129058018) (.w4 100003393719146035 126037668837527050 56369064472150538 16115776074876494)) (.seq (.w4 102527266760491186 92257922731017182 140107917155963378 138700585213824922) (.w4 189929499125288810 321518634112978918 139686224535293918 211296506056134))) (.seq (.seq (.w4 277186312574673466 77202121058095122 124201647530774014 125893516725523734) (.w4 122520743475880882 139685824927048662 72730364450246622 77196778039347297)) (.seq (.w4 314200804422651390 232155430282039174 147845828925662134 308010008367402434) (.w4 120691851671699522 36525628227915626 287043176457244178 100699994478153114)))) (.seq (.seq (.seq (.w4 314202350588988546 141515335026806662 27662001128904163 35964954667459510) (.w4 2462908193899506 151648490144858178 197106681662086854 124205126424008062)) (.seq (.w4 189929494830321514 297177018632310258 126456501019418590 199921414213404690) (.w4 125336592538992918 139832283328614326 251963748648161154 27662525109308798))) (.seq (.seq (.w4 92541004050269762 56791049290584082 125612578615659978 126743959070903802) (.w4 124911768740367882 323064908131014194 314200804424355306 116011334918803334)) (.seq (.w4 121248870387879070 291541510425872822 16115776193897398 70375219725310) (.seq (.w4 309696689271275590 151652252350613650 154043170472659526 277184160586074978) (.w4 237498379285368330 65654337004178910 124205126424011742 189929499125288810)))))) (.seq (.seq (.seq (.seq (.w4 321518634112978918 124063835021582590 142922744225014742 323102351777014498) (.w4 203868068128169657 116320618638411298 126030491989245954 140248615922246242)) (.seq (.w4 287043176453443486 143767663060127130 145877209199873502 144614106642713442) (.w4 125611998966386690 314200804422651410 204990556793442182 316316917613399586))) (.seq (.seq (.w4 168542898441097478 189929825547915254 287043176623574522 125331052085579162) (.w4 124913731604779018 145877209260164702 144614106642713442 125611998966386690)) (.seq (.w4 139686224535293918 16122042547605495 125748952573616886 126031483939791822) (.seq (.w4 147428615893226758 122798017795658250 95634252356980726 140389920359516722) (.w4 139263977533542298 143204760412688254 297177018632310258 141515330669060062))))) (.seq (.seq (.seq (.w4 144189970092330946 57354338569364438 139686224535293918 296887168358189619) (.w4 38211072066654910 125897042973756926 122520743475880882 314200804573646314)) (.seq (.w4 5809809907584902 125442129523573522 124205766427090598 207662491364824342) (.w4 301821394419781646 54960310738554870 142920669740337714 314206301985247106))) (.seq (.seq (.w4 105350979294039942 200063603466768622 116183184241004562 91832888407428258) (.w4 125893516725521866 122520743475880882 207662572968939446 301821394419781646)) (.seq (.w4 142928778575678942 91870658409210594 121530568851523601 493644490149982) (.seq (.w4 270150262501212166 140105336028603342 139263977548746646 122520743475875706) (.w4 133926342 0 0 0))))))))
def a0 : List (Nat × Nat) := [(1227,2920862595588111852845897240158213),(1390,348489191487258155439467782144257933860869),(1386,519505849544978498066408842695202230367467601457629301117333944574737626773526153031211647052),(1353,167630950817131858377467946386311897309368584709054470),(293,337597328965900978917484467050543103803424),(1376,13915450792298743402790299495241216320347588099891215494998447196622495749),(1421,1257819925775121342530812010501),(516,191583959086116016989173828209865211622537892622213125),(1400,3359421809537114509874200256160321716217505200394654064645),(2295,5192893603970190001967974996402181),(2291,5760590602511842173033826618605580),(652,5192893603971333763152039283417093),(1021,61671967099139337380835624215719297686709178470956848860595177389454048764488422407675909)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124913731773337589 321518634112713462 139686224535293918 216506214097122) (.w4 147426365227860490 140530657877103114 142928731394871142 124064358870491874)) (.seq (.w4 77199654807118806 126736326775475710 126453447317463838 57354338569357874) (.w4 323067304848330686 142928731394870762 124064358870491874 127130996659921878))) (.seq (.seq (.w4 75935247579288410 87892230189549578 248480451828844550 126032776681163694) (.w4 142922752860032874 139685696229023998 145736862631923142 248511487406049866)) (.seq (.w4 104923656777309017 321659229762821130 43700087688339550 49750704314319306) (.w4 18376032610484294 124205126424009622 189929499125288810 287043176623574522)))) (.seq (.seq (.seq (.w4 141521395164319130 86486380014274146 126738556003487266 139832283328614274) (.w4 240451134924168087 42434004192396442 70392552030442 211177102312518)) (.seq (.w4 317302122868573274 64530094886292974 126735223039397214 139263990433386378) (.w4 297171474004905950 124064358854369246 144861644029103458 55242387010819590))) (.seq (.seq (.w4 92683218985882946 125612574368271818 139685842082399842 139832283496386526) (.w4 102530625460542359 94367301429168718 184266611592728730 197105135404648902)) (.seq (.w4 276058303660232054 144758318803128170 141516808164544710 56789331142972934) (.seq (.w4 249742218686957654 145877535615159458 125611998897180646 142923182298434290) (.w4 75122901752292318 8239136809615577 2331568093859266 125476926240261210)))))) (.seq (.seq (.seq (.seq (.w4 120402890590197350 112663905156532310 151086308742991010 145879670258208786) (.w4 143204644401254250 198373357488902070 127300251617401750 124204667032766050)) (.seq (.w4 297171474004905950 249778120327765982 121249205306334041 43426412481944466) (.w4 35958920089245346 2462908193899506 121530667626463298 151649276057294346))) (.seq (.seq (.w4 140671403971645650 125893941923614570 122520743475880882 127300251826195910) (.w4 314200804422651410 123927880970637190 70587631030307858 253962818709292122)) (.seq (.w4 66924148251495918 142639121683521190 102530380695408618 198514679219428282) (.w4 248478089565766670 127300251617397146 139263990432075210 125612578619594006)))) (.seq (.seq (.seq (.w4 122520743475875806 57494942764437378 248511487406056414 107317607015190013) (.w4 308007852409160442 54961818202609122 142643781815836326 124205208031529542)) (.seq (.w4 189929490535223146 124069907955256818 36528961104716758 139832283328613906) (.w4 139685696229023998 126452635712656907 121254801772183618 138845956893380078))) (.seq (.seq (.w4 125895479521906546 122520743475880882 248481894842305890 172478209538199058) (.w4 102528937504477110 125611998799138866 139686224535293918 25406851192495783)) (.seq (.w4 126031209064106130 39200662579520050 126456462275584826 120402890590195666) (.seq (.w4 102528937522437798 124205147899760690 143204644401254250 323072716489690610) (.w4 126735223039397202 297171474004905950 276096030650212318 115062249110970549))))))) (.seq (.seq (.seq (.seq (.seq (.w4 87470034881154274 321657267001298390 64534359723545030 74227805389822) (.w4 126034120938684794 121529177269674594 276061211377605550 140671399664096778)) (.seq (.w4 143065453100862922 142928731394870770 139685696229023998 323064659145597910) (.w4 248475697281180386 253679883371058699 26814191763792386 49611697955735106))) (.seq (.seq (.w4 198369496330472894 98166371697757026 161639820864458802 140110227823464602) (.w4 138841765068476314 125893516725523734 287043176457249714 323064659143888282)) (.seq (.w4 248475697281180386 125758556120061451 107318113866812798 94367692286660702) (.w4 140530666483158434 142928731394871142 139685696229023998 104360509375712710)))) (.seq (.seq (.seq (.w4 85186324570776290 321657271454991914 35960397707150914 13299694914831346) (.w4 320820452704456054 138841825212957194 287043176623574522 92679297595149722)) (.seq (.w4 314200804422651410 120401695749148550 61298419890326934 47922246625462230) (.w4 318421713585898974 13444267804918522 11611270150691542 48624804374585606))) (.seq (.seq (.w4 2322248033829602 140535442644729870 141234375400558494 125893920448253874) (.w4 122520743475880882 126736936553483618 123643026877515846 126033631382148542)) (.seq (.w4 323070487435748086 322787487724408798 296186311586418118 88033255580672859) (.seq (.w4 2754064320761326 492587700913578 50033691204714498 125758487211345278) (.w4 318419140795761062 125893516769038186 122520743475880882 126736936553484214)))))) (.seq (.seq (.seq (.seq (.w4 105203628517558342 248476994524351998 198514490213344222 139832283311055830) (.w4 75937712707117915 160097309043526082 297171040097472362 126032776725864414)) (.seq (.w4 139686224535293918 309833582763875767 64109785090826530 103094090972464938) (.w4 318427915417751030 77196786646062526 162485298217553406 138845115212171850))) (.seq (.seq (.w4 321518634125692786 122520743475875806 141521395164319618 314206301904244066) (.w4 239437236014747526 87895060602228130 125752792021403974 18366257379347950)) (.seq (.w4 301248879553085974 248475723203682570 125893916154990478 139832283328619442) (.w4 139685696229023998 283910282524168118 92818342872549206 104362819979645622)))) (.seq (.seq (.seq (.w4 90848774139744306 55522599256394326 60589350661588498 94929598643903502) (.w4 57498846874241186 143206190575592414 139832283328613874 322785215670718338)) (.seq (.w4 81285702905668575 21893757026109934 51439554141684282 30617320810553122) (.w4 314200804423569302 297168402883088262 70865588256055262 322642716289376482))) (.seq (.seq (.w4 66922559108227334 54959649226294974 298436973036371970 319689063963099514) (.w4 124208416380362918 125893516725522282 249320779326628786 57917322902046882)) (.seq (.w4 58058081618431470 142365132902698338 124906683519799226 142923182480756678) (.seq (.w4 49300889265185506 71878704431554 123216605258915618 104366603720134918) (.w4 54679638901461042 248511105092749834 0 0))))))))
def a1 : List (Nat × Nat) := [(2247,348489191507577719264335930222822350266373),(1409,329433378960069542121955579379960480096332),(1154,42540184507726175481794009108284841989),(2295,77380144655252597922226181),(1765,83943531776410987499760568742055975664117527086253392774524838696078342444944551053193591369299917944989626396778113707813240837)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140387807430122389 124205143604531102 321518634112978918 141656617931705798) (.w4 322783802744572554 125468667071106558 124906292707395178 139832283328619486)) (.seq (.w4 139685696229023998 52285434271342818 232714241034879570 17803556462201874) (.w4 78887216961356178 492600536666614 209912525911031814 51581867930225030))) (.seq (.seq (.w4 226661584116319666 123641644051268454 123923814668238994 322926584504977998) (.w4 199780049680147326 98871549546401842 79167425002670678 90706979891252062)) (.seq (.w4 140952887538289162 138841322702835626 125612578619594006 141515330854391290) (.w4 142219567885126990 77765070939295674 39197158003385302 125327010459880978)))) (.seq (.seq (.seq (.w4 122520743475880278 323066716356939246 139686224535293918 321237170922561762) (.w4 85787167990155526 355702767813230 51300384320847878 30617320973733410)) (.seq (.w4 77767274286359102 314200804409278722 122520743475875718 51158262948007810) (.w4 126458115840746190 142358802184080814 57917322689843130 125327010523841626))) (.seq (.seq (.w4 122520743475880278 151086111177117166 323064676354298058 106611669025492918) (.w4 145877535615159526 124906894116982758 142922752798827478 99048270315332322)) (.seq (.w4 177822016296780237 104642207415870414 139545473999113662 142922744392650234) (.seq (.w4 195171974862021346 87049987062565373 3172020296811274 43699254491546834) (.w4 637139076055498 51723198156439558 186269924984948146 5146330774313258)))))) (.seq (.seq (.seq (.seq (.w4 99018579376935174 125327010497893802 125471338523337046 57915239596363262) (.w4 140248719001979530 139263981843845014 142928731394871166 287043176454365922)) (.seq (.w4 322785215686708634 144863224577068366 116040977765569550 54396707895315606) (.w4 232008333055560046 126462449516481622 203862751056301474 34692888258743842))) (.seq (.seq (.w4 70375486981106 492652078497978 140104730427457598 124205126424268690) (.w4 139263990432075622 125894049344982906 122520743475880882 142928130098924882)) (.seq (.w4 232045196811117282 79308343079799137 246224653302961858 87195771194905382) (.w4 104644324888878302 308289353158038210 16115776119448526 220505774293394)))) (.seq (.seq (.seq (.w4 126743791304246286 58618957281037806 301818624148965522 138841322702179818) (.w4 139545473999114098 125893516725523734 139832283328619442 139685696229023998)) (.seq (.w4 119842290224795078 323067244716429262 125719765039784278 52284550420566874) (.w4 199215239927373826 140249178606996382 321518634127003542 139686224535293918))) (.seq (.seq (.w4 125719082139979206 37084901678189426 30474822534636034 292242981821416278) (.w4 295765194207727138 3449440746280382 70392481906922 14144609389315290)) (.seq (.w4 2322261186511002 9360239158034438 125471338782335590 126032776666351238) (.seq (.w4 140530666483289998 139123244353654686 142928731394871158 287043176454365922) (.w4 322785215686708634 300267093166591310 174347602642013538 39195624598479409))))))) (.seq (.seq (.seq (.seq (.seq (.w4 492841184071014 147423633710588150 2181501936534490 18375513029021554) (.w4 314200804591996410 140530614942764934 235497922094370690 125720950266333982)) (.seq (.w4 89866626652246310 123919871964813002 125612574368271818 13303551759158682) (.w4 125469590734573050 139686224535293918 149818189668718283 246789557624702498))) (.seq (.seq (.w4 143064018671837146 87472152338173926 113648645581277110 151647845736846462) (.w4 205266719950314022 87477267629279158 13309508915107786 147431416191321102)) (.seq (.w4 16115776016160418 297449766150538238 20477306703380490 2322243722215582) (.w4 303790928850518030 196684318778393098 142360305520545106 140108488548224334)))) (.seq (.seq (.seq (.w4 124205126424268690 139263990432075622 125612578663239550 314200804591996410) (.w4 122520743475875718 172307730405724034 35822451872572182 142923547367508902)) (.seq (.w4 315605495050178511 316029545629813990 315646778163269602 156009174722224657) (.w4 123362376493763226 189929030983820042 321518634112978914 139686224535293918))) (.seq (.seq (.w4 259564745518687198 142365601210632990 323066737954852298 314200804422651410) (.w4 231974910696296326 292245069113920866 13303551810276846 203867149207014774)) (.seq (.w4 35537313188873434 2322243719856134 126735223106764834 139263981843845010) (.seq (.w4 122520743475875710 492750972194246 125890244110000374 139832283328619442) (.w4 113789709400379266 98029611430512154 104360732707980822 168116090394972278)))))) (.seq (.seq (.seq (.seq (.w4 303786213113793146 143065453087228426 321518634112978918 139686224535293918) (.w4 250588257478747102 153305957587290746 123922577688826086 123782321222783422)) (.seq (.w4 16115776272539742 2462908193898894 140676570975502402 321518634125954934) (.w4 314200804409937350 159851641288331142 123078655220982073 317856869477977574))) (.seq (.seq (.w4 42151030278524398 70400958201962 51722584184913938 153334685465249190) (.w4 107175379199528378 141093633616448490 126735222937292718 122520743475878866)) (.seq (.w4 127164083933873946 125890256829092794 318842439942218674 323066690833945270) (.w4 124206629665312242 142923263901632658 1939403350156002 125330562403733837)))) (.seq (.seq (.seq (.w4 139119078392930918 142928731394871158 287043176454365922 319800154360188314) (.w4 280420998292639170 140671403983832150 250586965766246314 124206629648928254)) (.seq (.w4 139832283328614274 319795515941258666 75125502446518 104642207439331886) (.w4 125754368360120374 73396917460992534 55241124235249570 168540905755840802))) (.seq (.seq (.w4 297177018632310758 126737894391750622 249321719947399294 126032776845140950) (.w4 142922752984027086 189929507878145922 9368441586683338 202175387176209842)) (.seq (.w4 54678200089644266 75368333141543030 88034518086001538 138841825213222358) (.seq (.w4 124064461949177714 287043176442168334 172337587967692186 77202159852788654) (.w4 125618067587141118 44869663057842142 0 0))))))))
def a2 : List (Nat × Nat) := [(1323,40924900668714966212220099466893007909942248857605),(1386,596758733546267577563975254021),(2295,9445818439361687871493),(1011,77380144655237748340432901),(1780,42540204804991060047840570698424795274),(2187,47138044356297139548992644410549990138918480257029),(1107,5731640007373974694655961322435585150191779845),(1135,633898145975357241273994059781),(318,4081384862848882381409194837822100240685211653)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124206629662164217 125328853093876987 135320261306551078 135463957984382714) (.w4 136449150467903250 137012121896947498 137434355837374266 124205134999262622)) (.seq (.w4 143204545620677910 297171886065520534 139685824924819422 135041887419568094) (.w4 127300453569564415 134478778385239806 133634327684517606 132789881279024850))) (.seq (.seq (.w4 132367651646410426 131804684499619502 131241717365804702 130678750231989902) (.w4 137716977570877054 141096988017233266 132930928010005962 143063747999633374)) (.seq (.w4 136308528947340002 140108587156705178 12987134196650118 309697836027807074) (.w4 134337078815818262 129834299531398778 129271332397452902 100842342569283158)))) (.seq (.seq (.seq (.w4 113507934819125154 55243392015993878 128565364258047514 75930187878434934) (.w4 195838515139382714 161358740934823318 138278797948031310 140530610659725150)) (.seq (.w4 139545452526112682 321518634117175170 143908615319915974 144189471802331134) (.w4 127723172779593590 322789038238011514 51017693982822258 140245991815188170))) (.seq (.seq (.w4 159811792582676330 44966995619415126 126737847300333822 142359815686527954) (.w4 124206629648933854 139832283328614274 160232075536212194 183316001060623766)) (.seq (.w4 254385434786339526 91129849501911090 204002466253440546 108723422834133302) (.seq (.w4 52287861840355830 44829569541539270 321518634129360126 148833632972120318) (.w4 322789038238011518 142359815686527954 139686318848943070 144049211051414806)))))) (.seq (.seq (.seq (.seq (.w4 44864341755892158 143378642157509693 307867140678817157 195839361228408270) (.w4 143908619591814062 18792292397551614 68760075031618146 143342817770671130)) (.seq (.w4 2331624045218242 297171452279193602 139263612459753438 249321719947530366) (.w4 126032776845140950 142922752984027086 139832283328876418 149220249670325526))) (.seq (.seq (.w4 73396835775875378 319827602391894006 77202159685542758 152492476877808515) (.w4 95775410914135066 87894399164679714 309843031806640662 159808785974624322)) (.seq (.w4 172337583672725630 143063915502964594 297177018632310758 322789038191615966) (.w4 126032776845135378 189929074094706638 314200804422651338 148550717989162886)))) (.seq (.seq (.seq (.w4 76071299199864966 44864440476173850 319865668725835869 142923182364233221) (.w4 308397063434085090 229197062249718146 29626171276987886 321518634172878282)) (.seq (.w4 297171474004905950 29664688540032990 175148450685327537 3730211597387090) (.w4 351914632610130 51439554141814802 50603684834117054 95777901810746186))) (.seq (.seq (.w4 55522607802419482 55381866018967758 319830467215823682 140952887538552726) (.w4 138701109200359338 66925436813905778 39060290269153394 245518225714384402)) (.seq (.w4 153335089256271842 189929073911203066 122520743475875274 139832283328613918) (.seq (.w4 309799301682368386 280423274511401026 52284881128589762 140671403937041950) (.w4 143911690507587442 322787406105088694 44829569444416966 297172083742935982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 250586965748817886 323067248996452498 139685747678186994 296186311586418654) (.w4 11611240226129147 2322248014823434 44828727611957858 156010716512325050)) (.seq (.w4 77202159670202814 124205122131004926 189929499125157734 142928731394870770) (.w4 124064358870491874 142400192903062486 308286264998166717 308432311144489410))) (.seq (.seq (.w4 144611044295905542 70159469865405934 113928841624618974 54402102461272190) (.w4 318845541037311522 124208480819813438 125893516725523734 122520743475880882)) (.seq (.w4 77767321714363846 142923263900584586 211638265456955266 13300601060000469) (.w4 77234011161169294 52849673586282013 38214963503237502 126455302795764674)))) (.seq (.seq (.seq (.w4 20618838807218322 125893997760024486 122520743475880882 126034765297944738) (.w4 139832283328616318 200062197675822978 8655559836115918 39195431333462034)) (.seq (.w4 106471734726038238 70159684581526694 55241132886788062 124208596770691506) (.w4 143206190589742966 287043176623574522 126740565864680858 249320294180655906))) (.seq (.seq (.w4 142923263900584098 322785696885575554 97186960394980307 113365715515673386) (.w4 200062014132915354 9086980594798114 321518634126609898 297171474004905950)) (.seq (.w4 144752769642602462 303611683869495558 303678074353814246 25825593428746689) (.seq (.w4 51300392906194962 125889724164544810 142922744211252146 153337756448400098) (.w4 29907530315371743 141375117184008570 87329602388922655 55241562414583306)))))) (.seq (.seq (.seq (.seq (.w4 187958744727233358 104363799162848342 321518634111405010 124063835021582590) (.w4 126740565864680074 249321720091708906 142359781555505314 142924715600192478)) (.seq (.w4 106507357198164706 107319398057186729 172342320982203594 287043176441124118) (.w4 94937295108640154 142359781327313838 142925377025549270 303680578383979234))) (.seq (.seq (.w4 149679449392484469 189929030978970038 124914380129767398 139832283328614350) (.w4 193733662407888770 125192990380852906 70159809338350042 59465061367745898)) (.seq (.w4 54398391699965466 249321754309235470 55381896108771490 148268608333089326) (.w4 123923183308836362 227788304306347210 322786190611384970 297171551138024902)))) (.seq (.seq (.seq (.w4 169099959991082974 124210692747895222 211602660002435042 314200804591996410) (.w4 308396934584930182 186973573772017938 186273734619240034 125331438634866050)) (.seq (.w4 249326272591499238 54960753211280894 103238861301291842 107175370671195658) (.w4 227788304306342050 322786190611384970 297171551138024902 169099959991082974))) (.seq (.seq (.w4 124210692747895222 142923182296862690 89690877680886498 232860020757956486) (.w4 57634164232882766 94929808979203458 104362008215752190 124064857197973562)) (.seq (.w4 90568918232409046 93240400721413822 55945035193058842 124210100025361930) (.seq (.w4 323067167407803890 139832283328746774 154184912965242939 144470719142896190) (.w4 148553643951987726 123924037900111930 259315773755821218 241535894))))))))
def a3 : List (Nat × Nat) := [(1018,6133034360813952805857541724848037237477163054),(2272,129968307114532419996278830),(1406,72780222719888927950117825177484443653),(1011,9445818439360076455941),(1503,9445818439364103790597),(548,94904919856623562969571357),(1095,314471530654507577432972042269),(2157,9445818453658962911237),(1842,123947414439384469693470618775569386191717335987917925809161912928779670519813)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156009183268113937 126039687442797254 124906893973198718 124069946793594830) (.w4 125612574368271818 314200804591996410 122520743475875718 82968629115326338)) (.seq (.w4 4015745064177154 139123321665162634 122520743475875706 139832283328613862) (.w4 323098700928716674 54685823711383881 87478208194087434 308289353158035846))) (.seq (.seq (.w4 309974505232737230 44412236027068418 139404732215397834 125893516725523734) (.w4 150101107750413234 125336584006206474 142923487240586330 287043176454365922)) (.seq (.w4 60416320461671834 104502994912087262 127303258136842254 139686318848937958) (.w4 95776282600738742 139832283328744906 6655257086726310 245667127857054898)))) (.seq (.seq (.seq (.w4 140670845652636590 125330987675225962 125898958449215010 149678186520454066) (.w4 127019322277044478 126034962888467414 60308154918310218 125612527059273702)) (.seq (.w4 314200813012586462 296185834729312134 20339077620207567 6404455516147206) (.w4 126453447470686926 323062906680184782 125336545350455218 125468667083427178))) (.seq (.seq (.w4 142923487240587210 287043176454365922 127266219408559514 20345721934645654) (.w4 6403579342816662 321518634127655106 297171474004905950 122234771505749982)) (.seq (.w4 308290877871399631 142358716394972110 303926980578970130 125468667162201598) (.seq (.w4 120825274860504754 189929494830321098 321518634112978918 127019322277044478) (.w4 148552961018766294 142922744232611346 155765478122529506 142919531736802269)))))) (.seq (.seq (.seq (.seq (.w4 154997019352703714 54684015450195774 125472653030919598 51026898181759910) (.w4 89870745412370582 189929477636427666 141521395167071730 149678186622423166)) (.seq (.w4 125336575416535430 125893422370201854 126456883287237554 139686224535293918) (.w4 39195431597808459 87330280963515302 287043176358023018 139685824852069786))) (.seq (.seq (.w4 155061795138113502 54398503329665805 245800783013152274 77056964005138742) (.w4 177260552654363710 139263535336590882 143204760412688250 297177018632310258)) (.seq (.w4 322785305865035742 155729855672946614 139832283328613898 205691723120611202) (.w4 318004118205440478 90426604425643554 125612578663239114 314200804591996410)))) (.seq (.seq (.seq (.w4 3983336410255238 12319244074296134 125752667713774278 188098395640892798) (.w4 87475850357049846 42995442297938854 3449625402606030 70383776759818)) (.seq (.w4 6544484340540110 138841391455731886 297171465252179826 322785305865035742) (.w4 125331301196173238 139686224535293918 82263803371688266 25546489216568726))) (.seq (.seq (.w4 25688476706742698 155585295559885298 125750300920058846 121529172761579006) (.w4 297171456664080302 322785305865035742 321518634020834702 139686224535293918)) (.seq (.w4 239326549511414187 122093510000839154 321518634112713462 139686224535293918) (.seq (.w4 127299693464165011 139404732378063822 287043176623574522 314200804409281946) (.w4 125434737979363206 25412915620809162 323062906691061162 86912702765271534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141239323367769634 297171040097472434 149678186598047710 26672204435886410) (.w4 321518634112717742 139691807818452918 80330188821434334 51021224610833317)) (.seq (.w4 178952464530211902 121529172806795642 54678200296873022 26672204406393362) (.w4 189929490521330606 321518634112978918 127019322277044478 149678186615743446))) (.seq (.seq (.w4 139832283328613866 89549637696163714 55242146464336402 125195700488048118) (.w4 121527386000657902 177268137278898450 125614004532220234 287043176623574522)) (.seq (.w4 139691807818452378 141515811883913182 298574588007059787 321093775839659442) (.w4 98167080416906734 76359817841022042 54396991402216286 60448437074200106)))) (.seq (.seq (.seq (.w4 318000201138505414 303785577336476594 143204760412687818 297177018632310258) (.w4 148834212639481822 139686525008416894 70865592729538526 39196994904039719)) (.seq (.w4 88035128072413674 15696076265556418 142928731394867726 287043176454365922) (.w4 243511519319494042 305471914672587982 87893248096801030 321518634113373274))) (.seq (.seq (.w4 297171474004905950 183350025824051166 323072703601381641 1337008575554170) (.w4 36384877761602246 44406416612466942 125893542374346258 139832283328619442)) (.seq (.w4 51308612688908162 122380448174505990 125476544050696459 15697824158917242) (.seq (.w4 318846017824165386 67063511377315962 55241132825970186 317998203979105974) (.w4 189929477636428722 125893516725522402 122520743475880882 148693689923997622)))))) (.seq (.seq (.seq (.seq (.w4 142923182319275538 70865004156625634 318563188631118118 66788466157492546) (.w4 64392222087120402 143064018629364454 287043176454365922 295657957432036762)) (.seq (.w4 139261065724891553 142928731394871166 318598752149644002 318563189965003653) (.w4 144052307722048642 113789332448284666 245520970155893146 122090177165598930))) (.seq (.seq (.w4 143065453100862922 141521356511317490 297168317049671846 57635680235102174) (.w4 126031775997560798 127020335636613262 125472038684533718 139686224535293918)) (.seq (.w4 66787061683101907 68478020167995386 126461964183471906 189929030961012946) (.seq (.w4 141515807429430770 57636539252805798 155728193511432930 109144407073530067) (.w4 30190946591376906 214277556934609402 323066587584728586 309984117362196482))))) (.seq (.seq (.seq (.w4 8514787738059786 138837573348556814 287043176442168410 139691807818452378) (.w4 30227642966937566 41447566133891445 210904629101135126 127165346630933394)) (.seq (.w4 297454348853510386 38352234783113230 12737230193624102 313211321137045974) (.w4 44411699267306586 77056139371417078 70870437174644094 126735218658053474))) (.seq (.seq (.w4 139967974235771038 139545465408786322 287043176623574522 139691807818452378) (.w4 155765482579890142 35678055147053597 17663102397120530 140246262209516058)) (.seq (.w4 13300257567084446 314200804591996410 93349116075118470 92258940564868102) (.seq (.w4 120410608678542562 210895893067402786 211593735379858 147427954365759490) (.w4 4976945204754 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2293,1153054008710946821),(2227,10515513420654094196741),(2295,19037909180508883124229),(1101,510089633903871551632988037125),(2154,4995715405685802405686169543530299137531813893),(2121,477892310852740490861136322565),(1090,17631493474666977853693315163646444587616596885514),(111,477898053693150565110270271493),(2263,309519770608118589914609958917),(1106,9445602240191026585605),(1158,135518570645649264821934303642832040552378708694011454425331974970598948047149415059517860116611823878149)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 18507385620861465 141375117183487886 125614004544671178 314200804591996410) (.w4 122520743475875718 318669834915614594 145878931725191238 54537505639303722)) (.seq (.w4 60448419894070110 149397407532517050 70863084309385182 20196497745550511) (.w4 51300384316260362 81285698607058438 297169936297822710 322785305865035742))) (.seq (.seq (.w4 139832283328614274 13863416854186126 51298820972020426 253402527449678678) (.w4 66361400164291346 141231837126135802 125614004531171250 287043176623574522)) (.seq (.w4 120545384772210074 126032772382787174 139832283328614938 60871289734631298) (.w4 54678200051369834 89441433450777094 189929031084740114 77055937535610354)))) (.seq (.seq (.seq (.w4 322785305902779902 139686224535293918 299981980098531867 86492264126284366) (.w4 142928731394870674 287043176454365922 317963811028012442 89722917155964450)) (.seq (.w4 142921271160015298 168364529471655322 146301204137314942 56369785824809006) (.w4 64107689279558790 91552598859649142 54256026253985874 74979655843647454))) (.seq (.seq (.w4 305619395270352081 44407361534627362 287043176442168330 202451441899605402) (.w4 13301979770324838 122097079152348670 189929074093265226 163048209338666858)) (.seq (.w4 142928770050623898 314198201608376194 298296990436265862 162201911773043938) (.seq (.w4 153477115176358598 55944996371764858 18507385662932490 163048209446014462) (.w4 124202592328681882 143065453101125482 127025395210718706 314200804422656982)))))) (.seq (.seq (.seq (.seq (.w4 163083290660900742 122380959475894773 25548353413777814 34693347923796442) (.w4 155585295559885530 18507385876059102 141375117183487886 189929490534829514)) (.seq (.w4 287043176441122786 122099621774036378 125894659170173686 142922748453528498) (.w4 303258365918913250 318281714793911785 147432318299476282 34693347852091974))) (.seq (.seq (.w4 16255182053244942 140530657777615318 189929473341460402 321518634112978914) (.w4 127019322277044478 125470153141199830 139686224535293918 150521550697046871)) (.seq (.w4 299423634354671814 122514721876019730 87892337518643146 277748214331775579) (.w4 122799426540341930 34693347942539730 20057168707390898 305334716241748318)))) (.seq (.seq (.seq (.w4 141375095708256662 189929477649927626 321518634112978914 70161376981491966) (.w4 126033103083473038 139832283328613870 55523710768222082 303080730293111282)) (.seq (.w4 9641095742033398 305333866085160662 237363341325438302 87900274809048438) (.w4 303222764876531318 139263535153088458 143065453101518714 122520743475875314))) (.seq (.seq (.w4 26674506725264922 321518634147843562 139686224535293918 55248773750366635) (.w4 90004383404197394 127299409829628194 121249999929148230 25412271515438590)) (.seq (.w4 20338923103920578 774066947294614 6825963898208258 9077725052338350) (.seq (.w4 163048204952871338 124205147899760014 321518634112978918 127019322277044478) (.w4 314200804422656982 305056019133599622 90426604425643554 142922752816516554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 303258365918913250 237778733320446941 265257642024051114 7811164682519413) (.w4 214282096751087730 316598135073079714 125893963387307214 5700132531282866)) (.seq (.w4 493541178410390 124624242120917398 634394724213670 140108458311745946) (.w4 139832283328613914 13440874667771330 297170906907610986 14751290793992158))) (.seq (.seq (.w4 321093028586659185 71444681789534 14566757394612246 140107869784572314) (.w4 138841765083811738 127019322277044478 126456479511684054 139686224535293918)) (.seq (.w4 82687128081899746 200481683888999966 297171460956946546 125189717595332574) (.w4 139686224535293918 82824589687291999 4855458663965134 71147299458580574)))) (.seq (.seq (.seq (.w4 90002682625198046 111121500563642982 138701083429510514 287043176623574522) (.w4 77063625500331418 163048239405140398 139686224535293918 304630791696649682)) (.seq (.w4 140530657795048874 125300846668877670 267475356975305434 148272546962672734) (.w4 54538364561202006 90426604425643554 189929031145032190 155729769751187430))) (.seq (.seq (.w4 163048239368964238 139686224535293918 231836234716483026 299709743600568170) (.w4 125750704726416558 18933016968759818 303782145648953846 70980972514666)) (.seq (.w4 265224476209127890 125893516769037770 122520743475880882 77058527556472346) (.seq (.w4 163048239405140398 139686224535293918 66787014479355251 90426604425643554) (.w4 123217429910198882 49476724068257258 189929550666465734 163048239401864690)))))) (.seq (.seq (.seq (.seq (.w4 321518634036299918 322785305869493030 139832283328614274 246227969104321351) (.w4 54678200051501174 253435383734667794 27655056094600697 71146625035076670)) (.seq (.w4 197387074162460638 51021838806096930 316596476920792026 140112263642154190) (.w4 138700585213693846 125893516725523734 122520743475880882 87191626718055962))) (.seq (.seq (.w4 126032772330491402 139686224535293918 124631001305551386 120832992850551250) (.w4 151788931064990206 55240660411945174 254386877870969634 74244155742818642)) (.seq (.w4 189929030857852994 287043176441122790 155735881490959770 126456479511677070) (.seq (.w4 139832283328614938 38210405269606274 85783323939504386 139263474986459854) (.w4 139832283328614266 139685696229023998 38211072212247247 313215778322615650))))) (.seq (.seq (.seq (.w4 138701083429503962 313250731886972778 57634039686042913 39341051278886878) (.w4 89864620870406406 51445360988064266 147427078192562186 70868925617868306)) (.seq (.w4 43286439281495530 138700585213693838 119984505011244918 313211282783142342) (.w4 303785607651336446 126462200340611598 125899533959631386 139832283328619442))) (.seq (.seq (.w4 305194484716113794 111121556483804378 321094248328922634 309977077703576070) (.w4 39196745570388474 124204701236003850 155729864300367722 297176765112067038)) (.seq (.w4 18516250519740382 163048239579726242 321518634296610330 142923182463585826) (.seq (.w4 203127337699713762 113513273496374170 278207389347416730 87473028420931813) (.w4 54679273826225558 34973276641631970 5775 0))))))))
def a5 : List (Nat × Nat) := [(2264,9209189527841287729208564670103691),(1835,329427729112231237760485211679764608327814),(614,7121294479100841172997),(1686,191584050184651986210652937547421340841684284306669598),(1158,9445602240189683949573),(1800,5006864425298155992293124728220568910539399302),(104,633883637721539963491797164037),(2227,58337644507902079710519301),(635,3488883969482484672130462645460997),(2225,155351211080576889507799045),(1352,90060105587452435477163522967540482193),(2164,77378373551639392231350277),(1852,633887566914988722265425960965),(1976,6043850439987270134733955166003885165430063228),(1443,9028347043985723243023805472871972010533669965875032024439065259264180271)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 260719944726417501 138700585213693838 80227958592790 122520743475880646) (.w4 313493204152820154 322785305902779914 304630178642464250 139832283328614274)) (.seq (.w4 153334844472073459 90003193727748534 54677581609631754 140107917275762782) (.w4 189929473341460378 122520743475875314 139685842291199514 87507800727556062))) (.seq (.seq (.w4 91975481535042321 55241124287816158 90708066765571602 1339753059650058) (.w4 155023453708944622 260718037653196306 80228125314594 14707632604259014)) (.seq (.w4 189929477636432590 297177018632310258 322785305865035742 142923895262220618) (.w4 313532202568852194 52566811275104673 121250025700265470 258472912308346434)))) (.seq (.seq (.seq (.w4 149819684322873366 124204632595828786 143204760365764470 163048239587200506) (.w4 322785305784813514 102390261814862078 57776202949921130 125612960789237878)) (.seq (.w4 142928486581343510 258503844621918946 44411948549350237 142928731394867726) (.w4 36384903625122530 126032686638473763 148274831808340514 143065453087229454))) (.seq (.seq (.w4 122520743475875314 155729692625407514 313496584426688010 139686224535293918) (.w4 306461393624145075 127298615442082902 126040280205950978 89723857602552250)) (.seq (.w4 90426634547563002 297171074521040402 322785305865035742 87329752710712658) (.seq (.w4 163048239579729390 139686224535293918 323066613506806091 70161376797854198) (.w4 126462200443767218 139832283328614938 122797957600575490 139686245846683978)))))) (.seq (.seq (.seq (.seq (.w4 95494806527774606 90432973862144794 124205585994025462 70161471336682774) (.w4 126462200443767218 139832283328614938 48489920144576386 127301793459143234)) (.seq (.w4 313496485570480510 141375100024589834 322785306050366970 139832283328614274) (.w4 86346332982059234 141374537376538958 314200804591996410 122520743475875718))) (.seq (.seq (.w4 312938602804252546 19355697508983590 142928731394870810 296186307129058018) (.w4 22307838960640807 121668166573293914 155023977684337962 320961400685396002)) (.seq (.w4 288310294873443706 140952879049020414 5563389379940274 17522777251446970) (.w4 138841812230543010 321096382990585758 20478831695955386 19360675612262414)))) (.seq (.seq (.seq (.w4 147432180880575994 140108458311746522 287043176358412686 142923182298172826) (.w4 27980614699524834 12315271224950901 11050416153890162 11473960308114290)) (.seq (.w4 14993191828131182 139123240060391310 321518634125954938 127160025421254042) (.w4 139686224535293918 90989527561642210 114212296553596854 126459292851705038))) (.seq (.seq (.w4 155168353061374994 45811283086215470 3593060249830898 24840366415872138) (.w4 13018752407110526 299985759625347082 316592864872301966 43136892847194510)) (.seq (.w4 16114534759204158 44403770647576582 203861999275147298 140671356727002098) (.seq (.w4 321102138249251274 2322170737659998 36807098909786170 51584565253050214) (.w4 19360675612262414 321518634296610330 314200804444409310 122520743475875718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141661478665949058 69455911326258814 218216866746142186 310683277729664522) (.w4 189929494829928338 297177018632310258 6544462973837278 212440096374798)) (.seq (.w4 34696289972191302 139259807006785538 138706065590652382 88175740994391962) (.w4 139832283328613870 199215161551589250 11471052531508034 182888823673651694))) (.seq (.seq (.w4 35820381698327674 313212635398082030 31459087237844346 17522171674166350) (.w4 140245991815185406 124626793428619114 296885746765996966 34696290152680994)) (.seq (.w4 14007655862177638 775497187656474 2462912503677014 139259807006785538) (.w4 125890274174766962 287043176358421426 163048192161418650 139686224535293918)))) (.seq (.seq (.seq (.w4 200485350796534742 175148150022675102 139123240060391306 493734412488570) (.w4 125890274174771446 139832283328619442 12561167930167170 163471392463454858)) (.seq (.w4 139123295894835082 21287188415188862 21041386277116082 141094054430835010) (.w4 297168329925398450 42011293493297254 19360675612262414 314200804591996410))) (.seq (.seq (.w4 22064318723985286 204001748993379481 122514515597794294 175011582948442711) (.w4 30892520910030322 313074372090595254 125332813024135922 139967158243754738)) (.seq (.w4 31459087236796306 13018572046795854 124626793300033546 127297683181740366) (.seq (.w4 88035076403045158 147432318102212094 140108458311746522 14997602743813562) (.w4 775497187656474 2462912503677014 139259807006785538 125890274174766962)))))) (.seq (.seq (.seq (.seq (.w4 287043176358421426 163048192161418650 139686224535293918 185144865728734166) (.w4 54678191516492254 189929030928370190 299983530833939954 296885746737022350)) (.seq (.w4 34696290152680994 14007655862177638 47218743776710078 211598009106454) (.w4 2040764448178246 19360675465334646 297168330095660538 124908397237444574))) (.seq (.seq (.w4 139832283328614938 125153576705789826 121958180071343134 297171474004905950) (.w4 124345833831079902 125750245225439559 53559760535881858 13018572052959102)) (.seq (.w4 50041331835535370 88175882679812678 71427590923174 139123257111281730) (.w4 140108458311746582 303790928848946618 125899533959627302 142923895260783538)))) (.seq (.seq (.seq (.w4 287043176454365922 296184808185335194 80011175707313651 96619642453955046) (.w4 91129192371914994 113930482295309858 143063507452629242 43136892847197682)) (.seq (.w4 127156413071557950 316592864956712434 14003455253479882 125753938860121078) (.w4 321095266268547202 51584565154484318 493206173589838 13022063900434678))) (.seq (.seq (.w4 70723081404426 303786118487015490 36812665174950438 287043176475987422) (.w4 139691807818452378 88176303797243870 139123240060391294 70583669784420578)) (.seq (.w4 27374049244941802 76635400037272962 141375108697229822 50041331963072378) (.seq (.w4 88175882679812678 71427590923174 139123257111281730 140108458311746582) (.w4 303790928848946618 74547750 0 0))))))))
def a6 : List (Nat × Nat) := [(2184,3793120115653470429320705621491717),(1158,1153027617210654725),(2131,114859316927037816330657797),(2249,6085460765899076594682136048574469),(198,85410363547322495226036924664791572485),(626,1153027615196831749),(80,275397149019329600949707712797197687141259111471128581),(149,42540427931312506110452415131144282272),(223,9445602223693385654277),(643,2022256983130660869),(2129,931024003951992741930409549829),(380,1153027615600041989),(568,22498702044735109639333338893743992649729231690492322087313413)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125899533915852313 297172182498223026 126455397212823518 139832283328611198) (.w4 154885455328808834 141375108576250166 139832283328614274 123219135136172343)) (.seq (.w4 300126050732934674 123075279314558190 139404302593103426 168959132200403082) (.w4 108723946870743678 127301372541342010 45250875648058150 43136892884288790))) (.seq (.seq (.w4 16114534759204158 12600916505198598 90003962530041726 88032933319739702) (.w4 140105228504474534 20478831695955386 126033184910147598 140526461580018034)) (.seq (.w4 2322170716162506 303786114319843386 36812665174950438 287043176475987422) (.w4 139691807818452378 138701062116806622 39196641427955938 120262316397366766)))) (.seq (.seq (.seq (.w4 139832283328614282 139685696229023998 305054156199592259 109847278306790554) (.w4 22873696833834038 45810398321115494 125752263860096442 90002583799796026)) (.seq (.w4 53554494899428342 88175882679814670 316592864879250878 13022716950159694) (.w4 34692282697319626 774066934186382 50033751215898630 2604268487509162))) (.seq (.seq (.w4 492652078497878 36812124168323130 127020559076622886 122520743475880918) (.w4 124205147899105166 139545469704015718 321518634112980246 139686224535293918)) (.seq (.w4 113648984964964578 123219019172088886 297171898952388010 142922800057487218) (.seq (.w4 42014403159335650 82090117153095694 120122931865258526 123500146363799206) (.w4 88879054710706714 147988787009883646 127300835682223342 163476254396322094)))))) (.seq (.seq (.seq (.seq (.w4 16115883418390622 211129867895770 2322243722608642 140530666483159914) (.w4 124063976605290342 296885746753142922 126603182745649698 139832283328619478)) (.seq (.w4 57500877498584962 27095851444407786 295910084951346622 915019277475842) (.w4 14144609565216078 34833587077578754 126738607516225694 36803972320666482))) (.seq (.seq (.w4 4856476323095334 140113229891698790 138700585213824922 19214522010637590) (.w4 322785293165465082 139686224535293918 180781827761610978 92788128931056186)) (.seq (.w4 244364980784143810 126462209033704866 252835724870748350 318843599684570602) (.seq (.w4 95355551928230558 93381219826862918 55242245221713418 113930482295311510) (.w4 127300376171189926 189929030959432910 125893516725522402 142928770050237362))))) (.seq (.seq (.seq (.w4 123501408917070562 16397208067278567 27097298878012094 321518634126609898) (.w4 139686224535293918 177127644733281335 54396896874007134 204002466252654114)) (.seq (.w4 275495444040686611 154320341812577810 258046946107655690 57636371743843174) (.w4 181765551311521762 67064336021396278 275530984753663970 231592064852102197))) (.seq (.seq (.w4 189511319687598022 275495319325837878 104505258303229878 120543417631579154) (.w4 124485626404082742 125612574368271818 314200804593176078 142113447830687622)) (.seq (.w4 142078379583283881 125890269711894246 142928770050237362 59360298599129826) (.seq (.w4 271837042289085589 64532792099806294 316170592331964606 288304445035449866) (.w4 140390685048380306 189929490521329566 125890269713993202 127306908842795954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 139832283328614274 55242313047843042 204001804828217598 13413035854603070) (.w4 121246108778042030 33712089766368330 351845868831122 34974324598439942)) (.seq (.w4 140108668779955166 138701087724867474 120542245169074026 126603182745649922) (.w4 139686224535293918 163471314124251362 140530666392454446 91974455008986415))) (.seq (.seq (.w4 113930482241047070 109145313178489334 62108821029982174 62175052823595654) (.w4 153342910306263633 19214526261960338 125890510227311634 142928770050237362)) (.seq (.w4 122797721475293922 194887107018792679 76212483306096733 110414110962124895) (.w4 109144222225992386 58197659593281774 126034249852717190 168260160916103894)))) (.seq (.seq (.seq (.w4 143204760351474434 321518634013887986 108723508953681422 139832283328613918) (.w4 109675725727928194 109144870817043506 126737572439590418 125329742242715302)) (.seq (.w4 123780517513336310 125612574368271818 142922800029044178 62175048366236386) (.w4 95493849923523061 181906152245234526 231586885156802754 196860360868827102))) (.seq (.seq (.w4 161781129549386513 109847278306790554 59293457082551350 59360303056489094) (.w4 196859892821857753 14144609401379729 34691797322366978 147427086782366690)) (.seq (.w4 138701083429506578 139832283328614274 248337335063976851 124485626370397658) (.seq (.w4 125752779280682442 142922799983042814 62175048366236386 297169103176797729) (.w4 125899344979101334 126321746424308658 139832283328613918 42291702518747010)))))) (.seq (.seq (.seq (.seq (.w4 248336793902055890 126603182745649698 139832283328619478 120409976384098178) (.w4 147431124105238818 34692282906383846 97179590057198066 70375282248342)) (.seq (.w4 2322243771237898 204004325974019222 294219297991886110 4856476323092742) (.w4 109713932406947942 109149711259081142 152492386586789526 52707175202627838))) (.seq (.seq (.w4 19220328739046906 124205122129039246 139263990432075622 125614004545458042) (.w4 23714398083812858 23295904782028294 126597191171378718 139832283328619478)) (.seq (.w4 309697341325283202 140530657765032926 260541902166757222 109989257216464358) (.seq (.w4 91129192355531130 204002474842721430 126456458028976882 291538512459664758) (.w4 211598046991270 124205126311151082 125895479522168694 124492159075689394))))) (.seq (.seq (.seq (.w4 142923182298172318 32337755942101730 204006941594555441 55242928160836674) (.w4 255371464813905426 108720695565814410 127018729437465502 139832283328614274)) (.seq (.w4 148412223466668951 181906191060766894 74101081585554918 55241128566000282) (.w4 108158428480734730 255371464814300150 94930582092451806 122798721088981150))) (.seq (.seq (.w4 34693644295279362 49472356040640026 144610954140258354 153335084938759614) (.w4 260580074773613598 124205122128910774 125612578663239526 321518634021358450)) (.seq (.w4 94931097655905806 314200804409673886 145847175643991942 108023815763069846) (.seq (.w4 110128753284025182 77619621916773430 29204620309465795 105626699911074054) (.w4 142923182309051810 105380976254984930 0 0))))))))
def a7 : List (Nat × Nat) := [(2293,140750441308165),(1615,76438439352113869780137106080575668369),(2215,5999526618173806217762536766262314130732048460),(1293,36556934247027246510458159915505811461),(1796,1569464773213362167527763858825531358373055340640465944652),(1833,2698708710706400031269202673028126655451897994),(1957,751386006366197508235041566434768622600337),(1009,1569464773669891834742541016501969753116448071632633987077),(1195,3894539594032121446888345029550085),(331,85737802173696711431374607803476213800),(1956,2854842515468065410215584742504609144095826098),(1977,191585055379575102330130633185515697324878489400352773),(1384,31904048049613173113476658792629641245),(535,748663581277337945984961795030562001502254),(1813,83912710162207242901417008463023980690),(1398,1569466270613211528871871291046361161980690957356709855352),(2249,633882126416723017817540468741),(378,2341935031372619781),(229,2854839792543278669269839423922265094768951301),(1851,46040156410270637638820670074620791997630377164805),(688,10243250750408769259416673280344209),(748,72846599107762491002200069)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150243258291790537 91695698668882866 54959657854110718 143204846230637406) (.w4 119981855187078670 125611165514402442 144611559723831262 59360303056489366)) (.seq (.w4 80996887770370553 79589830714525982 151792989965192206 149819692911235286) (.w4 297139868193983114 144894391967490814 143065453087232174 142928731394867974))) (.seq (.seq (.w4 168713327051219682 201224030469300937 189929765336978105 139832283328613874) (.w4 148832124254654338 144892064064934010 74101081631168086 102388187165035162)) (.seq (.w4 107736216015668746 59328644660399118 77619682155633802 143065453087230602) (.w4 322785292983013350 142922757074128390 260614906947248866 126033751857107205)))) (.seq (.seq (.seq (.w4 73115554076231926 126603182745654342 125752822149484038 139686224535293918) (.w4 182646613284687994 104923643999883525 126603182745652142 314200804422651418)) (.seq (.w4 321659374779731846 143065633496828042 35683174676500454 138841812247052294) (.w4 2322170738839454 125890265419948642 142928770050237362 257096469738365666))) (.seq (.seq (.w4 126457312702697549 79590208717786214 143204687318028578 139267344785149426) (.w4 27238199522692990 142922783047355898 62597260831302370 153336850181724597)) (.seq (.w4 182609238458049102 125891927530211358 126321746424308658 142922757096409970) (.seq (.w4 148411944355963618 92396069213016198 142922752816517410 62597260831302370) (.w4 54678423427944469 124205152202852394 125890514543252758 142928770050237362)))))) (.seq (.seq (.seq (.seq (.w4 73574784923017954 257064794338301301 54961285698359370 151086253044599866) (.w4 127018729437597666 211598173998526 125890514427774442 142928770050237362)) (.seq (.w4 146758278867788514 126457312702697549 146723253383662694 148269372872657790) (.w4 91271175430410290 124205126388745742 125612578619594006 43708050368299970))) (.seq (.seq (.w4 139545469806382454 211598173998526 125890514427774442 142928770050237362) (.w4 91307708455789282 150240148692997381 91693765858367062 127018729389229586)) (.seq (.w4 211598173998526 125890514427774442 142928770050237362 91307708455789282) (.w4 170231554998604849 143064018542464054 99298542500613175 297168703549546746)))) (.seq (.seq (.seq (.w4 7111896996192858 140113148563235050 138841765083549586 33847535605186662) (.w4 249035417565462542 16119937957302134 127297889343176710 2322170721665354)) (.seq (.w4 309692922583122290 126603182745649694 139832283328619478 126004285148303234) (.w4 35820012232054238 56368725009827354 64670630685246582 315185361333980566))) (.seq (.seq (.w4 4152870500244550 144892068478916870 54537505550962806 43144477746595346) (.w4 3025858147845118 149537449284010050 91272833332351194 180077316580247594)) (.seq (.w4 16115776193895334 33848519194772470 53269154375073930 260579271491133686) (.seq (.w4 103091196033827590 126175039108353562 23292786732371446 125186126909604514) (.w4 140530666483289998 124205143604531102 139404732215660394 125612574368272254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 322785293165465082 139686224535293918 295201329403822203 54398163907054122) (.w4 108582260114524702 77618428020331238 73539149563497098 34693124743434334)) (.seq (.w4 24840168842395662 121668295292945086 138700585213693838 124345447281921522) (.w4 27238199522692598 322785293165465082 139686224535293918 74106484632093359))) (.seq (.seq (.w4 108580640945801210 77618428020329466 501641559083658 123779357739909702) (.w4 125612578618020862 126603182745649926 127019420889981910 139832283328614274)) (.seq (.w4 255375781210522287 73115373667159038 124906722174502450 121527377410854398) (.w4 321518634113630894 125752092209647118 314200804422651418 91129783959129990)))) (.seq (.seq (.seq (.w4 151933727282236430 92398703190247471 91554188043683870 54538617947490362) (.w4 54679295268031326 255371464814300150 94929138918819478 124204542195600862)) (.seq (.w4 125612578619594006 322785293165465082 314200804409674610 271097398477000582) (.w4 54678200089643854 255370348122147842 97886012558903982 95493493392872798))) (.seq (.seq (.w4 107878585557648930 270149432561733602 107597011889103098 53269145853957902) (.w4 94648896781618654 49050792257593598 273247329101088238 125752091931510422)) (.seq (.w4 189929473341460374 27236503013625330 322785293165465082 139686224535293918) (.seq (.w4 104927851728838882 102390974598155366 101545205308130850 143203381643774782) (.w4 71286250357294743 63091148824057206 148412223473780954 182469192503596066)))))) (.seq (.seq (.seq (.seq (.w4 109848416498813998 101685225594226446 54959649259062826 95774788058680230) (.w4 144893940897614486 297170537499002518 124202424808706286 321518625539298582)) (.seq (.w4 124345241312103950 139685833594048006 59360303056490462 12737101492326953) (.w4 774058333635786 168955799312728466 140671408272773918 139545465408786278))) (.seq (.seq (.w4 321518634113892882 139686224535293918 16682302605074658 140530666363622354) (.w4 139686215782305638 66750203368115570 120549473545292958 78744525543770362)) (.seq (.w4 29066150490347578 125893920449699862 314200804410205106 153935362492796806) (.seq (.w4 120543697015215677 63406767685798567 95914266961184530 77337150431365038) (.w4 241016223837921814 126035577028674342 14151107753742614 212620213551282))))) (.seq (.seq (.seq (.w4 14570983743493074 140952887462925386 139123244340154286 120264017191179542) (.w4 22451484238614042 180077393795943938 18655317264630534 322785292870025902)) (.seq (.w4 314200804409806710 139551031687188358 178666620553240802 13021548563337694) (.w4 5559330516829386 70392366829806 3025935470100494 53418937301532738))) (.seq (.seq (.w4 126743177203749750 143906961707043466 127019828945031066 18655317264499462) (.w4 139551031674343286 23155167293541894 139832283328613902 306988997206413186)) (.seq (.w4 92542253811566178 43703686739333826 214436984717714 182748073324777710) (.seq (.w4 139267344801533854 126171843475476350 18653212733014674 126603182745649926) (.w4 139686224535293918 153940666734023542 74142540904204345 0))))))))
def a8 : List (Nat × Nat) := [(1429,18595471084708603551928),(565,495504301442032486903345089717945204211717),(444,49512427135821749078527864674697489138738857771013),(648,23386802953162017277105939676928206634415193989125),(30,77378189259853884010471429),(523,42540184500305789243987018925281968168),(1926,23386869881268710834481796630563971857255213703264),(171,239479834270829430758162288370037404234776738286272517),(103,3568380589892919066724033696379690214190481413),(1268,10547137753960151740099472805666821),(681,737772385094122138699967956493414889103506),(421,3040710632912194324413719151019087580118667727418633224197),(1245,239479834192722373729220768811989599857848974397669381),(1093,1826668042130826808778538982377592087423173334115994019564602964312069),(526,45400749452105975206063140219599530378334663606277)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 52144869444751597 322785293042912714 139686224535293918 229054022685460539) (.w4 178527022295875762 95494807586935882 175290352175744530 24137048357018534)) (.seq (.w4 139263535167770534 4296859405979518 126603182745649926 139832283328619478) (.w4 79595571976310658 95354229089568266 315184601046390582 276482543277645590))) (.seq (.seq (.w4 43840885161267294 633325172360390 50174428574711822 144333284413736334) (.w4 140108441117462522 141093633616842646 189929473341460398 125890514528309218)) (.seq (.w4 126597251327927218 139832283328619478 168537593128652674 108020392513575854) (.w4 55242597447173658 228210288083307170 172196094568503054 102669808201307070)))) (.seq (.seq (.seq (.w4 54959649259064318 124203751992658594 125612578616315766 322785293165465082) (.w4 314200804422651418 111959245814861702 152492768861292734 172199917117574666)) (.seq (.w4 139545469591425586 126603182745649926 139686224535293918 319830282489992147) (.w4 105485460034360798 181346413849053322 123784400045672538 157170791404474738))) (.seq (.seq (.w4 282391920309641469 162768168903709618 29352796607156594 153338795882253806) (.w4 126032622064567686 82123122728440786 76071204569417262 54960770245002942)) (.seq (.w4 145877535659854686 126315772123877350 127157937853239318 126603182745649926) (.seq (.w4 124205096361731030 189929507878146018 250446138119719975 54680326096224798) (.w4 249460490254223942 125610555788953646 322785293165465082 139832283328613878)))))) (.seq (.seq (.seq (.seq (.w4 149538205049622402 84797805078682575 126035847679643070 109427977918159822) (.w4 126315772136853366 74102709399917430 27236584549060086 322785293165465082)) (.seq (.w4 143063447351922654 109464377756951266 152491652163770709 27236580365112274) (.w4 127157938083663354 314200804593176078 125296998378180486 19079428108650086))) (.seq (.seq (.w4 126458596986129902 296044139429172042 81419972142368134 54396707894659178) (.w4 105206416029060090 178529350189123722 109427844732095042 189929030913167382)) (.seq (.w4 27236580321726434 127157938083663354 125752800879250958 139686224535293918) (.w4 75894953081639798 105485674725967378 146860434676714990 124205126410769090)))) (.seq (.seq (.seq (.w4 125612574368272234 314200804591996410 121249080822271878 16959959444201698) (.w4 47922341100060706 203859349287018162 14144119727921518 3027339957437430)) (.seq (.w4 306033683461242946 19078989955277410 297171018739293254 94367374396165650) (.w4 125754295296265638 23433519925759490 24140359805239942 140671408266743698))) (.seq (.seq (.w4 138841842393616294 27236580208741722 322785293165465082 139686224535293918) (.w4 258606812116714159 125469938387978514 122372133109046482 172197894135288046)) (.seq (.w4 189929030893503130 125890239557471730 126321746424308658 139686224535293918) (.seq (.w4 124907478187678903 125611998750772082 314200804422651418 175328302545833862) (.w4 91129737842201093 149818425859180066 110448363365011622 88321688196157701))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52148493526470038 78746474202366726 64954188722274962 127164242913071990) (.w4 126319787915281210 189929031098635338 144753083086474738 121390642955227338)) (.seq (.w4 126596748909412870 142928731394876374 258644582110274274 54679926672920625) (.w4 80863292830452062 125749652485114046 124204688288977782 322785292983013350))) (.seq (.seq (.w4 151367783808176290 139832283328613898 104925038524338050 109847286896729170) (.w4 103098484662144058 94646667461987830 52989294424301822 121248724351917238)) (.seq (.w4 185569978456411658 124204537899848638 125614004545458038 125890514528305274) (.w4 142928770050237362 144752769658725090 110271117680935598 76919177224326202)))) (.seq (.seq (.seq (.w4 22451510012742514 127025433866076806 139832283328614274 63123196728476287) (.w4 183170569249033758 92684082252289534 154038699351149462 107737899628955934)) (.seq (.w4 54538192708896526 54396725108868634 116323092614284818 259593808515239130) (.w4 105483432687241694 143206190575586774 120270034425023986 144753083200638490))) (.seq (.seq (.w4 151367783809224898 314200804409938070 249000487523782534 139545469591814558) (.w4 52153051405681414 139832283328613902 198095527845269378 54396725140327422)) (.seq (.w4 81419134586652186 14150278710495506 123782321135357334 180081216432051274) (.seq (.w4 139263981828509598 27236537388437374 52147085878300154 314200804593176078) (.w4 201932150306574214 51025897388967329 141234375400296342 303472724661047558)))))) (.seq (.seq (.seq (.seq (.w4 61293326049150574 276480258571182846 71509097776470 31880852984372054) (.w4 23436642437366302 139968781618318878 140952883243454350 125614004531171242)) (.seq (.w4 321518634021358938 126738727642140838 76916900757835926 22452308773113334) (.w4 139685833518031830 175327993461280734 103094022094001749 22737443166814750))) (.seq (.seq (.w4 14570167761309190 258605820043003338 125611998691132078 322785293165465082) (.w4 142923182298169466 201149793022714594 172441754840664770 143204184943041486)) (.seq (.w4 139832283328613874 304067171714568066 125891833029922282 139832283328619442) (.seq (.w4 108299448519200642 141519436822422350 14149273801661390 161357095915160286) (.w4 15133036207866966 48070289777034578 71509097776342 140108441120742230))))) (.seq (.seq (.seq (.w4 140952887538552726 139545469703753642 104641992941178362 143064078673318150) (.w4 125752792077108886 189929030961139226 314200804410986018 250486583789162374)) (.seq (.w4 50735866837406669 110699472813229470 141234375294649802 29212840803766118) (.w4 314200804410462470 171454994728423302 171779774827663358 60871358264185954))) (.seq (.seq (.w4 125469156695148042 227222721564182374 98588369447623810 4296318262775298) (.w4 121952763864220414 289005435372899850 5418885106568670 204421208278639214)) (.seq (.w4 29204379648722346 140249586562048794 189929477649927626 19219937962954226) (.seq (.w4 322785293165465082 139686224535293918 126282156484660690 306459761478926982) (.w4 183600349424716818 55524072441056494 253199906 0))))))))
def a9 : List (Nat × Nat) := [(421,77598877150038823377912970904541085808),(353,71453834414968502281835548567485431854),(784,152634817655061577110716578),(2075,53172994234675820046386816555914960928),(786,792339658268020858548755210272),(103,435611279603180286032627716793732453105669),(1749,18964396892455233511486),(1245,239479834270783147371635774135968210228465594909589509),(171,435611280901405547183152228058185272131589),(732,42540346784344441926636514038624043153),(1779,8282958438944019837105074521816139376821786191385289818879857211203715077),(360,628931573008518675809482047493),(1267,77380624540799646860435461),(1931,1028358823998248800021967253647455261637794099925586914254464365703628022622986297)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 256777594309379957 143204184714184658 122233899629219314 57635010131201538) (.w4 321518634021228010 314200804593176078 101515210409447302 99298645559150098)) (.seq (.w4 161187957016430386 102670933462687274 55243284788354134 275495800438852626) (.w4 297171946277112454 271843424552682998 124205109243872870 19219937964397846))) (.seq (.seq (.w4 98587433196653970 321518634021228010 139686319032569358 206364059413717730) (.w4 297171035853752250 126735231398776990 124913967697826898 189929490535222730)) (.seq (.w4 2327612711833074 19211154908450314 322785293165465082 139686224535293918) (.w4 83392607701605171 53833727944364350 244961314504777886 27092789111361026)))) (.seq (.seq (.seq (.w4 178394037307772810 126453773632209022 125890269611761686 142928770050237362) (.w4 252874345087705826 170788406116158277 98308028449884138 297171087169228254)) (.seq (.w4 53695073476875114 155166858378413562 252840393529171238 20056112414526986) (.w4 303786182911787462 126603182745649698 139832283328619478 289045060696739714))) (.seq (.seq (.w4 170788406116158277 108719840901662698 94789698557905294 246614981083341538) (.w4 55523853399954782 109145021133424146 126314071358900686 126171869148286438)) (.seq (.w4 262547423175318546 143065453087236698 321518634013893050 139686319032569358) (.seq (.w4 314199335505300566 5844429591121798 95355521822689250 113365715515673414) (.w4 86064751658339482 38496438434339518 140245523479724490 139404732201766834)))))) (.seq (.seq (.seq (.seq (.w4 321518634129233174 124491579267289054 297170099414305878 246612940973875938) (.w4 212130826751370 19219938124174502 322785293165465082 139686224535293918)) (.seq (.w4 67205266794650467 86204720482028686 125473125308501482 53841647915831922) (.w4 139263470715214690 125890269879799678 142928770050237362 124486571335557858))) (.seq (.seq (.w4 313255284422284238 141233928605074133 142928731394871218 25583301393851106) (.w4 240878750520122877 297168411492163826 53833122271661490 36662130749146106)) (.seq (.w4 296887357331807926 122099329714299518 139263990433514198 321518634013893050) (.w4 314200804593176078 5283099800440274 25685126361317706 35542437106877438)))) (.seq (.seq (.seq (.w4 139826987630137234 34696289899187618 140530615082221570 39802563721629570) (.w4 314339699313286801 46517620556631058 774513640149606 312508711734808810)) (.seq (.w4 124064380503392290 122793993479586338 71427590915310 140108458311753750) (.w4 126171963734691218 322785292903056126 314200804591996410 142048848301330310))) (.seq (.seq (.w4 297170099388882410 101549955607896750 113507565400819578 138840850275437742) (.w4 147426317968679354 138705614489584602 125330463690002330 111113069660275458)) (.seq (.w4 126594584128458250 178394578460419030 314200804583607774 33820405496090502) (.seq (.w4 165719395456976186 271842681591629302 44408121465053626 289004434517463134) (.w4 126456909058084710 322785292903056110 312511404975918586 139686224535293918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46937389064560175 165755215594849190 83248743653248501 271838180501818910) (.w4 147423874132287930 138705614489584602 26955079588712346 125899533959234666)) (.seq (.w4 139832283328619442 208934019790245762 71010410226719894 36386033348054510) (.w4 189929030958649442 19219937964396514 34696289972196302 122234784407424870))) (.seq (.seq (.w4 138838337768459786 140253726861492374 125336270471628390 321518634033021698) (.w4 314200804593176078 257448555051028358 1339787247552378 14991993657953454)) (.seq (.w4 124909024441732542 125330124348924594 122231313968205322 34696289899185258) (.w4 140112989373137394 125890269726052250 142928770050237362 124486571335557858)))) (.seq (.seq (.seq (.w4 102108528068236238 98594468340893558 142501943635709394 114073762377045134) (.w4 66640895151507830 111116046088341366 166708327845562558 41730093396329610)) (.seq (.w4 53691358280483882 98309016370749694 139966883318009262 111116046084280214) (.w4 155168735402331658 19219937873699490 140249144400479034 321518634112713474))) (.seq (.seq (.w4 314200804593176078 296186358668529542 142498697836925179 54397644330961242) (.w4 152914766569605662 27101486447921342 141375087024868842 143065453100862922)) (.seq (.w4 125890269879799282 28643933727433650 126456024191012334 322785293135184674) (.seq (.w4 139686224535293918 311949377209734094 122233139384225258 126456870404165522) (.w4 139686224535293918 4295502257885139 32724947230330250 124205147912737998)))))) (.seq (.seq (.seq (.seq (.w4 125614004545326966 126461904274787854 139686224535293918 114073848314502255) (.w4 126177276583282466 27092789024067050 123357613331913838 218219696988554234)) (.seq (.w4 40040904211374250 5559330525086658 211177102835850 53278586124173326) (.w4 44407344174407926 140671399676546466 139123244353654218 124626879373840250))) (.seq (.seq (.w4 28643933727429582 28222215187402222 19219938116567866 322785293165465082) (.w4 139686224535293918 45392974744691295 174870141207381098 147423586351906890)) (.seq (.w4 138701083429511774 126456024280796626 29063152619033550 125890269879803926) (.seq (.w4 142928770050237362 123782883893781218 48211134643741279 120260190360503338) (.w4 124913589912017938 36663226079182970 311950297408537506 139967256862986926))))) (.seq (.seq (.seq (.w4 141093633616580494 111116046084411314 28222215235767818 19219938116567866) (.w4 322785293165465082 139686224535293918 45995421143467294 36662117896360029)) (.seq (.w4 45952003392609074 140530657878024798 126456024280797030 29063152619033550) (.w4 125890269879803926 142928770050237362 309591552894903010 180074735219188413))) (.seq (.seq (.w4 212164956983390 124911996355543042 124064328806371214 126603182745649698) (.w4 139832283328619478 244998229904265090 55246321167831817 144048008407360302)) (.seq (.w4 39766198167602790 124202794354281810 121389869837128982 178388625621978606) (.seq (.w4 289005319274696658 321518634013893050 314200804593176078 5247916516118406) (.w4 228165038 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1943,2843689418781689397205964082485492685940605068),(1796,2854839792710669497241068917886402720029941765),(1752,348491518001319293906313977468443324547077),(181,94907539546491856202620933),(1177,261356964660901651457679811570747572617248),(2053,77380587025813647930023941),(1012,76471531477831002643218437),(2199,77380587025813651084140549),(1267,77380587214965935213764613),(1740,4235547)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 289714779354366405 178388591183992162 289005319274701406 19219937976717202) (.w4 322785293165465082 139686224535293918 168261161384452119 37930194113463234)) (.seq (.w4 774071268476078 16537151120015378 174734433098072530 125327560179524026) (.w4 142922783047355898 289747567036801762 113088222026207513 68611194219203738))) (.seq (.seq (.w4 4294621738239898 124486141885484490 314200804409411190 311139124100796294) (.w4 294493922596163101 68618001762684406 54961139663571058 171774805559674378)) (.seq (.w4 110839776582111158 125612574368271818 126032197091790350 139686224535293918) (.w4 195558254685425034 102671539044554194 113365732695803402 277748888676535450)))) (.seq (.seq (.seq (.w4 317015047543261422 321098526095384150 122797219058222586 168819352595795422) (.w4 273102722001866846 6686218274407362 211267326117290 16114444564758542)) (.seq (.w4 140104657151787470 124205147899105170 143065453100863334 303785654745632742) (.w4 27100786341118498 126603182745652714 322785228711333310 139832283328613870))) (.seq (.seq (.w4 42291788412981122 241013359181103514 125893920450088850 139832283328619442) (.w4 14469815800106882 40888756680593709 166739849693037714 54397146019602605)) (.seq (.w4 5738538122021406 302799027797167605 108724410714621466 113088222112975950) (.seq (.w4 69740512983580834 140530653471771994 125612574368271818 320671799702785490) (.w4 289008278597730382 19219938123910622 322785293165465082 139686224535293918)))))) (.seq (.seq (.seq (.seq (.w4 102672767452225239 246784863067244658 110839776582111514 143061785074797714) (.w4 109813813060636646 109145270217149662 125752826463065182 125186719616401526)) (.seq (.w4 322785292995858290 139686224535293918 123220757374012810 80431601408609362) (.w4 294221518519213782 4574589292973534 3449625429869626 351927516471542))) (.seq (.seq (.w4 492583357448198 6122289055203510 126312336038633042 139972874909453718) (.w4 124205147898843022 125614004545326950 289008278498779578 125471270037163454)) (.seq (.w4 139269239015411062 126597195469229950 142928731394876374 195594187327087330) (.w4 139686190164545029 11615110131945438 277747887946375571 189929030956163474)))) (.seq (.seq (.seq (.w4 320671924438502898 289008278597730382 19219938123910622 322785293165465082) (.w4 139686224535293918 126320874431880919 125195657442035950 320674179225558742)) (.seq (.w4 317015927888612782 42152035260764398 6271062424101110 194851157902164542) (.w4 70375187087378 33566923944039570 140107891429016502 303786101436911510))) (.seq (.seq (.w4 123787440841228834 121249175297400874 139545469864189774 322785292982747906) (.w4 314200804591996410 195598963330584454 21463847958549361 294212945733420026)) (.seq (.w4 140530657949455498 139123240061177770 122802729406893946 154005715276596234) (.seq (.w4 185142259831211546 5705999419116686 125195223694249042 120408276420857222) (.w4 179092214474673630 152495290188370234 2744782878867598 51017955862453758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 1618835471139838 639265112916066 185280905567469582 33426177865614278) (.w4 140389924751475618 138700585214480286 125612574368272234 289008278498779578)) (.seq (.w4 125471270037163454 139269239015411062 126597195469229950 142928731394876374) (.w4 296186307129058018 185280910039225783 62281115676148666 319265701449894362))) (.seq (.seq (.w4 58203290231578794 146862461901277970 38069630343908830 211542448210018) (.w4 6262833264263190 5989677644841154 98305185296482714 140249182968160510)) (.seq (.w4 139404719330365342 126034219738669498 311108823093288982 125327560291585910) (.w4 321518634296610318 139686224535293918 93107363263127778 148690825092866250)))) (.seq (.seq (.seq (.w4 244395426774715202 99716872127317966 140253950316024163 314200804422651766) (.w4 58199728788311942 152492068750565606 311101860883538174 125614004531170722)) (.seq (.w4 126603182745649698 289711897472339454 142922748688797138 311139665266811618) (.w4 38499947346467517 34834171193139454 140249182923330222 303786101436125078))) (.seq (.seq (.w4 125327560277557794 142922783047355898 296186307129058018 16119598787498671) (.w4 317968522752885138 55241124271039134 101545205351646738 125188931568601910)) (.seq (.w4 246644791277196426 127161313773161974 52707827961762030 124205122128908170) (.seq (.w4 125614004545064806 289711897320563130 11751719981878738 94789698476900718) (.w4 240872217812209118 27097101431546582 139264003456830954 125890269727887210)))))) (.seq (.seq (.seq (.seq (.w4 142928770050237362 297171474004905858 123640113724629218 73819155614205490) (.w4 279998918974702930 127159990884696742 86068690042031246 121952888496525626)) (.seq (.w4 32729805016343262 139972501084374294 141375112888913806 289711897320563130) (.w4 37507565114166738 53272951173743962 311109793863368710 289008257031279278))) (.seq (.seq (.w4 140671356726087550 126603182745649698 139832283328619478 152772773814177666) (.w4 113928682667051898 278310726194497074 86064811686562958 121952888691166638)) (.seq (.w4 273243085663179066 36384031909020578 321096348566619226 51300440266966294) (.w4 212130617164962 311109793756814014 27100807813862062 141375100003093994)))) (.seq (.seq (.seq (.w4 124064354574995306 321518634013893050 126034220021386766 139832283328618518) (.w4 113647464535658370 61299012405102442 123079733214514690 120546020445720458)) (.seq (.w4 120264451142257394 199219001140546954 46937230155255902 70383776891866) (.w4 139964044221284930 138701083429638030 38676895742758786 76774002994645021))) (.seq (.seq (.w4 125751198652106754 22729832417791494 192044139147102066 121950212772923806) (.w4 125890269712420786 289008278596821938 126595013692427618 57636264369660886)) (.seq (.w4 70442783101625058 55804249193685642 125750803473041542 39201057767755246) (.seq (.w4 41169595909345390 36383284471078018 42155376885175838 34692407243244854) (.w4 70375187087378 33426177865614278 140530662188191626 2253913264050))))))))
def a11 : List (Nat × Nat) := [(2053,9445872439674517446661),(2058,58034195284162781062725637),(102,6085007626346889518198112175480837),(1184,275402449371263101596909725344676232781577423411216408),(40,692855112498227180241526902352160551452702),(2148,10425609181210274146227589134614533),(11,53339735847257325267250321686050086917),(630,2854801676432688134916278972661739086261518366),(2105,299474405757317680523034038737059579150341),(1195,76471642342974371140321285),(1711,86069804901819939765103753783377231882),(2210,9445872462214640574469),(446,3836072566490335802927228691376167131539775493),(274,3836076665332616615548636138843969610492354565),(524,21942995077729905753782920097583203159609203101885118424581873526989113774837439109871884907978031109)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125890269879797809 289008278596821938 53835858221534562 139686319032569358) (.w4 139832283249184082 154707938148419538 40888121007998274 36383284471071890)) (.seq (.w4 41873901908465182 34692407243244854 70375187087370 37366947802317870) (.w4 70441365662663754 140530662188191626 19219937976586162 120545457974349306))) (.seq (.seq (.w4 126595013715626738 57636264369660886 73861491169895138 316589690953076225) (.w4 311110068634848650 139832283328613862 28086106777161602 36381897054298450)) (.seq (.w4 5000680000394818 34692965777474734 70375187218530 32722486128608198) (.w4 140108441119302438 138701087724867474 139404732215660394 125890269879799678)))) (.seq (.seq (.seq (.w4 120550478607623090 126595013715632778 139832283328619478 166704552742588290) (.w4 47218460420150814 34693077257618514 70388072251406 15974205307421134)) (.seq (.w4 140530662188191626 125890269879799654 142922782798062514 38953362787607266) (.w4 34693231996375133 70392396977694 33848519184286890 2040708615700566))) (.seq (.seq (.w4 73820624702342166 120261371525795262 140108441052848466 139123240060391314) (.w4 125890269879799670 142928770050237362 124486571335557858 251401498955943266)) (.seq (.w4 149680617523190686 155172201513916139 20196617710541502 139263981844500382) (.seq (.w4 126040232792231806 98590289362489310 139832283249051610 125470513935720751) (.w4 126594240532910318 139832283328619478 274898375961153410 314487575067434590)))))) (.seq (.seq (.seq (.seq (.w4 94227607562291262 309419706942164486 298856062996252082 19219937963738734) (.w4 322785293165465082 126737117157723646 300131762807052010 139685747678186994)) (.seq (.w4 314205936832024542 58620992082513798 240876066079705718 53277581100909158) (.w4 139263990432075678 125890269879799678 126040271447598002 206395394382962710))) (.seq (.seq (.w4 311109377303971802 139685747678186994 316487694281674718 91693572662562989) (.w4 92682617638028818 57500921520001070 70726886559911862 125617702661857534)) (.seq (.w4 139832283325599710 228039573931103510 98591058128872210 170788821841315430) (.w4 55243314712478362 314485792789432734 125612578663239114 314199451507953630)))) (.seq (.seq (.seq (.w4 319517631347232646 94227577714871058 21610555416707878 53278564905844742) (.w4 140676777099857374 139545469704015722 321518634013893050 289008278781496846)) (.seq (.w4 70726886586125042 125617702661857534 142923182295553302 301645280355492578) (.w4 256779376748988034 20484655536735014 276623233477181446 124914002332157418))) (.seq (.seq (.w4 140676776979401350 139263990432075698 19219937980649342 322785293165465082) (.w4 98590289501556222 297169365075562002 189929074083570002 314200804422651338)) (.seq (.w4 123784480712396678 16119177785837982 53269154375074374 321518634127663350) (.seq (.w4 124491579267289054 192075754575563506 282395759991136969 60871770571082822) (.w4 101826684580333098 124907413629768438 124064414628386130 126040232792228386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70726886559916054 124206629648933514 53695232400100746 142928770050237218) (.w4 297171469547545314 94795044705509714 233949238491554530 61294494064643422)) (.seq (.w4 240876946635295134 215519330501346 296887357509533710 127159694680591838) (.w4 140676776895120270 139263981844500398 125890269879799678 289014282963067826))) (.seq (.seq (.w4 300131762807052010 139686318848942730 124206629662171874 126321647527437091) (.w4 28080906467478670 262551279963933086 33847857947545914 492587926487622)) (.seq (.w4 124913581198484042 139123244356145054 303786234579193718 126603182745649698) (.w4 289008278596821974 70726886586125042 125617702661857534 142923182295553302)))) (.seq (.seq (.seq (.w4 319589309047055074 123076426117875017 170788023758949918 55244199475741262) (.w4 314485792789432734 141093633783564934 322785292999397298 297169365075561202)) (.seq (.w4 142922752972890450 189929507878145922 115027465450098122 116466269715109322) (.w4 55524063833819702 101826684579808802 152492949295010558 262547393042124182))) (.seq (.seq (.w4 298856062996251554 143063318461089390 125890269879799782 126040271447598002) (.w4 70726886559916054 142922752962666750 316452033052479362 311109969786245046)) (.seq (.w4 32695403237548770 496461743719926 298859868582516050 70730245430117986) (.seq (.w4 321518634013893050 314200804593176078 297176700817575814 53696090524983634) (.w4 33848519320470434 303786144385269898 126603182745649698 139686224535293918)))))) (.seq (.seq (.seq (.seq (.w4 176138513721107323 61996910261635918 57493031548683810 120546024743702454) (.w4 101093822536288226 67064520774194222 302663731912967906 94795818824049386)) (.seq (.w4 147426330950043618 319544482375868662 297176864012837670 124205122128912722) (.w4 143204760412688230 125890269879799282 126040271447598002 120545921664491542))) (.seq (.seq (.w4 139832283485244146 206401124017807699 306711829872183942 102675761091643458) (.w4 149959244954928674 125753599717220546 47789343080521294 155307595939644918)) (.seq (.w4 16120088337915906 33848519193461138 492587655037066 316452054626928106) (.seq (.w4 140952887538159498 139123240045186986 125612578663239546 126034219738669498) (.w4 311103226746314774 126171963734691218 322785293145539326 142922740097682938))))) (.seq (.seq (.seq (.w4 316593242940580578 113338525376651518 313918418861624542 123788235580443734) (.w4 211537891762178 298858025881372138 140676188729443938 189929486239993290)) (.seq (.w4 126034219738669498 122240002753634326 126602529817955850 142928731394876374) (.w4 296186307129058018 123782080849552167 84943872513607194 313915399435782502))) (.seq (.seq (.w4 53278461569207382 124205126409723498 124482894996245958 98590289501556222) (.w4 64529781350927762 300123499341881994 321518634296610318 139686224535293918)) (.seq (.w4 115900780233203938 111121827086403942 170649136582200786 305474586331253374) (.seq (.w4 125614004531175018 120545457692811706 57495032940792562 26392138384475946) (.w4 7798704775506 0 0 0))))))))
def a12 : List (Nat × Nat) := [(276,50016097871095251368216410088492171269),(1466,348491185471307944221833904425743240282208),(2234,189339183926204319840753987361943651169565136114499660),(1943,344403144039936313555203016634888465358853),(2123,2854824816132099249721079183008145487336398944),(2132,9445872439674517553157),(2248,23386847570992780690295728153946427429191850655820),(2249,77380587192447937077313541),(382,633901769985493682849709826053),(1946,348491518001440634700216620454251368374330),(1815,105324997969298817399948941579134656920174729681371107219156082693)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 321518634296613981 289008278531016302 139686224535293918 111536892771212383) (.w4 85221250102532862 55522616402971798 56507843236791818 255513293220546114)) (.seq (.w4 74240994400077422 189929477636425314 289008278596816370 122240002753629538) (.w4 26955079482805770 125899533959242066 139832283328619442 88456080945680258))) (.seq (.seq (.w4 161787065152637146 126736154895125670 168112615718979378 144610958535233874) (.w4 125612578663239114 126034219738669498 311103226746314774 126171963734691218)) (.seq (.w4 322785293145539326 314200804591996410 53835858259808134 55242941126578679) (.w4 124486678816428370 126737340511323995 148271361495605774 55241124235645710)))) (.seq (.seq (.seq (.w4 111399324924185750 53837026422491202 143065453087231414 124482894996246002) (.w4 98590289501556222 26392138208584330 125899533959242066 139832283328619442)) (.seq (.w4 144757866631106434 113084841882360614 16123240772470618 308848424913011090) (.w4 140676776961443306 19219937976979306 98595430425628114 300123499341876626))) (.seq (.seq (.w4 321518634296610318 316591138468597266 125617702432481534 142923182295553302) (.w4 316492465827947234 308851018901955289 57915527421429290 57493233485159554)) (.seq (.w4 61297474866324258 53841158414206938 26389101670632962 120544667680443794) (.seq (.w4 124209653306303114 125614004545064810 321518634013893050 314200804593176078) (.w4 312199754463383430 289008317422052006 126603182745649698 139832283328619478)))))) (.seq (.seq (.seq (.seq (.w4 14144526944538498 124906146849816582 321518634125299614 139686224535293918) (.w4 231167227272208610 77343176448217894 124204581122279022 127018471723175910)) (.seq (.w4 314200804422656022 300161582830915462 244815899913819961 300126561590512190) (.w4 125614004531169746 139690777026300546 122094038490877918 168960814975780926))) (.seq (.seq (.w4 34691797322105234 33395431512802270 122376823369303470 52148700623872338) (.w4 121388349529723142 138701087724867470 125890514539712362 142928770050237362)) (.seq (.w4 303786131500245730 121949769401077134 168820112738550690 289004619183621046) (.w4 126603182745649926 139832283328619478 168859072453480322 70023276421913117)))) (.seq (.seq (.seq (.w4 122372133152557842 32730908641788026 322785293042912714 289008308822411906) (.w4 139832283328614274 149819507208724922 92678460118341430 142924135877641746)) (.seq (.w4 170965182657400806 125750605950686465 16820709266491750 35820385951747522) (.w4 319271846415896070 57355742808968678 124908298452012382 166150073425663154))) (.seq (.seq (.w4 36952650962108558 634205609590962 33993757762453518 155169456821961666) (.w4 124205147899110110 139404732215660394 125893516769038206 127025433866085298)) (.seq (.w4 314200804422656022 303785547531227014 4263686089805198 49052869840440714) (.seq (.w4 37647284577836542 138701087724733482 314200804591996410 296185723013369734) (.w4 270147105872839727 4574112253149194 125893916155121558 139832283328619442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37972976354791298 139122827647058033 314200804422651770 33848380809121670) (.w4 125476531129352206 126595546241764830 139686224535293918 104928242845721018)) (.seq (.w4 144894486408924054 95493356068610354 101403029006255626 143204760330373966) (.w4 151507258728292659 95355556249798154 319268865794313610 186409739030825790))) (.seq (.seq (.w4 127157469777429558 139967179722917346 125890514543251342 35962746982310834) (.w4 168814619462801058 122094064097365906 126031969436374394 125618059147549486)) (.seq (.w4 297170095143458070 142923182449036826 12285722941924066 271133316201775790) (.w4 127161060478751922 124911511119136226 53269635458073154 12878504569144514)))) (.seq (.seq (.seq (.w4 492604831891586 6825963606443426 270149309024895162 123220075688951974) (.w4 140389916093126450 141375117183881118 139263990432075210 27238500185083770)) (.seq (.w4 322785293165465082 289008308822411906 120545926118969310 34696289870881210) (.w4 140530614970286082 208969024724733826 57352672049699961 276591189887618386))) (.seq (.seq (.w4 179093949567272306 492587657789898 124913581198482178 313778076548274402) (.w4 147428895048934018 140109321471067098 139123240045186970 289008308722536310)) (.seq (.w4 126603182745649926 139832283328619478 303785547531227010 213851500479156927) (.seq (.w4 49050715094325954 179093949357165918 33847797608685054 53269154375073978) (.w4 138701087724740854 139545473999114090 142928731394867974 120545921661608674)))))) (.seq (.seq (.seq (.seq (.w4 97003514914480570 92537928743979726 122799838922476654 33425155664187486) (.w4 49056139638019450 180077376706645438 6263310257165282 140530666483289998)) (.seq (.w4 125614004544671178 120545535072469766 303790688377573302 321518634285469194) (.w4 314200804593176078 213894836816777094 99291966720117445 209070733819054662))) (.seq (.seq (.w4 299002697575239570 94649751404482034 142923182449036826 116431464324866786) (.w4 97042026627533654 115654834353801990 125751881477721573 107737899735655114)) (.seq (.w4 151788909666829834 104362111239000278 193447352283500530 123217168129660258) (.seq (.w4 143206190575587218 120545535072472562 50740183147810270 121958519212941334) (.w4 34837027460547506 127160596499861350 212130752431586 321518634021361598))))) (.seq (.seq (.seq (.w4 142928770050236858 49086461949190882 109707047648304393 314337904046444006) (.w4 151086313082785270 124206741395804354 322785292983014678 289008308822411906)) (.seq (.w4 314200804410985866 208892966222237574 79027447729686338 6403566476529978) (.w4 49052346899172798 33288915023629730 212130614678602 141375095708260286))) (.seq (.seq (.w4 27236958291562342 6548105104269566 289005980830601142 125899168886890938) (.w4 142928770050237362 168854064539575010 121252804543582533 268458419340118850)) (.seq (.w4 57775782019670370 29066146195375926 310822602218079022 189929477636425122) (.seq (.w4 125890514526998498 127024652152284082 124906271397453846 142928770050228410) (.w4 168854068996935554 6157451994268045 0 0))))))))
def a13 : List (Nat × Nat) := [(470,348491185471335187062947582298972004434058),(2053,140745206800389),(2210,3448366194111630331322305249394693),(1739,348486532727015592619114609080604798722053),(1214,191584050508061797567744685248268863427058902244614256),(262,9445579726039837777925),(269,5699676524939429901582082119016453),(1592,348489357762531329753287263296854674202720),(46,37783174906854480910884869),(821,348491517859468720747150079276757783101530),(1199,5192641043648924010712988853182469),(43,2449693)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 155585471623664321 311244814753926574 168818463634165230 139263981828509598) (.seq (.w4 289008308722536314 297177018632307462 6548105274920290 314200804593176078) (.w4 168858840543072134 249922242368966993 103515714883619717 74383183694203458))) (.seq (.seq (.w4 33393391224687534 29353209036998062 144613539716466122 60450039162930858) (.w4 148555482083428302 143208007528026234 126603182745649926 249887057882194902)) (.seq (.w4 127018471722518678 139686318848942102 124206629662171874 125469616370129711) (.w4 126455414570813130 252136353716309006 250590723822263086 189929030975162518)))) (.seq (.seq (.seq (.w4 321518634021359090 124913340748991106 142928770050228410 252170657645929186) (.w4 130081093875470401 296188509364527330 11232853465405319 10590834503254329)) (.seq (.w4 296188517843181794 212346724512470927 13550281718566817 296190678214484194) (.w4 13766128258162539 176801881265340797 296182359014875362 10529166022967591))) (.seq (.seq (.w4 10878464168105885 296186945885413602 158303528933691863 158512093747812257) (.w4 296186860123562210 159007216376123783 212975809524207993 296188548096434402)) (.seq (.w4 158725741399152555 213399727091292077 296188560981729506 159147953864611767) (.w4 160763919331301305 296188573817610466 160555328749475779 159356557332649925))))) (.seq (.seq (.seq (.seq (.w4 296186937433759970 157599841491259855 159495572539117953 296186877304348898) (.w4 214457786839765399 162030582496303057 296188595293626594 214879999305226199)) (.seq (.w4 163577058485670365 296188603885002978 215161474282199007 215370112057808869) (.w4 296187014795337954 162666391076770327 163295652228436509 296188621064610018))) (.seq (.seq (.w4 161118278703421423 164703052881793589 296187079172661474 164355240938607187) (.w4 166251208203375197 296187074879135970 165621878334984783 215792337407776753)) (.seq (.w4 296188633998401762 166044090800445435 165828991443341913 296188638246838498) (.w4 165199665869527039 167940019408933433 296187156485087458 216287374190088859)))) (.seq (.seq (.seq (.w4 216496046324389893 296188655473893602 216850324144035855 216916772730770077) (.w4 296187152235733218 217131799121007255 217340497024325661 296187135056257250)) (.seq (.w4 217554011586466439 217620442992677517 296188689834680546 167873678150768687) (.w4 218325685212616757 296188711310172386 169562528012605507 275604455698797353))) (.seq (.seq (.w4 296188715658485986 218820648982845511 172023077313517645 296188728446918882) (.w4 169421790524119123 174414089902166721 296187358354579682 219383598936789847)) (.seq (.w4 219592365557487709 296187332626850018 179554889695138623 172866166508819313) (.w4 296188749922541794 245982984260720743 220014590907455593 296188762851352802)))))) (.seq (.seq (.seq (.seq (.w4 175473502529034355 220294743034237849 296187401346982114 220509498844681087) (.seq (.w4 177510542279250837 296188775696670946 176317927459952767 220719270486678533) (.w4 296188784326844642 178851202252707975 221140525174036617 296188797212139746))) (.seq (.seq (.w4 184480701792163987 221562750524004501 296187513017311458 182228901976380391) (.w4 185814144286528489 296188810064142562 221916873729546399 182295724257514489)) (.seq (.w4 296187659009630434 222057611218031727 187645037305206953 296188827245715682) (.w4 188421351469783215 186658839799600357 296187796452647138 222620561171977455)))) (.seq (.seq (.seq (.w4 222687649703466225 296188844458221794 187295451561892031 187081030789829841) (.w4 296188848720027874 223183511125924035 191021822197699925 296188857313632482)) (.seq (.w4 223464986102896843 190881157723788697 296187925305598178 223605723591382375) (.w4 191584724906480937 296188870199058658 194050851009239255 189614374299702545))) (.seq (.seq (.w4 296187899534614754 211361562093065551 206503323873908405 296188432126288098) (.w4 211080087116093247 202844119111898777 296188393468174562 208687549811824411)) (.seq (.w4 207347830408419073 296188376292499682 206295012507555595 210162567290623733) (.w4 296188311870611682 206013537530582735 211147605155059329 296188324756431074))))) (.seq (.seq (.seq (.seq (.w4 206154275019069147 202984998334175005 296188462187782370 208406074834851675) (.w4 210444072332105489 296188350525579490 204183950180259571 210584814115428117)) (.seq (.w4 296188359115645154 210094924696688379 203688651416213245 296189157973139682) (.w4 234864722670295523 285598552538814841 296189252538704098 234723985181809211))) (.seq (.seq (.w4 227051912001821193 296188878822023394 224309411033815263 234369965043554549) (.w4 296188896008708322 232612922854512879 234933228529588761 296188969023676642)) (.seq (.w4 232331447877540147 229303681750735341 296189050622812386 230783335504189823) (.w4 224940707942570373 296188891704959202 235709147601213675 225925685677463769)))) (.seq (.seq (.seq (.w4 296189063504568546 225857523407165835 230992278207928577 296189226718044386) (.w4 235990622578186787 233807247018367437 296188926072955106 231768497923594507)) (.seq (.w4 230288741090007437 296188943249547490 234161035227863323 235777391466715429) (.w4 296188947549626594 228672273176893727 228459239640734173 296189192355946722))) (.seq (.seq (.w4 226842685826570755 229725653697632525 296189355565883618 244012659421911707) (.w4 237888836044135049 296189437177864418 240775697186724583 242392525865818845)) (.seq (.w4 296189450066960610 242605284537047795 238311168768285433 296189342688977122) (.w4 244153396910398095 243799952288979725 296189282564546786 242183072071588439))))))) (.seq (.seq (.seq (.seq (.seq (.w4 238733196549757517 296189454358520034 238946109836401399 244644175355648593) (.seq (.w4 296189364169711842 240634959698238115 241829567322462933 296189269677809890) (.w4 248656996541962827 240281343281404525 296189407115321570 236553572532132555))) (.seq (.seq (.w4 238170341085616805 296189613271785698 246968146680126347 252244588137356405) (.w4 296189789378552034 253582808638987311 247177737908853597 296189772193964258)) (.seq (.w4 247671834122558495 247459500648373353 296189862388539618 254567971058392179) (.w4 246051975440964573 296189892451999970 258227145759038607 259844575717301517)))) (.seq (.seq (.seq (.w4 296190034198765794 259212308178443539 259000142197234949 296189896759025890) (.w4 259493783155416211 269696479075048977 296190425049964770 270752782234328703)) (.seq (.w4 272792476185599293 296190197419581666 269626882326437291 280110786925370649) (.w4 296190326275416290 264419595252440611 270962974736326029 296190124403433698))) (.seq (.seq (.w4 280745143916862823 267726141353172485 296190184529961186 268923194884005279) (.w4 261955655222500637 296190605431382242 279619244008972071 270118932058283761)) (.seq (.w4 296190583964147938 272160157119192851 266037154053954949 296190193118322914) (.w4 266671395068222887 271525808725630241 296190188828467426 268360244930059683))))) (.seq (.seq (.seq (.seq (.w4 270541015674330745 296190102928204002 265123282694872403 279125710406229353) (.w4 296190596857438434 265826970137304863 272651777351949665 296190171649646818)) (.seq (.w4 264278857763954067 264489325149888141 296190399275311330 265404757671845479) (.w4 268148233559154069 296190523832770786 278634081589567195 280392291966852405))) (.seq (.seq (.w4 296190279031038178 269345407349464567 265474195510599037 296190085743616226) (.w4 273426794515569987 274762972821265885 296190747177230562 286374643456319403)) (.seq (.w4 288696499564519357 296190824499618018 291159718064857075 281518934903037929) (.w4 296190639809339618 282856206244159303 283489135185960821 296190699940716770)))) (.seq (.seq (.seq (.w4 284404318617509759 287992880842219517 296190828793929954 281308093870809079) (.w4 291792720013369273 296190841682370786 284545056105996291 286022577480081425)) (.seq (.w4 296190644108501218 286796855921778507 291370550497976289 296190944761192674) (.w4 284122843640537187 285459382713524013 296190730007322850 287641280852696987))) (.seq (.seq (.w4 286444850074689609 296190622634057954 283841368663564087 289118720619519941) (.w4 296190652701319394 290033818156965715 284896733407813701 296190876035686626)) (.seq (.w4 283278418709618723 290948200593956705 296190656997990626 288485705783615319) (.w4 285037406471659529 296190734301896930 286656118433292191 289541057638637625)))))) (.seq (.seq (.seq (.seq (.seq (.w4 296190906104783074 287359805875724351 289259612726698069 296190717125959906) (.w4 285389481036914575 292355858945351785 296190970531913954 292707830438207611)) (.seq (.w4 292918834668576897 296190992007274722 293411517880639631 293622543585190037) (.w4 83671951460114658 103797430483487614 107736215981460174 124627338889071610))) (.seq (.seq (.w4 59746148877961990 54397880464640590 115197175527179794 189225390939769294) (.w4 92397363214227802 94655811544353686 142923182449036826 139832283286670806)) (.seq (.w4 200593015083830022 115232621866716190 22588463553123573 29065806893752374) (.w4 125471226934269178 101127343688321002 55241124279160042 99297206726501222)))) (.seq (.seq (.seq (.w4 143063911207865054 127018471631556582 126460409331650014 126603182745657986) (.w4 252135056579040534 322790700499017982 314200804409544138 99330634350137222)) (.seq (.w4 314339875435252945 228209383039897078 54961174018722806 171636859765065226) (.w4 124626905204067078 252135056579043970 303782068447285950 125612574368271818))) (.seq (.seq (.w4 322785293165465082 289008308822411906 139832283328614274 246221797129360063) (.w4 127157912041758514 125473241395171590 71285683322818022 60450039101984106)) (.seq (.w4 54399568430700978 27237074422930354 19073741472992758 250586965722864574) (.w4 321518634012970494 127019292245560846 124206629648932886 139832283328614274))))) (.seq (.seq (.seq (.seq (.w4 101826607447054771 108166335482105326 231446220698750474 124205126526110430) (.w4 94646792112117014 121535641028468990 19073741472599550 126603182745653950)) (.seq (.w4 139832283328619478 156152694090862466 54678208661359466 112099129758516822) (.w4 124205126379571010 125612578663239530 74243343966211610 139832283328613886))) (.seq (.seq (.w4 24000836773973890 127159995122123586 255369892871737606 123220049840641278) (.w4 170088201887352398 231162984679675258 139263981872812314 74239297950122758)) (.seq (.w4 112101831284561382 224128279459073546 19073741509559902 59325217289210882) (.w4 18229350902599158 126603182745653950 127024652152284118 139686318848942102)))) (.seq (.seq (.seq (.w4 189929030974382818 103514980408656127 91130691397552254 168536434499061266) (.w4 8940015326792266 125476969306720318 141513312129058398 19073775931689986)) (.seq (.w4 140672271537603078 125614004544802250 322785293165465082 289008308822411906) (.w4 139832283328614274 251570427394822847 170231718232394674 91414902254278190))) (.seq (.seq (.w4 57212587282205334 54396716535056570 93240280484873746 93522919399557714) (.w4 124204018278140494 321518625539298582 127018471906807310 141520613456420886)) (.seq (.w4 142924071354828386 78641338961170306 57922644121162797 126034121193885174) (.w4 177822278359122450 170929457321415678 138841322637302766 234327926))))))))
def a14 : List (Nat × Nat) := [(1775,348489357762513999500538513905538265399434),(1739,42540042506090475698694670839168761861),(1040,4908922549543736873348495613673572),(924,5914786),(1505,48966882765232421291999236),(79,88862172520100169355943942),(78,88862172520104567402455046),(75,88257635814308261163999236),(1507,11290209076519704625203),(1508,11290209076519973077043),(1000,1594336947366314084),(96,90071245931681786985013258),(2010,10994736881380318609451),(97,90071245715509004871229450),(95,90071245931688384188997642),(1256,10994736881380184383498),(73,88257635814312659478945796),(74,88257635814312659210510340),(1511,11290209076519973060659),(77,88862172520104567805108230),(1141,7768593732715408726863452186206252),(1124,21103806808538341629744937305565675532),(1512,86071650620915421060063545974021259275),(1126,282283578328266234959900262407),(1121,282282369180851495467481137159),(1129,6105322237807765173590326489251888),(1118,50184401271321309864566000716848676874),(1513,5977402679095441014788),(1514,5537721782266944284539251914670087),(1127,6145887057015068514436020626128941),(1515,705664512631093899795655786503),(1516,38388007012788336725753863),(1517,133591333912580),(1130,21270224080861896056880025013936701445),(1518,46952279005859663861638249674346418789551429484555),(1142,481894668827742742437540755571510737977351),(1520,156560579676106781388210260),(1140,1315106070263562277),(1521,2314912887745495045),(1132,10425473007505012585090752140623886),(1139,85406428150735458552989613101284712490),(1119,85406428182923108278697041510833405966),(1120,85406428182923108278697041510833176583),(1133,13060866824018651283503),(1125,8965441903736165343238),(1523,19111340316905272074251),(1524,314473948653756810620622766139),(1151,97021019904029345742069805),(1525,18963766361565608402987),(1526,1378164161762459699),(1143,10847144912193109417990),(1162,49187399129987718439399391146604036102),(1527,10425619084428652122279008914456602),(1528,2314912887745495117),(1529,745274362020569037493365735435),(1530,1272636817464733830455578935307),(1157,45362501814108989953293357937901305904),(1155,699643477884824035490313429920993675149323),(1159,10773348932547240067109),(1160,876552221456886943458601050117),(1531,2314912885933432843),(1144,699656770327070872643993852423084219514891),(1165,52341881787773325940214840886359834662),(1170,102460669520382679153238023),(1172,155351174128522705546633223),(1167,699641816613530339753407371071147152367658),(1175,85405211196253301065309831441661673483),(1181,85405211196253301065309831441661927438),(1171,1272636818829964029795437502471),(1176,2832368885889059559628440101298131567590629418),(1532,10425475487314616781123484513894462),(1533,86075220666683160443541408760954585095),(1534,86070311981874325941306374593710227467),(1179,91580337202419801902129157),(1174,85405211203680336026500602529522753543),(1178,115758853594712385396252677),(1535,10425668602031588740677643920326667),(1173,10466149239502462804178600534016012),(1166,87399337180806954433903278916677435472),(1193,2576148292057903030974722114420747),(1190,282282369254872688633850691590),(1536,18818249833142519995780870145081885704257607401480),(1537,2832368885889221828807883635605680866418212869),(1538,8993185802),(1539,62679277060169),(1540,50347106803257509216748605488560259134),(1191,7200676340948448120106427938611205),(1541,23203635643629208374204137765427479976068490838021),(1189,699662751974778552455499791744243348258875),(1542,155351580060503709512810555),(1543,876563706731842683097106399318),(1544,1272636817686162312781728153611),(1185,56328511057638615873185492373107589131),(1545,155355896967938518224355401),(1187,7484714257741865591700698794926092),(1546,33897626315015319709310046444758089739),(1547,2314926632177844314),(1192,7545779364906650591571774292828197),(1549,73148424788384805345443913),(1551,38690312263675488984842313),(1552,18963824933653827174407),(1204,90068884563794416640335882),(1226,10465990780758106914764306310840360),(1958,46952680479169081954354395906016081138406557736974),(1553,155355896976945717479096393),(1554,155352945223147955717619722),(1555,56329809151663915584155995931828191274),(1222,408361938217701221100882329404954328277034),(1556,1378164162030911539),(1203,10994736874783114616842),(1200,10994736881380318601226),(1239,13909421555009052024880),(1237,2596430713752436355139186391654407),(1558,155351174006925516413034507),(1559,4137968120334810193555499983708167),(1560,33898234841782765105606648719711764487),(1231,34458296861519274641072135),(1275,6085067066814023570731178006011949),(1244,10847144907794660253702),(1228,85406671539648284299863404440822628378),(1561,2314912887745495119),(1747,61151668373355731534482018227200589869),(1562,85408050778171210016540497522448646203),(1563,314474553116716161378529280029),(1564,1272640747986330134389260132363),(1246,500932865087966296358476289661963013201937),(1254,7728103172985685636788065810358284),(1565,18818260983515617924474378623758616180162249736203),(1247,304914270721550590852956466974293982707718),(1566,18964347351207380590621),(1253,5780991851035125276089129686900748),(1261,90069585724725599626682378),(1567,86071650620915421429034459543967997964),(1252,61313237763527980243662593624866521147),(1793,86071001583808104575436757150780719115),(1568,2535583477988940314916167641939979),(1569,67627616133193),(1270,10773348927599370608644),(1570,10506793288685964457847241337708555),(1571,45197037968564947001870528594848129038),(1572,370254135038484045839323428797440296337414),(1310,5537407341265282644387862724222993),(1573,2332927286254977103),(1574,19111340329001443606612),(1273,675953951282411912073010872368),(1294,22107754831363258767834643754216424571197710188548),(1274,63477817086201863118969156790032752687),(1320,13060808276673605451821),(1575,89061112987652),(1576,2332932234594033723),(1278,7768507059988066390667059043606570),(1295,10668861922748832760800102683590670),(1307,1272641050697585043093938749445),(1577,2314912887812513867),(1578,19258914278291511304267),(1333,21270224108100203993814685223127425086),(1579,4206366605046593216557),(1338,715982015899189165835013034814142469439494),(1337,85408050778171210164132474957404553278),(1326,732949361998150148818255290385),(1339,5537513801084243502047350963380232),(1581,155351174006916168483454987),(1340,161631833538599),(1582,1272641050697634598085083217997),(1583,33897849475990321532251780590054998023),(1330,47358615410426989543322816471791697965),(1332,13060866824018785591396),(1329,45364773416749615733967105881371181101),(1584,18963815925353517056079),(1585,38388007012781739656003668),(1365,878969466640710306866408038405),(1357,2920949265295095323644150673424389),(1586,2312459643304543173076697709944839),(1587,671137796),(1382,34458297019166705230348295),(1356,282282369254872687534204846084),(1369,1282540338996682125503958982698),(1588,86737035580658984101021370772989198422),(1354,311995348418345476556598313038),(1361,58986946764322961970218470289883332614),(1589,729604277072105029678663448653335257235498),(1378,85405434332473129323107519394929303597),(1348,6085445870723130537919014066536460),(1347,1272640747986451722232544993287),(1363,1297413148966296091619800489989),(1501,85407320608948994014906652058995367947),(1453,2312457168935917029258608334913540),(1467,2297197282683629161773750282948108560046891022),(1487,91277699675922456306106372),(1499,26919443062948695210982320555792908292),(1446,948300759925195574750244290640),(1441,61314779226657857770632817018350436363),(1478,1873435479062617249121886965351612253177454599),(1482,3529421554613718920007829005131783),(1472,18943730267458619773676355775092629515),(1473,85739282683114682608230846479735046150),(1474,10425468058163223794327395733200941),(1465,2074139464919847816750570429812747580624453644),(1469,2312442307004951509141311727960071),(1493,2832368885889059559627534181791256081389305862),(1459,42205585329073992800848078470478544901),(1463,594249606458121910270562787345),(1440,505113994583605124514120343559),(1500,152663529861511888652294256625569060613481368234606603),(1462,2576175539132138789495567332646917),(1464,314474553116716163030078529578),(1479,73147649962058574675722313),(1442,729599083693580294),(1494,1594350691798564941),(1480,1272636817464666259415718002699),(1476,18943527388893222008030713628711813128),(1495,50181886381282569774557891876469456900),(1468,50181886381277430068937098626360000516),(1450,34458297028170602997030917),(1477,2576175539131917306969493013372933),(1496,1282540338996682118906687864844),(1470,729608979298246660),(1492,61315793354569610226005385173466333268),(1471,85406428182923108500229114877836648490),(1447,3529421554613718920001781624045575),(1656,510073310564174880618787889169),(1668,2312467071850255629843668301750279),(1630,23928416309484808173948564010296262663),(2029,220526902465122966562415355771258356768782),(1678,314471228275402161640597348359),(1667,21270183516032713418111610637395263495),(1666,699647466217927729948503478527622545383438),(1613,345755798097044701294713533937268440817695),(1591,4746398321807607415194660211367947),(1593,314474553116716142685086654475),(1597,309519468376524056526724505605),(1665,505117319166664707218440593415),(1595,345747988821690049358719261789372425822237),(1652,3187711961130552329217967120455324797002357778811524857860),(1670,28913021335776667030291418147912392711),(1669,282282369181058661051279818759),(1612,282282369181058677543954235399),(1650,4259788080908170707605895021949465324316950590),(1659,85405697983983681467384380101052432395),(1629,86070311981874930404216184657076649995),(1631,2920949256529386863134124672139275),(1639,155187536892718407675990417913446414794757),(1633,21103806907585030896031777931089125383),(1598,21103806907586844506122128759365681159),(1594,10669126844335608043303643212275723),(1674,85405474877484993397249274240678748174),(1590,2576168111491829141625433405906955),(1605,282282369254638471762319360005),(1634,47688366823283953407376593802982973454),(1604,282282369254827652637576986630),(1600,19258914281591254237270),(1641,10425500242185101996610815847923723),(1672,5731528371493274494581075541603896724012916750),(1676,10425589373868926929399160779431950),(1651,5977402631268094566404),(1661,314471228533787191309068656647),(1602,2920949265294172842316481026965511),(1646,710630175029224521021520207879),(1635,280421583364228681620420870985291550547999),(1636,280416598759244488185897351087381794635781),(1606,196025740995344486803374429826008469307398),(1663,502285354796751765643585806483186281455628),(1609,15895636854188795142284013477708128187754479706116),(1675,993166372892837239290119127548393809310096923593757802503),(1607,2920949267410863077418192022388741),(1624,3164365417637778855767018714669061),(1655,510065754740755661609198821381),(1623,5821645806156718988488990213849136),(1664,2576175539132138807533057935515696),(1611,2312457168331232817059856862404615),(1603,2312457168331232817061506935152647),(1632,411109951898750408196015217772745992552454),(1702,33897910355419175289577490170228482065),(1733,45364773451415563759031086851782475824),(1698,1302347379883457601385311379467),(1690,36224039033441292416075218669600497675),(1721,158978357478803104219111441),(1710,234133212232725305983249929173624892301323),(1719,34231758817491957201772666256546308110),(1722,38388006972236697081978897),(1724,341709838443751195859952574478),(1723,1302354633475210229411903414286),(1726,15895369212579804092068853410075900019783938195467),(1693,155186373655945480631652213494149808242694),(1699,4138012686176224399673808681836554),(1734,85407077220030425501283665275003191307),(1731,699662751974778555780193405666959785902142),(1732,3488856734801952678360369596833797),(1685,4421879764823269562344580189495303),(1720,1302383648100903025259991113775),(1683,155351653856487204343988301),(1696,314474553116716152032948871197),(1725,1940352687082434766998398722214183000692867083),(1697,18635952410575436551000579918950949371849314803718),(1684,5753804615364465768740552590729035621272330252),(1738,386279307041469741196674293789),(1704,32428985638387072084077125897074842243543848812555),(1709,461464762823122685127158151960479859695661),(1717,6004321193438003862859275831681030),(1718,2297172781023496045916076951538378981117239313),(1682,23020568841266562245227979709524555380644309737513),(1766,492787690386730696105367100442277386346538),(1691,4137921078612099796417453685309447),(1707,282282368959621170973099925511),(1714,356561189869368498725614395397),(1680,505113994583605123964364529671),(1705,3947509591655134689425457807410302423969013771),(1692,41873278330128670748365782061637279751),(1762,500954467314530156659522514079113661513773),(1754,4746393366722867403266780796657669),(1821,309519468118242626144370647082),(1792,187854809641796514220266675388513333133316),(1803,344185718522475078796276244511),(1801,370254135038484055814142032238848398966790),(1751,705660280947949334433639014405),(1756,10506570459176440156452383573221388),(1799,513468637676953677),(1759,86739753747862890382823083291502657622),(1818,18943324537557366138961980363685077003),(1758,345748155015781576664783117059266177114119),(1820,4198966392339254510794292016152592),(1808,88866304460178737603076119),(1783,5731528371493091952894642676570081198751342606),(1748,5731528371492828266711491902367624102859218958),(1827,2596457948735790311310073669214219),(1834,10035758399372958998545),(1859,309519468376650171610076389387),(1846,3772837705746111406830222238392349),(1860,316950433195286903234884902923),(1841,673488348179932335622114746385),(1857,2535583482824643579856736754049035),(1840,4649092977962336722990),(1828,19406551288974498406448),(1843,82212932987821558996377617),(1924,34457079295345616652214286),(1916,282282369070301635415357235210),(1951,4421879764824339631159830871908411),(1923,3286064827018628458161193433047054),(1871,1550076036973548719082082846587181044265893894),(1938,10425475487314616794635932864831550),(1898,85406184761815378439275682916896858141),(1915,1739632369000617237814079797803139383930626060),(1862,10425440820760763572609168271589387),(1990,1272641050697585054090464575550),(1928,155351174006927165814693917),(1878,1940393523292695491022223383856671375770329095),(1891,158978357478814649091104785),(1925,4746400798292149075934548983128093),(1881,155186539647165870481015763877636115365899),(1994,2430996306199761972100132798601835985617805326),(1921,189218266191557827164357029996051864748061),(1902,174243515512648416326252479815947861098500),(1895,33400139505964751649308643067825348620),(1910,128720479633643479312096249154887349690369978201620485),(1863,309519468376497044824699281419),(1861,37783396488495484247597101),(1993,189339092582323387320164488786585284094874202719625228),(1986,386581872852202664068515302689099873492997),(1980,50348688799015619037172291617564123150),(1919,86070677030587288386264225739715092486),(1988,2832367522599434098684841288418588452324835360),(1933,2350941684764459015),(1889,703187724824920070017383497734),(1890,699660759735181899245362004774185293496404),(1897,673488346445965419238849126411),(1894,2241445419687424266180814862443052653497925644),(1864,10668829736004583617696535287021579),(1929,155352945079010223693471761),(1896,18361920878079380095697662319822285309577762291718),(1906,3356417339915386350979920737566047335174479884),(1950,10668864402256205384822391768219726),(1922,3579514633590646955418708377863213124734394393),(1876,6510935762420693807266243413254164),(1883,18943101438482388483892086176475078660),(1882,58656607161581751064421794466880405515),(1983,38085369679973813056208974),(1991,37783138157498567219486737),(1888,387958122288338470735591237241945590956043),(1880,282282369070301635415357235207),(1937,1342082358482302142110365532266),(1892,1706926938050478157),(1877,2555865892429291387977511591051271),(1955,174243515654635186165323455687459795632134),(1879,2312457157751877372713603944521735),(1945,2596430713752436431709725905788935),(1885,34458555169990497219518471),(1893,913661408415777595109971435532),(1905,344181789218260297088510459933),(1974,19914721722689612813270177982446348645313051615239),(1979,19914699421945577357143346737328603752510678867973),(1869,85407320576757112200019124183613530141),(1992,155351690758978152098938942),(1917,505118226266857802107932221469),(1913,42014378566682164030865425),(1887,42014784431090480210747409),(1886,42014378566682164836171805),(1872,436945657059369698735796769997751729782813),(1942,163828412900671648206831730),(1911,282282368406088244371679936517),(1952,282282369254782586950395215877),(2026,174245509516928607628323234469042706448415),(2034,171523084428061626201337159929962433191968),(2031,21270224080862801681144399936797016081),(2051,510065754740877285740394422319),(2044,250698685299955397392251669700070870563160643954901003),(2068,311995348418345476556598313006),(2042,1302351611160814333371393777743),(2000,25922481501288684165208589765376573451),(2001,234135039941514304082175423167200718061579),(2009,28913285056626067802708789498369777675),(2013,31904007482310831660057448320877051915),(2014,10425752785278953809993699516866571),(2015,4868087824344777565429749334269963),(2020,316950433195286921928327421963),(2047,505113994399268323903702409228),(2046,34231758785303702201327546806701514764),(2045,280426567969212883518089156921366828662796),(1998,2576148292058013774489559154917387),(2030,174245675670428080741847950103411310280716),(2073,282282973865365441441503199237),(2048,742854092529763582686121009157),(2021,5517055596742233126164440818114577),(2052,170160127190736690351571723587046129115147),(2032,1918019273779677664231905947004481116118827020),(2002,2576148302031946934207183801499662),(2037,82211125053775549076480012),(2040,4137893841815578440255801250807825),(2070,282283879563493383542029942815),(2072,90675782605955095123566598),(2018,1233549215554007604753618477110598726021793220210611391989171802603534),(1995,45364043250003883978629883310614085643),(2028,2312457165913233540830913393565721),(2022,21269960389727589772818715429665243167),(2043,34230217322175336311296724462450892814),(2066,61151668373355731534482018227200581677),(2035,345747988740560408828455448231141859303456),(1997,517250301749847983380682925816788860543036),(2016,38388006972255388511363103),(2033,2676262306209861733369264624834737127916175407),(2054,85407077187839752759780701817264267275),(2004,86069825201573397946192924262139248652),(2060,10425668602031588799232135725178894),(2065,6510970429880208151136077896482845),(2024,2810068140690752038039878400937759843157385247),(2056,282282671301833126107926487069),(2012,314474553116716163027796738079),(2008,86069825201573397946138879417141927947),(2067,21103806890247522673754671645848616965),(2005,85738370051450517270932676541952499723),(2049,794791963518242297193704038412),(2050,794791963518242297193704038411),(2025,518616249669011504282744708105367965655069),(2023,4137893837282143510178093275947015),(2036,2231330004889493778521540958208005),(2062,18943649108109644224195064737132822533),(2057,25922258374974794147295818539205894149),(2063,1302350704466400055312666435589),(2041,13060857816819530834022),(2069,1605823814421233328749115833944647863281762315),(2055,18963815920404305387567),(2019,371616925615157659409986392093525132017675),(2027,5537380106281928656710471632035857),(2074,510065754630196821298137112590),(2077,106692389616998379592360015),(2078,97021019953569493613666364),(2079,705086334443720347234493916463814876430340),(2080,23203412611673402959559463514012860845300235100174),(2081,1282536106760072200730146217988),(2083,699656770387918099036802063042541623918603),(2084,85407320603993908573828370239043395595),(2085,3286064830344687239257597313392671),(2104,282279043860214926674665791519),(818,1262775918316581878675036135607),(1644,633896030576218555200141926405),(796,348485535562629838990732089073235170541573),(1199,9445295978921073025029),(558,77379923051119986069995525),(1787,9620786477304696762171299947511145129070174194395260921064237256168949284766748625388587023226122151282568560645)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143065453101521901 321518634021359090 127018471906807310 57500332908290070) (.w4 127299457113853418 139832283328614274 193445355023801327 198378554560024858)) (.seq (.w4 180075207751307502 303781875072443242 251572072236385770 124205152116738234) (.w4 125890514526999830 94655811544359858 125329737979203098 139686318850511550))) (.seq (.seq (.w4 78646140572213986 215785647973225 127297889343185146 125335802503302650) (.w4 139686224535293918 192460062864548282 244815027922471738 95774968511270366)) (.seq (.w4 156014568967053754 143065453087235134 322785292983013350 98454692938189442) (.w4 142922804379979242 297171474004905858 177125083936557242 57634168588149522)))) (.seq (.seq (.seq (.w4 13023209590328046 121389856952353098 107599588726210570 79587120534327738) (.w4 33856817097673718 43699005284746762 296890892248613322 53278410306027526)) (.seq (.w4 104359852061426206 125329132335206446 140535451034391230 139545465408654794) (.w4 127019416632235286 125893568157130774 142928770050237362 94685408176317154))) (.seq (.seq (.w4 249882702773159665 163611167837984006 11612159208920022 2603645682778122) (.w4 126743559341670486 138700585213695814 125614004545458034 33849794871757718)) (.seq (.w4 43699482184581134 289005014355345414 126603182745649926 314200804409942998) (.seq (.w4 245486517080887174 76070281102034674 163611167949785198 11612159208920022) (.w4 2603645682778122 122934258357567574 126035074536116926 126457634803221286)))))) (.seq (.seq (.seq (.seq (.w4 121949770364422538 32729804795743638 43700023218475438 121245361269309898) (.w4 53278487615307782 140530193924030754 139123240045186994 143065453101518710)) (.seq (.w4 53418696664485362 127297889381720830 322785293165465082 139832283328614274) (.w4 254807917866815919 13307557882596822 109144351141338271 228211612068815590))) (.seq (.seq (.w4 198091861050592166 54396716534402278 141375117212457794 125612574368271818) (.w4 94647591158484474 104366698240871970 289008308693961354 139832283328614274)) (.seq (.w4 310259493290022399 50736751560559718 55524785416244114 177120983172974514) (.w4 172342694631641858 303787913872869954 119983156311297950 159254155461199462)))) (.seq (.seq (.seq (.w4 315190425005394838 125893568157125250 125618058982532018 139832283325599710) (.w4 171178016568055062 249882406475080466 198091723581361662 119980467700441918)) (.seq (.w4 124205281009406382 289008308662637846 127297889381720830 322785293165465082) (.w4 139832283328614274 57634898492821935 249461010031513726 321518634109174302))) (.seq (.seq (.w4 289008308846267918 54396884094357842 139686318848942950 189929507878146022) (.w4 171214766524566986 119980467700435094 105488758446136243 152492923532546602)) (.seq (.w4 11612159208915874 352876687065886 502075234517014 2322260902088086) (.seq (.w4 309701285160619382 126038033768063490 139263990431944602 53418696664485758) (.w4 54396884094357010 154320324647134054 125614004531171666 159250513523445734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127297889381720830 322785293165465082 139832283328614274 126462260573274483) (.w4 276624805548720954 127019833240391134 68755393518044654 254384696085252770)) (.seq (.w4 156012215324445230 143204227836743114 303790688342443426 94655579646531070) (.w4 321518634114548486 314200804422651406 126424414579003270 29063152603177734))) (.seq (.seq (.w4 125614004531170710 289008308846267918 139832283328614274 125468667181703943) (.w4 5283061229225906 123779026882990822 309416438647030710 228207596245689094)) (.seq (.w4 198097285559158178 116321378865056302 154322523663698594 168112615665766418) (.w4 159252231524389202 138841322702049170 143206190589874038 53418696664485362)))) (.seq (.seq (.seq (.w4 27235592655801698 126603182745652770 314200804422656982 54679354421514118) (.w4 123781518122486350 139127449152196062 289008308675612534 144750261399389678)) (.seq (.w4 27235592655801062 126603182745652770 126738968105657302 139832283328614274) (.w4 196261946318234042 180497497495899362 125471329990151278 166144339504595746))) (.seq (.seq (.w4 18234775476178390 141520364373611798 27235592655801062 126603182745652770) (.w4 92539260263015382 115373823421911470 156289846309096941 124913869024600714)) (.seq (.w4 150244877467060374 127017900460936186 125893568157130774 94655811544359858) (.seq (.w4 126034288588558262 139686224535293918 51158563567799702 56369064432573742) (.w4 140245772698846850 139263981844500398 321518634021359486 139686224535293918)))))) (.seq (.seq (.seq (.seq (.w4 311101985537561319 138842727143245886 125890514526999830 142922765699851186) (.w4 56651101948289762 250028074585986559 19073741544031854 156290649597873534)) (.seq (.w4 125612578602028438 141515223449931290 315183578844038754 125893568157125250) (.w4 92544749219029938 115338217968439726 139686224535293918 123788093850030427))) (.seq (.seq (.w4 56649680474284330 107878572672747018 112102673075215278 124907417924737986) (.w4 156294051140665886 189929030951570942 289008308662636518 144750261399391586)) (.seq (.w4 94655579558447846 321518634114548486 142923182480494094 139832283343817286) (.w4 309411877117136079 121530658915552766 91693748752425826 91129192405861978)))) (.seq (.seq (.seq (.w4 93522919399556650 49191529788672590 71882735158206 34974324565934090) (.w4 94367700862567390 98167222176255394 140952883243454350 139123240045186990)) (.seq (.w4 127019416628957046 159246222617944086 127297889381720830 322785293165465082) (.w4 139832283328614274 94370883446541519 104923210027931463 47077184957418966))) (.seq (.seq (.w4 125899224771397006 139832283328619442 121949769340784514 33852101181376906) (.w4 211121283727818 289008746681934070 27235592655799790 126603182745652770)) (.seq (.w4 314200804422656982 145840660331433862 55249211703363658 209073070357942434) (.seq (.w4 124907417935349354 126454594135065914 122372133061987822 143065453100862922) (.w4 141515420866252774 115343990434760290 123787441006773666 862231663614))))))))
def a15 : List (Nat × Nat) := [(2110,5111709472617587324938220084535301),(672,1153060050790252549),(565,5687038517143168379719804079254950839418241162),(1831,3772845135803903596920203945287712),(1772,4460497528897591668441579762894076814589829258),(1131,1153060052333912069),(1209,294844255705184528606497569123776366702215051138531333),(1407,405591003541394147572743397490359712375784668626386949),(819,1153060057769730053),(820,1262776220732490712271415656635),(1279,37783175100536205003325445),(334,77380550456585772253454341),(200,1569464021361645237556741685264804281742954546500276166661)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125890514436295297 127306908842795954 139832283328614274 176732297315124003) (.w4 125469586437643449 122796355740177310 64534677635933086 126452794380845134)) (.seq (.w4 121245752092590094 182757096915928002 50741360078029602 140249182803009978) (.w4 138841765068476314 289008308662637846 57495582695032302 27235592655802798))) (.seq (.seq (.w4 126603182745652770 314200804422656982 14109795529723782 310256817586372614) (.w4 125893920450090058 139832283328619442 15385362337435522 211533596791490)) (.seq (.w4 209664693363343362 125749076907598169 178670976893651338 11612159215862126) (.w4 70392366956550 15974209602126282 138700585214480282 315183574531249430)))) (.seq (.seq (.seq (.w4 289008308634060862 126454070070150766 32725187749155246 139264003213956934) (.w4 27241974814674794 94647591158484474 142928770050231842 16576102139110114)) (.seq (.w4 85924057036033537 126312400480047990 209629487739637130 320814839439365942) (.w4 124907417942820462 124205126411158842 189929499125288810 315183235381005850))) (.seq (.seq (.w4 126033940696207286 180077394057298722 321518634021358210 139685842291199502) (.w4 47116141569576926 23999562203602053 144893863595150878 143065453087229590)) (.seq (.w4 27235592655801842 126603182745652770 127018480303547350 126035280631635990) (.seq (.w4 139832283328611106 174558168712810370 125191237965253550 125757456345269770) (.w4 57495097428348362 127297889381720830 322785293165465082 77338146918436046)))))) (.seq (.seq (.seq (.seq (.w4 159246235722255898 314200804318842366 256886429731327878 125189846395848398) (.w4 103094090745578138 174586664768442574 143065453087231370 27235592655801842)) (.seq (.w4 126603182745652770 127018480303547350 126035280631635990 139832283328611106) (.w4 61299015730433922 103062867496732626 4012150260435262 139122797787155942))) (.seq (.seq (.w4 94655579615203194 321518634114548486 127018480496741902 126035280631635990) (.w4 139832283328611106 75613757306769282 120966184241269678 125757456603350538)) (.seq (.w4 155166828465424702 34692407212052574 70375187087378 33426177865614278) (.w4 77337017392890786 141375095708256906 125614004544671178 141513174750531098)))) (.seq (.seq (.seq (.w4 115343990434760290 123787891721702910 125890514498163710 127306908842795954) (.w4 139832283328614274 76920963833307495 23714999196913182 61574680591928806)) (.seq (.w4 24138435665142142 28362325610401262 32729804836375958 33852101364228698) (.w4 211121283728770 300830193192607990 141234370988674422 139263981828509618))) (.seq (.seq (.w4 127019416675880830 141515223230521366 94655579646527074 321518634114548486) (.w4 28221712859074062 139686224535293918 124869807959777722 298435469815521638)) (.seq (.w4 15974196702150662 120545895805419958 127297889381720830 322785293165465082) (.seq (.w4 139832283328614274 278450999793583419 256920105375435070 351996211171642) (.w4 141372338255233042 127297889381720830 144893863647446638 19073741544031894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 18651554786643454 125899533959234874 125617028190774194 143063447351922654) (.w4 189928760391443170 78751380104322795 28785470083369910 300406284282692418)) (.seq (.w4 64530404086189462 298434872819916958 4433374764662794 256920105375435070) (.w4 141521163232808810 151367779521857134 94929246359326870 18651554786643454))) (.seq (.seq (.w4 124204667001048602 14853601187270626 278450621917369186 94647590990319534) (.w4 19073741574177542 126603182745650490 139832283328619478 175711846284627842)) (.seq (.w4 39196286045323474 125189824859149890 120825283448742046 126454602598916442) (.w4 298434872706799266 634403210331390 20337196280119306 174587394922447418)))) (.seq (.seq (.seq (.w4 229051763504644518 144893803487633130 124907417924732566 47077258955787766) (.w4 159247987826036222 94647591152586082 140530662176260870 141375117183881118)) (.seq (.w4 139404727920430538 125893516725392662 127025433866085298 314200804422656022) (.w4 93107363061534598 107878572672747018 47781977314723311 261141684674300854))) (.seq (.seq (.w4 127018480293580714 121527454703224174 140526951463456246 18229351015974086) (.w4 289008682248639098 493077366115794 139404796529017414 126171980926750630)) (.seq (.w4 322785293165465082 139686224535293918 72269355370578511 105203576866016662) (.seq (.w4 102388857238655026 107878598442551838 143204184841585230 304911468754439666) (.w4 18653062407062122 138697406807081290 166422636295819162 124491128295326942)))))) (.seq (.seq (.seq (.seq (.w4 20477319603227266 140952848884630066 125893533797126014 142928770050237362) (.w4 20798226789769954 257904761063278717 127160175560432730 32581443686964054)) (.seq (.w4 94930629223187338 71427590917658 140108458311746106 126030990022479230) (.w4 139261082764902918 16258068386488342 141371410514903054 26955487611391866))) (.seq (.seq (.w4 126603182745652738 139832283328619478 151649300540526466 249883935483432978) (.w4 126031054468220526 166425827452322310 34692286989144158 20055717008441358)) (.seq (.w4 140108020121010738 124205147899498394 139545473999114086 321518634112980246) (.w4 104642121791376910 289008308634061442 139832283328614274 148550186476143155)))) (.seq (.seq (.seq (.w4 123363866870976639 155868321011540222 141234375316806486 123923063206776334) (.w4 105487426987560466 249882402117589418 289008308634060950 189929503423663602)) (.seq (.w4 139832283283656138 24003384775446863 48063310528316298 52429471088705990) (.w4 18651555003567646 121389882736447398 107175370609594630 144751395236416510))) (.seq (.seq (.w4 105631097956926210 189928137562987454 145877535615157950 124205461434207150) (.w4 125893516861312538 142928770050237362 155906215610884834 146863428207055973)) (.seq (.w4 125756915275728338 11751973298442794 27096723349504006 249462612032818538) (.seq (.w4 138701083531743350 125895479522168690 124492159075689394 153336717049135666) (.w4 55665149182151606 106007070 0 0))))))))
def a16 : List (Nat × Nat) := [(1255,85404967775144663867364404131017252890),(2279,2596433175123781686979205737594885),(1489,436951139678478351101227217399106379022346),(1825,4888575752246524334573793783718030),(672,140754400731141),(379,676521559372891582021130361804787318612044),(140,1153020470385074181),(1055,14241674643908804616335),(808,571456732173527786964747548429812017113118878031637460085278789870183363917119059423199297541)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107175370617326445 145877535615159294 124205461434207150 104640682765127154) (.w4 142923182298172034 113830263552942818 50878068819428777 23997341676275022)) (.seq (.w4 230602195162046718 278875750601923838 141513294880376490 107175370649701538) (.w4 60731522664565294 54959649292486162 102530380656479070 126738787766704554))) (.seq (.seq (.w4 123922581968063406 141234375400558806 125612578663239114 94649154527759886) (.w4 127017943413624146 314200804422656022 67485344942362502 171772284302991926)) (.seq (.w4 98026669376603698 59885633347717866 141513294790204866 54398743770370014) (.w4 61152154582584310 148551732611188722 108617448781579790 111260601744297105)))) (.seq (.seq (.seq (.w4 108586598277516002 107736215981460634 77342304434981882 143206190589218250) (.w4 104642121791376882 289008308634061442 139832283328614274 80434929037836850)) (.seq (.w4 318843771417336758 54678174336619278 143204760336272374 113191590072094162) (.w4 104642121723218158 226659870449245111 27101400692105470 318001579820256746))) (.seq (.seq (.w4 249601412425647810 18229166292931362 146021481692335610 104641597602598418) (.w4 113511753085813566 189929073881973298 289008308634062282 322785293081316862)) (.seq (.w4 139686224535293918 297176640674634027 113371664086272754 29209946038404618) (.seq (.w4 105064991228628498 126030977153702234 126603182745655722 19777081104999382) (.w4 104642113077710322 289008308634061442 139832283328614274 249606940155353435)))))) (.seq (.seq (.seq (.seq (.w4 98025337929796566 318845540935730698 107319303611945010 113511121798107110) (.w4 124206629648925234 127018480284273566 314200804422656022 57635825176121222)) (.seq (.w4 145456053329797762 92960570887310434 318845540890905314 125612578663239114) (.w4 322785293165465082 127018480284273566 231165170785263638 139686224535293918))) (.seq (.seq (.w4 82545854857252903 29207707203767682 23858287809727398 33568410089495514) (.w4 126452639809865918 125327560451101606 80578145766671974 91129720672815994)) (.seq (.w4 249601412480566818 143203385949882946 125890239815028178 19777081198453682) (.w4 104642113077710322 125758538743351938 289008308645595294 231165171067457038)))) (.seq (.seq (.seq (.w4 139832283328614274 70855284723750 26397764793996442 321518634012970858) (.w4 139686224535293918 15975034375676547 171599262680026998 54397889250529318)) (.seq (.w4 124204310355183138 104642155983738134 289008308634061442 139832283328614274) (.w4 279296799237115943 209067199007887522 171774805482867730 249604161299485170))) (.seq (.seq (.w4 124205272493397090 104642121607746838 86069793962920586 231165171056315914) (.w4 314200804593176078 94646564491956102 43417538820866611 27092144912269506)) (.seq (.w4 19777377449610730 231165170783822266 139404732217102230 322785293165465082) (.seq (.w4 127018471703645650 314200804422656022 321664597601128326 249602726737681314) (.w4 125614004531172450 138841812230674082 43700315400244626 14148401927883678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 26392138109751198 125329742030114306 53269145949766402 231165136424865234) (.w4 126603182745657366 314199331251889110 147426266444926854 139686245846680558)) (.seq (.w4 67626163853561742 57497523960481630 171774423187398082 59604381539832590) (.w4 55242245221451346 36243380133891222 143065453100862922 291541407356227058))) (.seq (.seq (.w4 26392138224439166 27095791268597114 147422555673793446 140108458311746542) (.w4 104639656219975682 124486592949325338 16118735249672834 125890265351520262)) (.seq (.w4 124914371540755378 139832283328616874 50459067902300034 97042280037420466) (.w4 141093612097184270 125614004531171246 303790928848946618 54398005059062514)))) (.seq (.seq (.seq (.w4 85359853044436118 104645926938151454 121249076501089818 139545512564826206) (.w4 126454611249398218 176978218504749806 94649759867142150 289011486937776670)) (.seq (.w4 322785293165465082 139686224535293918 236652150456224679 141519724360042050) (.w4 85359853028187198 54396776619116410 114211931447953950 249179126955052198))) (.seq (.seq (.w4 147426266412286982 124205122128905198 143206190589218662 291541407356227058) (.w4 26392138224439166 43700315400244602 14148401927883678 125329742020022174)) (.seq (.w4 53269145949766402 231165136424865234 126603182745657366 94650223807112150) (.seq (.w4 193128099783844578 249178534295309318 306709776951086546 161640405013695402) (.w4 919352898952106 3035307245637138 125329742037975062 27100764861828618)))))) (.seq (.seq (.seq (.seq (.w4 43426412296209134 14144609394168742 19071555600187398 124485501973761502) (.w4 126602190609255042 124205126424142806 189929499125288810 142928731394870770)) (.seq (.w4 322820876800303842 314055716016166221 126602675966771778 140670849871055246) (.w4 321518634125299634 122093570347437530 139832283328613866 312094907819331458))) (.seq (.seq (.w4 321518634013893158 314200804422651426 77337553318154118 64109753905809006) (.w4 303790310399611622 322785237161152370 126040232792228602 120545921664492162)) (.seq (.w4 170261443880486498 315183909538038302 103515916750758142 143204184841197010) (.seq (.w4 125890501825727986 142928404977492914 114529394034418402 125893495135085193) (.w4 139832283328619442 83810893667078018 312227868169406562 140670824118422398))))) (.seq (.seq (.seq (.w4 122094038490877802 50739109657610575 83813020475793850 122512814980140570) (.w4 321518634129362378 104077110024020950 142923182298435630 312897179842978530)) (.seq (.w4 127024965637047306 314200804591996410 322785237161545606 44403869573095971) (.w4 297171083013071342 126602130471849218 322791241512985218 314200804422651426))) (.seq (.seq (.w4 64956609986269062 126602903572385746 106195705760124094 125893920434618894) (.w4 122797343688565682 142922765837209098 145737932077212386 117026461237611970)) (.seq (.w4 187359670927691046 6266643098043138 92816380104605850 59183925725431274) (.seq (.w4 209489733607559098 54686046969728494 114780692519652878 18508090158812418) (.w4 138841812315737034 3241756397430 0 0))))))))
def a17 : List (Nat × Nat) := [(1773,1257824460501580229274483925173),(586,1079560188002267551062100951204),(2208,517949695235317765),(1182,1277606108928052839177213288453),(2293,17180811269),(611,9334903784441413263365),(2217,1134970335599796229),(536,8722032888607250653631667965616174),(1209,4393521778351923858894665847857993685579997189),(813,201598515412326570592003306450824347424106674826611844999824236549),(2218,3448366194111630353841403568963589),(595,6133047973438770411989669425674190128660619269),(2184,594267740751253501581648584709),(2053,4575310487671785512965),(672,1223162441632994939591722647726),(754,10206221741786089012812606790996654976107086983665760776422863936717266518549683693254769927361708566195770419567576278736901)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93389135475445241 151084500679461522 174024792993631682 104079219051138570) (.w4 122796716458445386 314200804422651426 92784431125434246 309131643488373490)) (.seq (.w4 321796823349923294 116885750519632134 94655029841300778 145736497589457746) (.w4 125894049344982474 127306908841092018 126039240655310242 139686224535293918))) (.seq (.seq (.w4 106752561132801974 212592254827006939 3730563556252822 74193417601270) (.w4 303791302510837778 124906086479103402 127156876954502230 126598050442191402)) (.seq (.w4 140107788276534554 125893920448253842 126462483910960050 139686224535293918) (.w4 126595512006252443 125474130382357250 119838012141797554 120547296209600518)))) (.seq (.seq (.seq (.w4 305612647933347250 140249586812658218 122803309213716330 68612598891482634) (.w4 303782978905378230 142928731394867726 179127901189513954 304916107274161669)) (.seq (.w4 321518634021229714 142922778753568218 303786131500245730 257482136282898907) (.w4 141943062169717490 84093219943157722 125471819583654358 117167350050398894))) (.seq (.seq (.w4 18508090250695650 138841301294321178 127306909024325114 142927739257949602) (.w4 84939337107710690 142644924250361795 172195149647512322 124905541023500934)) (.seq (.w4 316168324804706306 18229381092811194 118715685751687914 66643532487531542) (.seq (.w4 171774805430044186 124203683273051098 321518634112980246 127300904661224922) (.w4 139832283328614274 71284270260456083 124905541157323686 29204586048192514)))))) (.seq (.seq (.seq (.seq (.w4 153337374349009690 98308741258219034 252979258233916670 142928731394875646) (.w4 124768046312268514 29212461842932694 18510748695339502 142922783047355898)) (.seq (.w4 305650903220953826 88596815295088521 142498689371802710 138841395876531694) (.w4 303790688448089634 142928731394867726 111151694313890530 154037222030773741))) (.seq (.seq (.w4 179089645836771946 111115822759617066 212587852410061834 144893855050176082) (.w4 68752859458505550 189929477636425586 322785237148438498 289008291480145442)) (.seq (.w4 139686224535293918 312374713164139343 117167770957193258 138838642678375102) (.w4 126456518385798618 127016148311810070 314200804591996410 124874803092983686)))) (.seq (.seq (.seq (.w4 64537787283219054 252979206753554694 303783902448787710 154037745843766810) (.w4 104501031933383442 95212688430533534 189929030938986018 322791241512979954)) (.seq (.w4 126039240655310370 139686224535293918 125335080765918031 172193319902839466) (.w4 310115057854776246 303791517286204842 18229381092806174 118715685751688478))) (.seq (.seq (.w4 321518634272758806 139686224535293918 172231249034415578 1340835168066365) (.w4 155027980856659278 307731844846783966 124768020555047866 289008291480150998)) (.seq (.w4 245518225684499246 125611998799009046 172193427293146550 314200804422651426) (.seq (.w4 123077872682766214 150980506600542402 63263461725507725 148412219250778426) (.w4 78746478506249562 311949923746389590 125331198024160402 173463565286315638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138841846687798654 322785237330890234 65518061936382790 245518225728800670) (.w4 125611998799009046 126456462333125050 139686224535293918 123361934135434427)) (.seq (.w4 139126903771041114 61723239267503994 68614763336501006 143065453200213530) (.w4 125470174667673034 139832283328613898 42291766889385858 37093457306912106))) (.seq (.seq (.w4 127166171352728234 139686224535293918 126315596097167671 311949378395511802) (.w4 125330545189131410 299141351937083326 142499410782264506 126597251569487342)) (.seq (.w4 303791195245579510 141375087005074442 124773595397033834 111397469553894358) (.w4 96484368100692306 125611998825612810 172196085969786134 314200804422651426)))) (.seq (.seq (.seq (.w4 70446948285124486 126174978775778918 309130715937312234 29206840905245114) (.w4 153343314292441606 118574901019610638 66644455897894426 124203941042259466)) (.seq (.w4 125893516725392662 126040271445894066 314200804422651426 123924668245053318) (.w4 310819634356233106 322785237164560258 153337760905759642 126459962765778967))) (.seq (.seq (.w4 44271717608653670 289008295771180570 314200804422652166 289049467333447558) (.w4 126598681792155145 103943454974872510 95632693199178094 144892059710193674)) (.seq (.w4 149398004442924002 127300165744267358 138700585213693838 322785262934496534) (.seq (.w4 139832283328613886 108300419035795330 161639820862103226 143204760374939802) (.w4 94929804744106007 276629126288182774 54398773805647542 151084857101192386)))))) (.seq (.seq (.seq (.seq (.w4 111821228141905442 145736497497448122 143063906912898974 57495067302891494) (.w4 117595240622919142 125890239815027974 289010340183221170 310822602361473998)) (.seq (.w4 314200705641418226 141515335026806662 20201973674188475 33569702756419538) (.w4 139123321704095414 314200804422651766 303791719238668166 124904527407387723))) (.seq (.seq (.w4 68192048363405886 125469371456231002 122372120177872390 54960022933673034) (.w4 276765513001797130 64531959053487634 315190734240024162 117308285266105342)) (.seq (.w4 126456509778168782 310819574399566342 125614004531171250 126040271629127162) (.seq (.w4 139686224535293918 84908337072115154 144896114151066686 307444911069401586) (.w4 89439492157804042 43277342740386814 287037700517596698 189929031101910542))))) (.seq (.seq (.seq (.w4 321518634112978914 314200804409942998 276798562761772934 117871239524065533) (.w4 69176144612271062 139404216717086190 143064018629365634 302627655340204770)) (.seq (.w4 124907417936397926 144894538018660022 322785237161152370 156011953438002706) (.w4 171631027113363162 189932733157148574 303785701988962274 142928731394867718))) (.seq (.seq (.w4 225149059881706210 94929194757067965 276629126288182774 151225938192566734) (.w4 299141352082313414 117590778150068990 127024854026620166 126594202142441990)) (.seq (.w4 139263990540078358 322785237330890234 124626153463418366 96477393113517586) (.seq (.w4 54961534858102282 143065453229316930 314200804409544138 318531897762320262) (.w4 127016148070237194 41394430 0 0))))))))
def a18 : List (Nat × Nat) := [(1223,76469649909956378144137221),(1072,2125835378594881741),(854,37820904767889811656105277730711527424952577875988),(2125,74957644004128862159183877),(723,981880384600825861),(2053,347128228234027585699532744517719845650571),(1966,9408821357977478782981),(1810,9408821365126653173765),(315,326708294684774343068968583359609967034373)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126602130471060717 254809081707831938 124209279684251154 125893516725392662) (.w4 142922765868671922 101827835710350050 51870781880049339 26247556611376102)) (.seq (.w4 287034887314014946 126462118750388986 125893916154990478 139832283328619442) (.w4 29951751271288706 66641015533279077 54396716593514150 143064894854472466))) (.seq (.seq (.w4 93388838109546086 67063446919775754 70863084335471038 85501784455319018) (.w4 243410221591236030 125614004531171250 44544607032249810 321800078996342950)) (.seq (.w4 101828252219810338 51298820994171454 276770121474449962 139832283328613886) (.w4 40752961697320834 139826931667507514 44579958830075298 44547244087647913)))) (.seq (.seq (.seq (.w4 125333272514070494 299707909624365506 20197343560009046 118993552846949918) (.w4 124906086478448806 140254727875404322 138841322702704550 321518634129233174)) (.seq (.w4 122093570347437530 101832019021071186 139832283328613886 321377930020360066) (.w4 231870855485261790 123219495777015154 141234371020268330 125614004544802250))) (.seq (.seq (.w4 322785237161545694 314199258243730898 57495087767719814 94368246221703758) (.w4 43277260971385162 66923521308691902 49610044153333282 211117059017378)) (.seq (.w4 34833595802257482 149398004442925630 140111597921701982 189929473341460378) (.seq (.w4 321518634112978914 101832019021071186 139832283328613886 303783416103669634) (.w4 125893546947576326 139832283328619442 297133571815575426 50739603547824094)))))) (.seq (.seq (.seq (.seq (.w4 139685803430715066 101863024539799518 34974629508744449 126738607432600506) (.w4 138701087724867470 127019287950593498 139832283328614274 276480253199487238)) (.seq (.w4 246220238064911702 32440972483305146 140952883243459002 124773595397033898) (.w4 314200804410991574 47886921606696838 48067472495550230 71388833711294))) (.seq (.seq (.w4 140389920404740950 124768089262985114 118856689528544278 142927988548898330) (.w4 184194450770305762 318988176816411261 70375191543986 138841812237223106)) (.seq (.w4 27236511615094646 29344636352400890 312089256745439494 139832283328613842) (.seq (.w4 139691026251719638 218217154489517247 211267299648362 47781844072857602) (.w4 31877936652951218 140530666483286826 139263981844238246 153334324755500922))))) (.seq (.seq (.seq (.w4 127019210458991886 18657567830516390 321518634272758806 139686224535293918) (.w4 31882661334909835 321518634021356050 127019171796550554 322785696885575646)) (.seq (.w4 297174926981931686 51159096027877250 33041864191187798 144892914506469493) (.w4 95492479704831462 54959649265223182 81559867806254610 70018801046980866))) (.seq (.seq (.w4 126174978801076414 121949748794294950 209632317986243490 28500236919574026) (.w4 138841322702179734 189929499125419894 321518634112978914 139686224535293918)) (.seq (.w4 101827277534989786 33011386112380314 127157310748691850 127019171796553990) (.seq (.w4 297174926891360934 314200804591996410 322785237161545606 297698600533166926) (.w4 54397188997319322 119560316903949842 119284150537096522 138700585213300254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 314200804409546006 122515752577208198 51721046301409526 322785237174260202) (.w4 69320070169136447 124204662735570722 124906279792874774 139832283325599710)) (.seq (.w4 41030507772418291 224691083100885094 126455255475883470 8655808808687562) (.w4 33145179622801562 124904527358398778 33426293836940670 51300392908161594))) (.seq (.seq (.w4 33007865199395358 140952874653129558 124768020543901614 127019322124739542) (.w4 315185283927188134 139691769162695430 39058920361234398 194155191725166854)) (.seq (.w4 94929194738976690 305999986354621778 312226699918380406 125469431567158750) (.w4 37366672916549130 101827277411257802 321518634021364478 124491832658562354)))) (.seq (.seq (.seq (.w4 139832283328614274 153622709204521222 58759656000261614 92256303419032386) (.w4 126742554415534790 125612574368271818 142923182298172238 58797765257536226)) (.seq (.w4 256643883240195769 125471308475729270 301952850465852902 303782180009476366) (.w4 125612574368271818 314200804591996410 10241759816781702 256503145751840441))) (.seq (.seq (.w4 301991831584441718 260296297661007629 47924952452896222 82407251915245290) (.w4 43137038878443214 33848850024567098 502109612998678 296889431800086614)) (.seq (.w4 36530717684212322 140952883229032990 322785237163118506 312089256750026106) (.seq (.w4 125188106986917330 125890514703556918 314200804422656946 57641215545151366) (.w4 69181815021445511 117307413389577702 189929030903991222 10206575615217138)))))) (.seq (.seq (.seq (.seq (.w4 315185404360986138 118862620886106886 139832283328613870 57499717847584642) (.w4 306037536204201674 143065453087231470 27242322670849522 127019210640002554)) (.seq (.w4 142923182295818918 263927315648684770 104359770447218210 144890999013967942) (.w4 105628645564418622 126735901551956122 143204760412687818 127018690950139378))) (.seq (.seq (.w4 139832283328614274 100560403704874631 151121489010036758 124914049318064869) (.w4 142928731394867974 258926057086984930 121388443844937829 19070795365648487)) (.seq (.w4 139121315900498602 142928731394871158 124768046312268514 126279781367751638) (.seq (.w4 73081047159690 126456058768460994 151929187546630206 141375117183225902) (.w4 105486550832058218 322785009516612430 139686319022607898 139832283327305086))))) (.seq (.seq (.seq (.w4 76072359930696982 126422086514314370 74523684880452790 102672634308266570) (.w4 55241785662180234 143203312921019930 64250342168530418 122798069355708706)) (.seq (.w4 125890514703550086 312089742097327026 123506485550583250 139832283328744754) (.w4 75473651153310998 139685816511564242 121390351049101278 92683535891401654))) (.seq (.seq (.w4 121392257792284178 306037351503825846 141517452402036150 56791324026017046) (.w4 312229843908627586 58758212833314930 312089256746623742 321518634021359058)) (.seq (.w4 139686224535293918 51158739620825934 175992922845545398 28362042107694598) (.seq (.w4 76071681322853034 306037476048834474 117308577141951414 315181916611610402) (.w4 3203 0 0 0))))))))
def a19 : List (Nat × Nat) := [(212,6862760821299823894533),(360,9371810749300101996549),(723,119858445312005),(1966,76773246423930285970669573),(230,628948499814667687990091063301),(226,6456923438980125827077),(234,5152048986737113537285275550875680),(866,306290354267895391986858655708746640261125),(844,981853445961809925),(1596,24848215330345186728308822714789768410376559525893),(265,42206538597371488024703224654934048773),(349,329433378594914355131760385420131717750814),(456,628939431026346152758383738885),(72,596752991185517896224022470661),(2145,22107899801187117619195332831385480124058672701470),(2174,8043343429317066735621),(417,65892249964611969854480389),(1073,599230687088252230440244723858),(1839,4393521780512284482466996616482095189178302469),(537,1064701280347497220311188906123),(714,321786216997210787728379641146543425315033827890159621),(738,141150132846493168910737413),(2218,4795007345744886548305769556638215478719234053),(800,3359422557825774392828593091769590967110113541714411487237)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 321518634021358721 312089256936541490 139832283328613842 51158739620827010) (.w4 175992922845545398 139686271618715142 124768050769629150 18656158055506902)) (.seq (.w4 49753006500679134 120964736841222150 139263990396428970 321518634112980246) (.w4 127159539920080346 314200804593175814 281372493552357254 119981605850384338))) (.seq (.seq (.w4 54396768029973694 100559252635321874 54821952642419606 125612578591278618) (.w4 101826792188087674 64250243568045542 127015894926427782 27242322691957414)) (.seq (.w4 142922546824154618 103939056958771074 139832283328744906 94930267449693462) (.w4 123779203091336670 317154767123585390 126454293318541942 142780456190808850)))) (.seq (.seq (.seq (.w4 141234371071118710 125614004544802250 127018690950139354 315185283927188134) (.w4 139691769162695430 139832283328613682 70447699732046330 142922580972865686)) (.seq (.w4 276594028829151206 28368282728727070 145736854137933322 103939873008322058) (.w4 189929490535222730 306037476034154466 125189103399144866 58759862150177078))) (.seq (.seq (.w4 312089256645436374 125890514703551954 314200804403258290 276587569272131462) (.w4 244531968103220006 57493022927556062 58761648807152566 315185481389253114)) (.seq (.w4 139122797573251750 125893516769038198 139832283328619442 101833423448772482) (.seq (.w4 262651650212695506 25825494587218558 322359223633250370 141234349611885370) (.w4 105204977084207026 65515622416714574 143065453200213530 314200804409544138)))))) (.seq (.seq (.seq (.seq (.w4 303334310604246918 83531549893657630 204704689088956722 69456632944857922) (.w4 39060290463403502 90288989421373342 169097752314973714 120543413430328130)) (.seq (.w4 143204760412687818 118856577866075634 127159913611987110 322781741045976374) (.w4 105205720114335710 314200843044457294 301820955259408262 142928731394870762))) (.seq (.seq (.w4 322398664335237858 48915354895976961 3025862442811966 87898050052030534) (.w4 101827380430440374 90286730293217446 184720047422768650 39062145640237870)) (.seq (.w4 124206629689429522 117731588493086690 142919230927872982 123501408917070562) (.w4 30054966963965234 2329527984393738 245379494170532738 54961856891651738)))) (.seq (.seq (.seq (.w4 139122797776540358 125612574368272246 124914358632779226 126603221392756998) (.w4 139832283328610594 211987657643331458 42441378876560262 774307444753834)) (.seq (.w4 1055602032443394 5422260953752166 317301117845446338 140249182898422878) (.w4 138841765068476334 143065453101256562 127160089657675226 153343331297987894))) (.seq (.seq (.w4 10207331529461010 139686224535293918 64114341118446898 276904837384308354) (.w4 59465907506055238 121389917141667690 153337305646827686 10207331529461010)) (.seq (.w4 139686224535293918 277080037706370354 74522288997736093 275813997345442378) (.seq (.w4 151369415817370853 90146967941878594 63545920263358366 245518208491915782) (.w4 147426266668012302 125751628085266758 18792283659242982 303782154507460978))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105205672997621098 124205122128908334 143065453100863334 121395895676505586) (.w4 118995923783846734 117731588492436426 142919230927872982 118857071801344738)) (.seq (.w4 58619120423571459 314200804422651374 9367492304670598 100699766886827650) (.w4 126735862809298006 144190489735270682 189929030960489418 118856577844710898))) (.seq (.seq (.w4 126603221392756998 139832283328610594 238482832027127682 241156896882100294) (.w4 112521952119823810 54678208641305478 57915325498459830 189929030975169470)) (.seq (.w4 153337292556537330 10207331529461010 314199339838803934 123221045432782726) (.w4 236087418074897022 125188218654491678 70869913402416250 123500953632573030)))) (.seq (.seq (.seq (.w4 90286760350387742 193023499002644186 54959988645760998 169099959913356098) (.w4 123641476403105074 126595748137208814 54398327347413282 156010716463174414)) (.seq (.w4 139686318848943038 94930543481392586 107492042875282146 9644347190218213) (.w4 107456897314914562 105204457320158574 171634128071233582 189929030932571070))) (.seq (.seq (.w4 125893516725522402 77901826999395250 126603221392756998 139832283328610594) (.w4 279719577705746306 59463249115548166 189929031004000594 322361594459262946)) (.seq (.w4 322785022425894366 87187713819741490 321941404831780362 126596478483893754) (.seq (.w4 139832283328610594 277608523725901698 125186298945281726 59463343384368150) (.w4 27518038119090606 322362947281945362 153343318417149954 125893473752123558)))))) (.seq (.seq (.seq (.seq (.w4 101827277534995378 142919230927867186 321976451870171874 26815647640125841) (.w4 19356900344792554 43281014785510878 314200804591996410 288274909723955078)) (.seq (.w4 127125537637859786 321097095950177158 41730093421757734 140676390432342022) (.w4 322785237330890234 139685833434533302 46412454127800286 143906841465659141))) (.seq (.seq (.w4 125751473713519158 126737928680571418 64530301167539222 125330583899801662) (.w4 26811335518391818 189929477636427154 125891004153270242 141515407936136114)) (.seq (.w4 127024931290941022 139832283328614274 151367589390421370 55241961792149934) (.seq (.w4 81877738327181406 140949726333175113 246787013742137258 322501812148045346) (.w4 71151336893386218 81842704233205222 82829919743056930 122796179561188726))))) (.seq (.seq (.seq (.w4 147432318282699066 16255383960879682 355681306477994 70383777153030) (.w4 50174428621111834 310964975977825678 140108488301283390 138700585214480282)) (.seq (.w4 189929499125419894 124767616818679778 321518634036306902 321940881106077838) (.w4 10207331341897010 139686224535293918 71152061464021838 20337269573619174))) (.seq (.seq (.w4 355681458521434 49892017371414534 310964975983461762 173459772640792782) (.w4 127160179895244158 117452896636838786 43286628292954598 306317495199403514)) (.seq (.w4 121389711106182682 169099199677271566 54960310777876526 143065453048699714) (.seq (.w4 314200804409544138 289815995529367430 44122759640842242 76073292121967938) (.w4 70878218 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1250,30242391360414734328555622745441042437),(2253,735049960370397964559999220757163658059916),(2290,47152793000978441889259525),(2287,1085487365353267205),(2176,43525941710121163741839365),(1024,156559878614222351255314437),(329,39880754663359834571297252904005738501),(527,4868211625904935220437633968087045),(163,931005867666333555385958850585),(588,981861143214448645),(540,3138743200946114113762253082257833007652412352739800637445)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 54398906978732145 43279305417364166 118856578049707546 189929030975032786) (.w4 321518634112978914 139686224535293918 308535387321208282 194851879697056578)) (.seq (.w4 153337262681427298 118012260211827130 118293722585173498 314200804411122646) (.w4 153026660155854726 95634935172106842 98591032520149914 149398004442925630))) (.seq (.seq (.w4 19220492016226990 118011994024250894 125612574368271818 127306909024325114) (.w4 314200804422651186 297597469228240774 263956601995070942 54959674979846746)) (.seq (.w4 95634046063017998 74523736374576102 92257922730101658 149397407449420274) (.w4 124205122128907682 143204760412688230 322791241512979954 139685584411102030)))) (.seq (.seq (.seq (.w4 106085149190459358 321518634014024301 139686224535293918 61012817285384795) (.w4 71152075627762690 240874747523567118 305474397401850310 127301316807167902)) (.seq (.w4 51298820953804082 185706953554462854 125195807862097206 119840816751779142) (.w4 121390320732807786 492635025509198 123501825435043258 634605340921306))) (.seq (.seq (.w4 277467839094523326 142922155800724490 304243528337400546 301109524993219005) (.w4 125891433589049018 98590422471222194 139685584411102698 60204727986622430)) (.seq (.w4 299702317829267889 6966782816882154 55811697817223438 1480086777957862) (.seq (.w4 185706953524973022 1760651015292246 633320956691006 51026799194472462) (.w4 44122768163014078 126735218812060758 138841765068475334 321518634112980246)))))) (.seq (.seq (.seq (.seq (.w4 101827277534989786 277467838938287542 139686224535293918 41170222919098823) (.w4 199214178910935090 38352234740261022 161355532595037110 139967115131165526)) (.seq (.w4 125893916154728334 123506996655498162 139832283328613902 38390829352161154) (.w4 70440283581648365 125614004531170658 32449120135482910 118575197520857934))) (.seq (.seq (.w4 94937286513856034 142923182463192602 236342643376988898 18651391668721038) (.w4 124201024764449998 143065453101387638 321518634021227146 125189824920356470)) (.seq (.w4 277467065731588406 304207957398457870 142928770043022882 194186812443534050) (.w4 282532369836738681 18653521001814590 126317653422706166 123920228254682634)))) (.seq (.seq (.seq (.w4 11753145840633246 58197079772037126 124768093558083054 299141352015465850) (.w4 77338147065103258 321518634021227342 304207957398457870 142928770043022882)) (.seq (.w4 277503405549888226 212431243125401 71934274634966 29353342180987370) (.w4 301956105959972558 321518634127003542 118575197360033242 118856693997309466))) (.seq (.seq (.w4 139832283328619478 301992145041690498 16115776161390685 50595133532733842) (.w4 124905103172240874 141093624932409734 139545469703753646 121389891494415866)) (.seq (.w4 118575197405252430 118856693997309466 139832283328619478 218221809286483842) (.seq (.w4 28500236893094658 58766347474243050 126602585765253418 153342777253236010) (.w4 138701083429638030 322791241512980330 139685584411102030 304243532794761182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54398189750129705 290556219132545382 41026423155134578 125750142065379330) (.w4 23855942842910910 41730093423595014 219444942013306 314063056296677690)) (.seq (.w4 140670944359678722 139545469703753650 121389891311964134 127159750376492470) (.w4 125189232267953162 125890269879804214 116745313679385522 127306908834008590))) (.seq (.seq (.w4 142922778535333170 101827835710350050 108300092815942086 64530966725205326) (.w4 104499855092685606 143203025325068334 27101756068694482 126461023622603486)) (.seq (.w4 124767616862195146 19214096786722170 321518634105114126 304207648168676294) (.w4 139685584411108310 274970135216852958 75371056131540897 124204662491121598)))) (.seq (.seq (.seq (.w4 314200804409544678 88879428435775366 313780309959150047 72130305769538650) (.w4 25406954365324638 38500943726580594 492600547410650 33991915221352454)) (.seq (.w4 276620553448391618 140530662188065370 139123240061177774 101827277350571894) (.w4 106049565127675422 19219938126007782 122093333932477978 117167822634943214))) (.seq (.seq (.w4 118856694014616006 314200804591996410 245486736124219270 200904858703693338) (.w4 69176841415100006 155165724650675011 124913581149323846 205548761809886018)) (.seq (.w4 189929477636427698 122374353650782178 69175484177387014 175993094741102058) (.seq (.w4 38922520610147814 116742333136707894 117167822634943214 116886360417046390) (.w4 118856694014616006 314200804591996410 33678937863294854 23433412464410634)))))) (.seq (.seq (.seq (.seq (.w4 124768097839157562 314200804410467286 23477247000252294 63686662116416741) (.w4 69174346261792274 189929030960880450 62280107548020706 23435306540928494)) (.seq (.w4 28080983778460398 299141352128713610 321518634013893050 126596933559848474) (.w4 127306909008203010 139832283328613682 246792447082991490 183453616251012642))) (.seq (.seq (.w4 124908358535809158 296894972606352758 140671408138556354 143204760412687818) (.w4 126737215785864690 125471205456546758 26388994255422246 175993086151953950)) (.seq (.w4 303790997684559494 127025395210715682 117167822487620858 118856694014616006) (.w4 139686224535293918 62950273955466594 53273745811244594 54395045750966966)))) (.seq (.seq (.seq (.w4 23861277090975222 273102094845549250 140250338132689858 124768149438139850) (.w4 125469371505774006 26388994255422246 175993086151953950 303790997684559494)) (.seq (.w4 127025395210715682 117167822487620858 118856694014616006 139686224535293918) (.w4 273071344069971298 310687065801162766 120547089827433950 175993094741105474))) (.seq (.seq (.w4 299141352128709358 19213903701282322 116745313678986778 125893963552066818) (.w4 118856694014616498 139832283328614274 168261092750827975 139123244290344938)) (.seq (.w4 117026844467203450 118434472676893114 125893310552286166 139832283328619442) (.seq (.w4 304208344111848470 27095688128268251 118715879032951470 118153002086240518) (.w4 118434472676893114 125893310552286166 71328310871663538 0))))))))
def a21 : List (Nat × Nat) := [(844,119855156977669),(2287,76775976582587242173292549),(662,14130723936546372853765),(272,345758788778890723962248825188961233371141),(1679,323983377029887560166262128383149951033486),(166,58035080714367516681830405),(2161,119854485741573),(502,981873239721402373),(506,557138909891492227735429324805)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 297174926996211689 32969933405228930 117027901050523018 19219937957449246) (.w4 127306908835188250 142928731394870578 297174926996218594 228737325895716738)) (.seq (.w4 93384561396358594 67063446919775754 121949856263642242 308852230067521126) (.w4 189929486239993290 101827277351358434 19219937938967806 127306908835188250))) (.seq (.seq (.w4 142928731394870578 297174926996218594 71287216774778754 248758442430138330) (.w4 67033821390901958 57919259859944994 94791060078397226 155974089988703846)) (.seq (.w4 71005921957323498 124908251119028870 126743533683279834 19219937913805726) (.w4 252979249642671642 118856693997314302 138841322666003834 125893516769038194)))) (.seq (.seq (.seq (.w4 139832283328619442 258010109310603138 124907413641962218 117028476578243146) (.w4 27241974802222374 138841322685006266 125893516769038194 139832283328619442)) (.seq (.w4 139689677510747094 104360722860445110 314484878015144722 125614004531171374) (.w4 123501409022447582 57634894236814046 125441884805079778 78196551385922))) (.seq (.seq (.w4 153335042180320766 127306582425668878 122521834237005790 119982477786815510) (.w4 228104551594527366 127019463761527449 228068714204826014 154326530855077562)) (.seq (.w4 124203726187733738 125893516725523734 139832283328619442 122515731067118550) (.seq (.w4 120545427740236822 308853818336316722 214905240097566 19071555600195834) (.w4 321518634125561706 322785696885575646 123501409022446414 124906688019206943)))))) (.seq (.seq (.seq (.seq (.w4 142923182290572062 118891672057881314 126034250015641097 122372137358000938) (.w4 153334080109085610 124204447797546522 142928731394870770 252979382978285018)) (.seq (.w4 118854563525234562 246192592524616418 126030422999373310 54681193640173966) (.w4 228068976144223502 142926459358487206 252979374388350426 64672554653781890))) (.seq (.seq (.w4 118854563505048134 71039414188581602 5422793695238457 50880431051571206) (.w4 97042275759622922 93382289239777950 55241124302622982 66642604608130302)) (.seq (.w4 126461904092727154 26388753685879606 140247799872687506 124205143604662174) (.w4 125893516769038186 322785237164565426 97886692115029014 118855632917302626)))) (.seq (.seq (.seq (.w4 118892260630793038 127020262902014537 303790933253754110 118856620717318766) (.w4 125893929038318946 139832283328619442 139689677491217366 29071784407567798)) (.seq (.w4 276623233752700186 301821024924401670 139122819040478698 97892773774823286) (.w4 118856633609685838 314200804591996410 123501409022447494 68472256349899487))) (.seq (.seq (.w4 78746028559763802 65234860312561270 125471325719695314 28925288357626522) (.w4 153334500851385154 322785237140442398 125327560275725134 142928731394870578)) (.seq (.w4 139689677526606562 118193576624459190 57355785792591277 59889215152132110) (.seq (.w4 70300151699677538 125471325719693118 29344649051833130 117588531748209578) (.w4 124204439389277722 124767616818550038 27095713962206166 321518634106686954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123501409022447582 314199429991304530 126983387375013766 142922490799661734) (.w4 252985485956424418 32971329101303682 303784855882105662 125327560462241242)) (.seq (.w4 142928731394870578 139689677526606562 118891564696276406 127016556161076769) (.w4 118853365132234238 321518634111015958 139686224535293918 68337032561927126))) (.seq (.seq (.w4 54678174319845126 69321040649324214 125471325662283382 28500236919574026) (.w4 126034786833337802 19214543456895494 57635108981771618 321518634013756894)) (.seq (.w4 139686224535293918 67064718235306651 125189825132829822 120823440852058682) (.w4 95497899929174018 101833423448772870 18229350902599158 57632587862837898)))) (.seq (.seq (.seq (.w4 123506214869738238 321518634013756894 139686224535293918 201467400419312679) (.w4 256636775056737986 10063020444290542 18651554855193962 127018480213102078)) (.seq (.w4 19073741509296674 314200804591996410 201430838502559622 21427895768648478) (.w4 70723099235186 125468349220455350 49754556887925306 54396703620269974))) (.seq (.seq (.w4 61011545941411370 125188145762207418 117308577056497974 140536000755729446) (.w4 189929473357451178 101833423448772082 15555231347319038 18229350902599158)) (.seq (.w4 124905107296684682 142928731394867742 37405254873059202 212431243125401) (.seq (.w4 71934274634966 38360541435725214 141093625026773826 15555231348494254) (.w4 118009374094330786 153334685433531902 322782569975319802 321518634013888026)))))) (.seq (.seq (.seq (.seq (.w4 139832283328614274 149076660323033342 57641134788380986 150950596453274658) (.w4 63827404049552898 54538617959549482 55522599212222174 61011545947047442)) (.seq (.w4 125476466742724282 299141351924629946 118011951053865882 94928576328043234) (.w4 125752792105029146 18648273423106594 143065453101387210 142928731394870770))) (.seq (.seq (.w4 322785692428215010 123506214969609038 50880383979258375 126312623843642870) (.w4 126453515933515782 194860486696178598 125893993464922882 122521834237010866)) (.seq (.w4 69739306125821014 303791693631262182 94931205006230022 127017943442065014) (.seq (.w4 139832283328614274 54679355433322647 256503712638110278 94929796096919142) (.w4 189929030955894718 125189103392198130 18234775728759094 104782889158910206))))) (.seq (.seq (.seq (.w4 142923182298435098 77380284861063906 16115776161390685 161355536868376978) (.w4 77339061923546602 139263981843844474 142928731394871166 124768046312268514)) (.seq (.w4 153334685433537494 273631223008141566 121249201002973558 297879791422474102) (.w4 16115776035163650 65235229730996798 69735431922582270 309274489821667922))) (.seq (.seq (.w4 29206840664982954 126040241551516290 139545469705455766 322785237330890234) (.w4 153337378475150158 321946133682392606 123506214872228282 139832283328613870)) (.seq (.w4 194860468342067074 77344572190032642 314200804591996410 123506214985338758) (.seq (.w4 153334050044317082 29353200253438103 153343318419245206 314200804591996410) (.w4 123506214985338758 72060314 0 0))))))))
def a22 : List (Nat × Nat) := [(1767,5132048860713007807408567873675410),(723,14630674437),(831,140202832977925),(877,123702776291333),(678,47455024410818612837097477),(142,1025091429629757422417537638545),(129,517957392219381765),(549,628911020900488190214279528453)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 77370990704527509 54398189750129705 290556219132545382 72129408081662066) (.w4 125750197944780934 41730093423593662 32721472602702502 240874910787247702)) (.seq (.w4 23442367558522694 139264037659673346 124767616818679678 125189876499680666) (.w4 39196500864737590 116886360578002430 138841417361066134 123506215154683386))) (.seq (.seq (.w4 314200804309541306 62813681011986310 41026736710288946 37507814394236406) (.w4 32721472597983910 38920313108373326 124768042016771998 299141351991086490)) (.seq (.w4 312368051586927862 322783789736332826 321518634125299234 18234775543947518) (.w4 314200804584787434 318806784259198854 54397640036131546 88455562340271658)))) (.seq (.seq (.seq (.w4 5424932593502675 296885763898015758 88461317650712042 38914738133993166) (.w4 140248766254483250 125612578663239114 299141351977323342 312370701584370934)) (.seq (.w4 322783789736332826 321518634125299234 18234775543947518 314200804584787434) (.w4 155418905400119174 634493410416158 309412392530542598 313783762992694054))) (.seq (.seq (.w4 125893963399103578 18234775545127858 77338816939885578 142923182298440662) (.w4 123506214985474786 95354280739114891 54398580621773670 67063446919251490)) (.seq (.w4 61293819881523878 143064018512447406 86661825114868450 91974055499732425) (.seq (.w4 97463693592300062 191193563769377919 92537718400162878 140249539440216774) (.w4 125612578663239114 139686224535293918 116468665225808718 68892669196438366)))))) (.seq (.seq (.seq (.seq (.w4 105910222460258202 92537858998505686 54678178616512630 191195110133533922) (.w4 189929030974769062 142922752816517090 89022094369165186 98033511251643166)) (.seq (.w4 68930452264651598 116181929999013493 95634046113875490 143204184882087846) (.w4 98027923527634418 322784859204559586 68928901583670046 303502079476964337))) (.seq (.seq (.w4 69737768462132046 296894972424031734 120402907964702734 89019105053837222) (.w4 310819548456485530 189929030975033234 122521795583348210 127019146034487738)) (.seq (.w4 100138608063352058 139832283328613870 172298676593954690 97044036714303702) (.w4 97464260654598486 65234881785956722 102108600892754390 151647605189839574)))) (.seq (.seq (.seq (.w4 142923444312803910 97288296856227858 92396250697238034 114916478126069050) (.w4 85077497536776758 142498697759626366 125470526762585610 116750875660324746)) (.seq (.w4 127300049734143098 125614004531171218 139686224535293918 297170954116080598) (.w4 77370990704528822 63545920333088517 148694991224112650 57495787845554298))) (.seq (.seq (.w4 120543696789112674 28077131355948899 273245692910044086 199079166728148538) (.w4 54678603813031138 100136834119305058 189929554961698150 98168145603005938)) (.seq (.w4 23434662368447310 299141351986761246 307585657309170950 27242322592997818) (.seq (.w4 139691769162696854 314200804407582974 195277075915181958 257761575476076214) (.w4 150243391399464458 91693765864003018 139263990434434990 101827990499560922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 307585657291476386 125890514577722814 139832283328619442 123506214927273858) (.w4 126420742197412358 92538710591738598 97322002707843026 107876953469945418)) (.seq (.w4 101826568681755926 122515864138090190 322785009676783078 18234775715384858) (.w4 125892043443741438 125471239979344818 139832283328613734 111678157416664962))) (.seq (.seq (.w4 143203364515154498 126312774377310927 63122913235242462 63686662116411142) (.w4 141516082264868370 139123287274623098 98168205733334902 127157035898178382)) (.seq (.w4 117313825613745562 303791255384302550 77336081220960774 123506215154683386) (.w4 314200804404956654 276587642286575494 82405611333157682 150942886907676626)))) (.seq (.seq (.seq (.w4 139263990362081978 23434662570036698 299141351986761246 27242322592997818) (.w4 139691769162696854 314200804407582974 148728878590660486 28362450116087305)) (.seq (.w4 103516123088618298 148690825138868514 125612578617364406 180077393869213146) (.w4 117307941408932614 77344636620579798 123506215154683386 139832283328614274))) (.seq (.seq (.w4 276620051090410447 124905635746226814 66502988061541986 139263990432073230) (.w4 322785237148439830 101826568677035426 122515864138090190 18234775707520486)) (.seq (.w4 125892043443741438 314200804422656946 123506214891753350 78745139693527603) (.seq (.w4 28781681922215434 139832283328614274 208509128250655539 244250072116956670) (.w4 33569702756286470 309419810020328374 91695058567897714 308005661931145486)))))) (.seq (.seq (.seq (.seq (.w4 114352707674770382 140248590197394426 139263990432075674 122796566133673434) (.w4 127157036134632802 299141351986758406 307585657309170950 303791680585009302)) (.seq (.w4 142922688535396870 120721843522052834 93388839188762741 55241124241016350) (.w4 70445566172661606 276623345234282086 139122797660278166 124767616862195574))) (.seq (.seq (.w4 180077393869212390 122515864138090190 322785009676783078 18234775715384858) (.w4 125892043443741438 123506214985343922 117344148258885598 309412152028365749)) (.seq (.w4 125471329923302098 141233743969060658 314200804422651826 101833423448772486) (.seq (.w4 224690022381290279 211194298435050 16255671679385614 307585657140216274) (.w4 29347505138372094 303782875811352074 117309376211652058 123506215148782374))))) (.seq (.seq (.seq (.w4 321518634068017926 139832283328610822 300413807954857858 57634116807100070) (.w4 311102565320821386 249035430286790134 209632317899082122 33006787189080898)) (.seq (.w4 28362183901644194 180077492650053054 77336081213891326 140670858397163962) (.w4 139545469703753162 321518634112980246 139686224535293918 297170314371730906))) (.seq (.seq (.w4 54681398694612406 199359473412542494 69456632764636282 85648134595512102) (.w4 319411557517689682 125614004544802250 98168076882349474 101827401848391606)) (.seq (.w4 126603221392756998 124906279792869894 139832283325599710 297455538671625079) (.seq (.w4 2885743715618314 633333777506594 15974205307158530 138847279803734950) (.w4 321518634125954934 319442683305070042 0 0))))))))
def a23 : List (Nat × Nat) := [(752,42374051300572532599315565579821400198),(472,90059659352145237263091755320375132294),(129,63227220729861),(2269,12907278363780416349763514060312761177844458991379525492932613)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117730587931648885 142919475741008854 319443177079775970 279718685232269833) (.w4 20199650096914694 161355536876375446 36530842238259474 153337374102463350)) (.seq (.w4 127019176053378358 124205147935933646 143065453101256562 124773595397033458) (.w4 126597139886187478 101826568847688198 139832283328613870 305474593752715138))) (.seq (.seq (.w4 322785314451295490 18229368180121854 139686224535293918 121246263483343339) (.w4 310124876268376554 153756902292786514 43280653986894086 125893452444406782)) (.seq (.w4 303785547538965426 142919475741008854 310154502848324322 236089187658041877) (.w4 126315755123317994 161364169843475286 322785237162992170 123506214891752270)))) (.seq (.seq (.seq (.w4 18229368131096838 139686224535293918 30611320705294191 311813609152417142) (.w4 66640886561573470 25406974689511282 93381348843392350 16123520062006098)) (.seq (.w4 211722584392082 57634164261193138 127165784805804682 117729286384455942) (.w4 153759483492240922 120544654800524286 124205147899760542 189929499125288810))) (.seq (.seq (.w4 322791241512979954 126597139886181198 139832283328610822 153303002799476610) (.w4 118574926798070334 297177057469206010 125327289696587190 139686224535293918)) (.seq (.w4 299282716566135407 73960344066400454 55522599212223326 61011545947047442) (.seq (.w4 55804585521120954 125752766333520026 323068571892778126 119841851881227438) (.w4 321937019645788162 51581867930231402 321093771823351014 125612445458043142)))))) (.seq (.seq (.seq (.seq (.w4 322785237330890234 126597118229418002 127016693606449670 314200804422656622) (.w4 308465159213354886 321518634036302845 139686224535293918 308429051262833663)) (.seq (.w4 180077501257687974 322786122083536410 18229368180121854 139686224535293918) (.w4 93242396888375738 120545535283372606 127306380554341634 126597139886187478))) (.seq (.seq (.w4 139832283328610822 57637521872752514 306317494981168614 124069478458656038) (.w4 18229368180121854 27518029426396562 125327551689459506 153764976999596818)) (.seq (.w4 314200804591996410 307479335223234438 5422793695238457 319412369196908550) (.w4 138841825212960082 27658741144945402 125894375868539370 127159913611994034)))) (.seq (.seq (.seq (.w4 126602753249971510 314200804593172998 144160121080057734 124906146860171270) (.w4 307444919629849462 303786561151238594 124773595397033886 126597139886187478)) (.seq (.w4 139832283328610822 54678551257517954 279717628648690158 2754015774083030) (.w4 42010142422009258 41632962804778142 126456483785803733 297458222933803790))) (.seq (.seq (.w4 2462912507479426 125894607807909270 101833423448777650 314200804309536270) (.w4 153759414862548870 123506215155467350 87892714369421574 27518008054318886)) (.seq (.w4 2753458727490890 211121283728770 125187277987579322 139263990341505926) (.seq (.w4 121529928903101946 39058284531880210 126035100489286670 124767552537568186) (.w4 18229368365714706 139686224535293918 70580690193777835 20197343831990966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123506215154683386 314200804309536270 153759414862548870 126171998121132111) (.w4 352464620685270 47922353928996234 276478879626102106 125187960921457862)) (.seq (.w4 297598612621688846 140530666391798026 141375117184012198 124063894996978510) (.w4 153343331296546334 321518634139189782 123506215154945534 126603221392756186))) (.seq (.seq (.w4 139832283328610822 70584584577060738 355702767946114 299845039360909942) (.w4 40603897228363558 47926039259057646 48204155572788914 140530666354967746)) (.seq (.w4 124768097853050790 127160106855893838 120542232190848310 153337262673699786) (.w4 18229368365714706 125890965395407298 139832283328619442 126418023510249346)))) (.seq (.seq (.seq (.w4 140252923768277422 126597607892520878 139832283328610822 120546351141293954) (.w4 64810384452001067 139686271618846046 101827840167710686 9923262255628359)) (.seq (.w4 155163156318326246 20196617710543110 15833420576522246 321806104864425130) (.w4 321518634127655950 118997427050581466 322785022425891926 314200804309536270))) (.seq (.seq (.w4 123506214985338758 214273107552928783 250302441348075006 55108431460901142) (.w4 55243241655436986 279436329768388114 138841322701784926 125612574368272242)) (.seq (.w4 123506215154683386 117731588519300478 5419907366069206 57635108981771618) (.seq (.w4 297449796299327454 125186552208228926 139686224535293918 26811408530833563) (.w4 64389378871856650 125893997760023902 139832283328619442 125996154594201474)))))) (.seq (.seq (.seq (.seq (.w4 256642448732389890 67063099032675150 297449598676304026 120544654569703390) (.w4 321518634112980246 153338185928084302 18229368365714706 142920034085177994)) (.seq (.w4 20200096921620354 38217217351058142 49619042175353618 321518634127527846) (.w4 139686224535293918 123506215155863002 317999659980202247 189788358060611150))) (.seq (.seq (.w4 218217188925309638 20342285960809822 5277984393461950 70383777153034) (.w4 50033708312626806 299845039431288190 38213915326873858 140248732103279378)) (.seq (.w4 139263981844500374 125893516769038202 153759414846825394 36525190122507806) (.seq (.w4 126035100225442282 297448688129221162 126603221392756186 142922688535396870) (.w4 310154502848324322 75789931502707105 58203461963286422 70869964830476070))))) (.seq (.seq (.seq (.w4 122374942233134694 307727442586305066 297448688099722674 39055767678945930) (.w4 117730540546887198 101833423448772038 126597139886181794 139832283328610822)) (.seq (.w4 124099972722265986 310963339662140021 150239534647546198 55101533748400254) (.w4 124767616862193782 122796566133679062 18510825976963326 124904999870205282))) (.seq (.seq (.w4 121536633164857894 126597156907585810 139832283328610822 89163371885858690) (.w4 39200018475590214 145597366374175522 322079767366797102 76211035781532906)) (.seq (.w4 57634164078084542 124767616797575910 297170954116080598 121527377510993334) (.seq (.w4 127016173915016658 321518634139192774 139686224535293918 68331587558345115) (.w4 100136499121430950 93294054 0 0))))))))
def a24 : List (Nat × Nat) := [(2260,90069659511700793745203210),(2170,558509581014401029),(1092,63227220590597),(501,34065382367516015136032344311334117440),(213,94906469815515304633982981),(881,1085436237391192069),(614,707133868692070405),(711,1563309345666517340557206840977018347827589161531344486424)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120823428051570157 311672967231111314 14004937032138942 120400923435925522) (.w4 233273896676558226 125327577377088298 124908358586010010 19352725368930830)) (.seq (.w4 140670918625267226 125893937628647342 101833423448777650 18229368180121854) (.w4 139686224535293918 66749009234562430 60589462528132626 125186475063189938))) (.seq (.seq (.w4 299700758486650346 20195883310841898 211121264987470 51021151429403242) (.w4 39055999538628026 19352514915533326 127020262906596894 118574909609807210)) (.seq (.w4 121531075478495722 297167762978443538 138700585197178294 125893516769038186) (.w4 139832283328619442 101833423448772482 50877952925011383 127020262848136286)))) (.seq (.seq (.seq (.w4 141092950695283106 125614004531171246 126738676262309338 51443819336503262) (.w4 123501645042614282 140108432543649638 39337023646239139 51449402617565446)) (.seq (.w4 123501645042614282 140108432543649638 29062860459115015 186551378485641894) (.w4 125187844962981054 180499709597255186 18228552125975798 189927888500752654))) (.seq (.seq (.w4 124773595397033458 33709439656600534 138701293784989706 101826564400287642) (.w4 139685726144498302 139832283249184734 126736223813014719 20200096921620446)) (.seq (.w4 123501645042483206 140108432543649638 32868854295201715 310819630055102410) (.seq (.w4 70444806018372362 125187844948298350 180499709597255186 99856677628218618) (.w4 126597079488725510 69317042059154622 138841193810167398 124773595396773142)))))) (.seq (.seq (.seq (.seq (.w4 149678598944793558 8378242214464058 3589873252762558 123501645042745358) (.w4 140108432543649638 139832283290340066 36802914416037218 17105842235736614)) (.seq (.w4 144186022994445118 126598050182922782 127019201859488674 8377692617770006) (.w4 139263990433779606 124773595397033854 16115514011493334 2604706539177178))) (.seq (.seq (.w4 123501645042614282 127301333988216678 139832283328614274 168112684568445167) (.w4 123783102924660026 19214513438007738 118435275936178970 297174926974978818)) (.seq (.w4 189929030975160558 321518634112978918 126736919620685274 51440580670980102) (.w4 123501645042614282 98027936410308454 101827934494461474 126981428717232866)))) (.seq (.seq (.seq (.w4 322785052458160814 142923182298434998 118748284574704354 168112925136197309) (.w4 140248766255406394 125612578663239114 98024152531274298 49619119484767054)) (.seq (.w4 33710513415717438 215506541809150 138700563745276894 321518634126479258) (.w4 139686224535293918 40182014567485342 14431831043540230 179660812309962574))) (.seq (.seq (.w4 141093633616577270 124768042016772014 51440726682435762 71835508080650) (.w4 118721140367885274 118293739574726918 127306908756284078 34832534944686522)) (.seq (.w4 140530614928085086 142928731394871182 140671382496420578 163608075434361927) (.seq (.w4 30471055692995910 99998909703851502 240881366068432306 140952887541957702) (.w4 139123244356013994 321518634125954934 51440829864676174 24559080445116426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125327809270317398 153337232442728702 118293739744726274 168252726038299990) (.w4 139832283328613922 34832534829204414 140530614928085086 322785237161938818)) (.seq (.w4 163750848757007339 125187896506124226 317859472342452030 122372180308594158) (.w4 209770577278604978 321518634278913002 16118310120525274 70504068087814))) (.seq (.seq (.w4 35114018380383194 140108458311749726 297171031425485538 127159896432119086) (.w4 33710397451603234 314200804411122646 299524670317727622 8096234822797258)) (.seq (.w4 143065453087231410 299704057155751410 314200804402728478 34691793071837062) (.w4 147423582056809022 139686245846683062 4478265878974350 71143730413374957)))) (.seq (.seq (.seq (.w4 47781509137105590 4434783556404562 124205143604662182 51442363166953446) (.w4 98024410143850506 122515606694988622 127165466971017478 34691793071836450)) (.seq (.w4 121536671818515006 19355216486793754 126034279931514386 240873046809842350) (.w4 123501645042483206 18511255489548134 138841782262628454 125890712095231902))) (.seq (.seq (.w4 139832283328619442 299563571879448450 27374985640739934 141234375387056558) (.w4 125612574368271818 297168273961977270 299704057155751214 71835585678878)) (.seq (.w4 33710513415717850 147423582056809022 140108458311749046 126034129827073498) (.seq (.w4 3589396627390990 314200804591996410 299528183600975750 304067172648159682) (.w4 126034232716234126 3592514674557478 118294538447954246 189929031000853762)))))) (.seq (.seq (.seq (.seq (.w4 321518634112978914 126737215973428698 34832534834446910 147423577761711446) (.w4 140108458311749046 142919948186226210 48101299530703586 311667014132637369)) (.seq (.w4 153334818585777086 118574901007289870 33710453174242842 139264037678157346) (.w4 142928731394871166 14153968217432802 34832534851092938 140530614928085086))) (.seq (.seq (.w4 315147755591241602 168956564035799706 50877471798660530 50739710736932538) (.w4 141093625026646278 139545469703753646 16114874361515482 45107582673551366)) (.seq (.w4 147423586351908278 105346285804785510 27236580319759890 142928731394870798) (.w4 43703253019599586 263957499612922991 93943959430039070 180498790246582994)))) (.seq (.seq (.seq (.w4 124205113512757042 149678152257574166 101826620190167194 142923182294896146) (.w4 182999428733543138 58480238472266270 126743920234007886 496848551874526)) (.seq (.w4 34973276596143078 140530614928085086 198335378263314306 35122488209114722) (.w4 180499688133299710 39902666670678782 147007296761695662 140952458009051910))) (.seq (.seq (.w4 143206190575587246 124773595397033458 49613072139887574 138701293784858630) (.w4 94365819660079002 139685726144499226 105381461748682718 54540228540698741)) (.seq (.w4 191335482360662878 122372798870527234 121394529858028790 124205143604662174) (.seq (.w4 124767616818681110 101826384020443294 34973276641625346 140108458311749726) (.w4 3224564730490 0 0 0))))))))
def a25 : List (Nat × Nat) := [(877,7718166533),(261,5517171973080301819975973694701576),(2128,23112693332669894882153074402128340170288829440030),(310,8322441221),(748,105560834703365),(750,192333435472561018870825438655027593943741907958562821)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 153335870942546873 127025433846287634 139832283328614274 27656082758731943) (.w4 321518634127527846 124768050769629150 34832534856606678 140530614928085086)) (.seq (.w4 27691434551742338 18370071194571857 231868823961405366 191475038744550634) (.seq (.w4 125893516707825250 2607511238419378 123501645042614282 98168673898663782) (.w4 119143352741989866 153334827178330958 127025433846287634 139832283328614274)))) (.seq (.seq (.w4 161356464671589987 57499465348090650 189929030916705790 353413647633906) (.seq (.w4 98168265833776098 27658741158185806 153334827261436158 127025433846287634) (.w4 25829596455833566 123501645042483206 140108432543649638 269163751508181727))) (.seq (.w4 29908470926217334 125612578663239114 101826384020574226 125330326263366874) (.seq (.w4 105345646000538386 25829927176310298 142923182294896146 125435923390472930) (.w4 276762068341948646 150803854579926262 105345602916909790 141234375400295962))))) (.seq (.seq (.seq (.w4 142922787343502810 51440928661119714 123501645042614282 140108432543649638) (.seq (.w4 121393967404189111 149678152301088202 310963210818096658 125336257737728254) (.w4 125891253184701226 34832534856606642 140530614928085086 124765117130280846))) (.seq (.w4 139832283328619478 36806664027737986 351923307482994 138700563745276898) (.seq (.w4 287043176454623130 303783202318262950 51443256520540686 314200804591996410) (.w4 56339451604963206 55100464143468146 57641830576621090 18514579776283066)))) (.seq (.seq (.w4 126454611232755198 126603036624489962 51449076124164742 49610456459709906) (.seq (.w4 149677129954426886 101827341776916574 321518634296610266 189934829183110642) (.w4 139264003317763974 140530657891913578 169103078179770215 140249496458954354))) (.seq (.w4 57636371743968714 74669485114099678 95354100232425494 54398172479293010) (.seq (.w4 227504196540368418 56085738223636994 126456483902719506 122231326853500334) (.w4 53129722846184826 124205143604530642 149396660084608554 122520743317278874)))))) (.seq (.seq (.seq (.seq (.w4 49894323825872866 147427009472692234 173882212687610842 140530129610935710) (.w4 70863084288282510 145876101140615255 64535214528464758 98590289346629606)) (.seq (.w4 100277416978713331 29769760624545262 178108172897160598 92256432359276922) (.seq (.w4 17526380819975626 71427590918234 138700538000114638 98626070735818146) (.w4 124203842257755233 94509039626030418 317400384269125222 70863097217485722)))) (.seq (.seq (.w4 125611998802808354 70900879905459682 124767668265231145 95780830948038166) (.seq (.w4 126456522488351594 158120245403649570 54818941835348114 58340849464577518) (.w4 124205435671348850 149396660084608554 17526183151734938 34551064175117018))) (.seq (.w4 34696289995002682 122658027565678594 140108458296938342 126418504469384682) (.seq (.w4 158124991407660282 68617284574446826 148268616923286130 127582323660231338) (.w4 143063503172865522 173178014232678374 71427590918234 138700538000114638))))) (.seq (.seq (.seq (.w4 169135552401837474 123358549645137241 50880302268747246 44266958910329230) (.seq (.w4 141093620717127126 125612441166221230 122520743317278178 187782888429129818) (.w4 275917828099475362 102390973695363018 68477960038451274 99858424561242086))) (.seq (.w4 161641457225108590 124204533657440706 143204957920759282 71427590918234) (.seq (.w4 138700538000114638 121284806361025954 97465162656321557 55242601750137506) (.w4 56367105748567594 125049091777695094 143204760375070870 71427590917998)))) (.seq (.seq (.w4 138700538000114638 92257699387739554 7814695337365359 9081809391257410) (.seq (.w4 127582422543961582 126878661947755978 94509593673932766 17522068587872262) (.w4 147287028027688362 34269580594319454 122797691394528078 57353341986344858))) (.seq (.w4 127440856037885535 120403062410907074 125471325750891074 77202820989518542) (.seq (.w4 92255173933859574 70865150087467718 34696290019119194 34269580578325210) (.w4 140107912809747278 138701109200359322 126069451354738082 0)))))))
def a26 : List (Nat × Nat) := [(985,942085),(1045,281787865334888849258104115253738883055661),(503,281787865334888849258104070216640346054701),(1960,23295381045502203968082807536196889702282520789131),(486,4627734060245747006124915897297284750401167370),(861,23294990751154088546664556830228278877622421028911),(987,23294990751154088546622463242041330128093488480303),(895,34397932780137799608891455514991984685)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 40).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 40 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27de4fb885090a020a441408230fa01ed83a586e48d6119e431845440a87150629fc53f0a7814e829c85350a6414b228e050889d5125a23c447708a8106e1e3c33206320c6218b831406270b7615902a0053e0a7414e023c047208740fac1b5834e067c0b440f981c6038006fc0c88157027004d400b0014 else 0x285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f0) else (if page < 3 then 0x28e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca189430 else (if page < 4 then 0x296452c4a5814ae295a52b0a5594aa295252a0a5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca391471 else 0x29e653c8a7894f029de53b8a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3))) else (if page < 7 then (if page < 6 then 0x2a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f4 else 0x2aea55d0ab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b1535) else (if page < 8 then 0x2b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb9576 else (if page < 9 then 0x2c025800aff95fe2bfa57f0afd95fa2bee57d8af995f22be057b8af695eb2bd457a4af415e72bca5790af195e22bc25780aef95de2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae495c72b8c5714ae215c32b845704ae015bf2b7c56f4add95ba2b7256e0adb95b6 else 0x2c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a16332c6458c4b17962e2c5a58b0b15962a2c5258a0b1396262c48588cb1096202c3e5878b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b019602)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d1a5a30b45968a2d105a1cb4316852d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3196622cc2597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca05938b26964c2c965928b249648 else 0x2db25b5cb6a96d42da65b48b6896d02d9e5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825afcb5f16bc2d765ae8b5c96b72d6a5ad0b5996b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a42d445a84b50169f2d3c5a74b4e169b2d345a60b4b96962d2a5a50b4996922d225a40b47968e) else (if page < 13 then 0x2e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87170d2e185c2cb8517082e0a5c10b8197022e025bfcb7f16fd2df65be8b7c96f82dee5bd8b7a96f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db else (if page < 14 then 0x2ec85d8cbb117612ec05d7cbaf175c2eb45d64bac17572eac5d54baa17522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b919722 else 0x2f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb31765))) else (if page < 17 then (if page < 16 then 0x2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017de2fba5f70bed97da2fb25f60beb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f08be097c02f7e5ef8bde97bc2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817ae2f5a5eb0bd597aa2f525e9cbd317a5 else 0x305a60b0c15982a305260a0c139826304a6090c1198223042607cc0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0097ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb) else (if page < 18 then 0x30e461c4c38186f30dc61b4c36186b30d461a4c34186630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183a307260e0c1b9836306a60d0c199832306260c0c17982e else (if page < 19 then 0x316e62d8c5a98b4316662c8c5898b0315e62b4c5618ab315462a4c5418a7314a628cc5118a13140627cc4f189d3138626cc4d1898312e6258c4a989431266248c489890311e6238c46988c31166224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a1873 else 0x31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7318e531c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x327664e8c9c9937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa else 0x32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c) else (if page < 23 then 0x338066fccdf19bd337866eccdd19b8336e66d8cda99b4336666c4cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d else (if page < 24 then 0x34046804d0019fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce119c1 else 0x3490691cd229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a10341c6834d061a0b34146824d041a07340c6814d021a03))) else (if page < 27 then (if page < 26 then 0x351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a04d401a7f34fc69f4d3e1a7b34f269dcd3a9a7434e669c8d389a7034de69b8d361a6b34d269a0d339a6634c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a49 else 0x35a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a48d489a90) else (if page < 28 then 0x36226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad2 else (if page < 29 then 0x36a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b12 else 0x37246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b53)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x37a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b93 else 0x38347064e0c1c17382c7054e0a1c1338227040e079c0e381a7030e059c0a3812701ce031c0438067008e009c0037fe6ff8dfe1bfb37f46fe0dfb9bf637ea6fccdf81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd3) else (if page < 33 then 0x38d671a8e349c6838ce7198e329c6438c67184e2f9c5e38ba7170e2d9c5938b0715ce2b1c5538a8714ce291c5138a07138e261c4b38947124e241c4638847104e201c3e387a70f0e1d9c3a387070d8e1a9c33386470c4e181c2e385a70b0e159c2a385270a0e131c2538467088e109c20383e7078e0e9c1b else (if page < 34 then 0x396672c8e589cb0395e72b8e569cac395672a8e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39327260e4b9c96392a7250e499c9239227238e469c8b39147224e441c87390c7214e421c8339047200e3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce369c6c else 0x3a10741ce831d033a0473e4e7c1cf739ec73d4e7a1cf339e473c4e781ced39d873ace749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67364e6b1cd539a8734ce691cd0399c7334e661ccb39947318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4))) else (if page < 37 then (if page < 36 then 0x3b127620ec39d863b0a7610ec19d823b027600ebe9d7b3af275d0eb99d723ae275c0eb71d6b3ad475a4eb41d673acc7590eb09d603abc7574ead9d5a3ab27558eaa9d513aa0753cea59d493a90751cea31d453a887508e9f1d3a3a7074dce989d2f3a5a7490e8f1d1d3a327460e8b9d143a26742ce851d09 else 0x3bb27760eeb9dd63baa7750ee91dd13ba07738ee69dcc3b947724ee41dc73b8a7710ee19dc23b827700edf9dbe3b7a76ecedd1db93b6e76d0ed89daf3b5c76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b40767cecf1d9d3b367668ecc9d983b2e7658eca1d933b247644ec79d8e3b1a7630ec59d8a) else (if page < 38 then 0x3c4e7898f129e243c467888f109e203c3e7874f0e1e1b3c347860f0b9e163c2a7850f099e123c227840f079e0e3c18782cf051e083c0e7818f029e033c027800eff9dfe3bfa77f0efd9dfa3bf277e0ef99df23be277c0ef79dee3bda77b0ef51de93bce7790ef19de23bc27780eef9dde3bba7770eed9dda else (if page < 39 then 0x3cde79b8f369e6c3cd679a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f239e463c867908f209e403c7e78f8f1e9e3c3c7678e4f1b9e363c6a78d0f191e313c6078bcf171e2d3c5678a8f149e28 else 0x3d827b00f5f9ebe3d787aecf5d1eb83d6e7ad8f5a9eb43d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea63d4a7a90f519ea23d427a80f4f9e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e8e3d1a7a30f451e893d107a1cf431e843d047a00f3f9e7e3cf879ecf3b1e743ce679c8f389e70)))))) else (if page < 60 then (if page < 50 then (if page < 45 then (if page < 42 then (if page < 41 then 0x3e1e7c38f869f0b3e147c24f841f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7c9ef83dee7bd8f7a9ef33de47bc4f781eef3dda7bb0f749ee73dcc7b94f721ee33dc47b84f701edf3dba7b70f6d9ed93db07b5cf6b1ed53da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec3 else 0x3eb67d68fac1f573eac7d54faa1f533e987d2cfa51f493e907d1cfa29f443e867d08fa09f403e7c7cf0f9d9f3a3e727ce0f9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f11) else (if page < 43 then 0x3f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e44fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d else (if page < 44 then 0x3fd07f9cff31fe33fc27f80fef9fde3fba7f70fed1fd93fb07f5cfeb1fd43fa67f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa2 else 0x406c80d5019a030405e80b5016202b405480a5013a026404a808d01120214040807d00f201d4038806d00d20194030805900a201340248045007a00e401a8031005a00a40128021003a006400a8011001a00240027ff8ffe9ffc3ff67fe8ffc9ff83fee7fd4ffa1ff33fe47fc4ff81fee3fda7facff51fe9))) else (if page < 47 then (if page < 46 then 0x40f281e103ba07640ea81d1039207140e081bd037206d40d881ad035206940d0819d033206540c8818d030a05f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037 else 0x417682e905ca0b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c825504a209341248241047a08e411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a) else (if page < 48 then 0x41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820ce419a833106520c9418e8319062a0c441868309060a0c0417e82f905ea0bc else (if page < 49 then 0x428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425a84b1095a12a425284a1093a126424a8491091a1224240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d080a0ff else 0x430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a10b3a16642ca85910b1a16242c2857d0af215d42b8856d0ad215942b0855d0ab215442a485450a8214f429c85350a6214b429485250a42147428c85150a22143)))) else (if page < 55 then (if page < 52 then (if page < 51 then 0x438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187 else 0x441c8835106220b44148825103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f143dc87b50f621eb43d487a50f421e743cc878d0f0a1e043be87790ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7) else (if page < 53 then 0x44bc897112ca25844ac8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a242448288fd11f223d447888ed11d2239447088dd11b2234446688c1117a22e445888ad11522294450889511222234444888510f221d4438886d10d22194430885d10b22154428884d1092211 else (if page < 54 then 0x45588aad15522a945508a99152a2a445428a8114fa29e453a8a7114da29a45328a6114ba29545288a49148a290451c8a35146228b45148a251442287450c8a15142228345048a0513fa27e44fa89f113da27a44f289e113ba27644ea89d1138a27044de89b1135a26a44d0899d133226544c68989130a260 else 0x45ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9173a2e645ca8b91171a2e245c28b8116fa2de45b48b6116ba2d645a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0916022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b245628ac1157a2ad))) else (if page < 57 then (if page < 56 then 0x46828d0119f233d46788ce919ba33546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d1912320463e8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f461c8c35186230a46108c1d183230546088c0d181230146008bfd17f22fd45f68be917ca2f8 else 0x47148e211c3a386470a8e111c1238147008dfd1bf237d46f88ded1bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4236746cc8d951b1a36246c28d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234b46948d251a42347468c8d111a1a342) else (if page < 58 then 0x47aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8eed1dd23b9476e8ed91da23b347648ec51d823af475c8eb51d623ab47528ea11d323a547488e8d1d0a3a0473e8e791cea39c47328e611cba396472a8e4d1c9239147208e391c6a38c else (if page < 59 then 0x4836906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c90152022402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f147e08fbd1f723ed47d88fad1f523e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3da47b28f611eba3d6 else 0x48ca918d231246148c0917d22f245d48b8916d22d245948b0915d22b245548a8914d228a450489e9139226244b4894912522224424882910121fa43e487a90f121da43a487290e121ba436486a90d12192431486090bd217242d485890ad214a428484e9099212a42448469089210a420483e907920ea41c))))) else (if page < 70 then (if page < 65 then (if page < 62 then (if page < 61 then 0x496692c9258a4b0495e92b9256a4ac495492a525424a6494a9291251a4a24942928124fa49c4934926524c2497492c925524a249349249245248248f491c9231245a4894910921d243248449069209240a48048fe91f523e247b48ec91d523a247348e491c5238246f48dc91b5236246b48d491a52342466 else 0x49f093dd27b24f549e893cd27924f149de93b9276a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d849ae935926aa4d349a49341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92ed25d24b9497092dd25b24b5) else (if page < 63 then 0x4a9695292a4a5484a8e95192a2a5434a82950129fa53d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd296a52c4a5694a5293a5254a48948d29125204a3e947928ea51c4a36946528ba5164a2a9451289a5124a22943d287250d4a18942928325044a069409280a50049fe93f927da4f9 else (if page < 64 then 0x4b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad295a12b3a5664aca95912b1a5624ac2957d2af255a4ab295612aba5564aaa95512a925504a9e95392a6a54c else 0x4ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a14b4096792cea59c4b3696692cca5984b2e96592caa594))) else (if page < 67 then (if page < 66 then 0x4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f54be297c12f7a5ed4bd897ad2f525e94bd0979d2f2a5e44bc697892f0a5e04bbc97752ee25db4bb0975d2eb25d5 else 0x4cba997132da65a4cb2996132ba6564caa9951329a6524ca29941327a64e4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e) else (if page < 68 then 0x4d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91350a6a04d3e9a7934ea69a4d2e9a5934aa6904d1a9a2d344a6884d0e9a0d340a67f4cfc99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a6664cca9991331a6624cc2998132fa65e else (if page < 69 then 0x4e2a9c5138927114e209c35385a70a4e129c21383a7054e089c0d38127014e009bfd37f26fd4df89bed37d26f84dee9bd5378a6ef4dd49b9d37226e14dba9b6536c26d74daa9b51369a6d24da09b3d36726cd4d969b25363a6c64d8a9b0d36026bf4d7c9af535e26bb4d749ae135ba6b64d6a9ad1359a6b2 else 0x4ec29d813afa75e4eba9d713ada75a4eb29d613aba7564eaa9d4d3a927514ea09d3d3a7274d4e969d293a4a7474e8c9d153a227434e829d0139fa73e4e7a9cf139da73a4e709cd939aa7344e649cc5398272f4e5c9cb5395a72a4e529ca1393a7264e489c8d39127214e409c7d38f271c4e369c6938ba716)))) else (if page < 75 then (if page < 72 then (if page < 71 then 0x4f729edd3daa7b34f649ec53d827af4f5a9eb13d5a7aa4f529ea13d3a7a64f4a9e8d3d127a14f409e7d3cf279a4f329e613cba7964f2a9e453c8278f4f1c9e2d3c4a7884f0e9e193c2a7844f049e053c0277e4efa9df13bda77a4ef29ddd3baa7744ee69dc93b8a7704ede9db93b6276b4ed49da53b3a764 else 0x50c4b3dd6782b335e58ada58392b675370a7f15312dec560eb73553729a25ff8be0187f2ea651d8c03d6cfaad25ebebe09897ac9e54f6c4dd7a5add86294a5f16d02d224fd69f8d3f127df4fb89f693eca7d84fae9f593eaa7d44fa69f453e7a7ce4f9a9f313e527c84f8e9f193e2a7c34f829efd3dea7bc) else (if page < 73 then 0x59b4b371728ae505c9eb939670acce5c9ab93166b2e4b5c94b2f16622cb7596cb329661ae485996b91d666ae455982b911721ae42597cb9057202cb55980b2e165eae3f5976b3314522e3e5142a28169fa8b65170c0c545bac3f5c76b8e945128a5514cb8e15f9ac675718b455516aff16144b8457832acd else (if page < 74 then 0x5e54b9c1691ad335aa4b499737ae6e5cdab4b16972d075a14b9ad68eae6a5cd2b9a17fead215a16b99d7332e6459feb989730acfa5cc0b3e172fae5e5cbab3f172e2cfe5cb6b96972cae585caeb3f56802ce559d8b959678aced59e4b95572a2e5359deb3a967a2cee59ccb3ad674ace4599eb94966facde else 0x5c68b6a96cd2d9b5b72ba316d42da15d16b6c16d1adbd5d14ba256d22dac5d10ba1d6c42d8b5b12ba19742ad935d08b6496c2ad905b22ba096c62e815d00b5c96b32d555cfeb9f96bfad515acab54173eae7c5aeab9ed73d2e795a9ab9e173baf585a76b9d96a22d3c5ceab4d973a2d3d5a6ab9cd7392e71))) else (if page < 78 then (if page < 76 then 0x5d36bae574e2e8d5dc2ba4574aaeb85d7cbad975a2ed25d92ba8d76e2edd5d96ba4976c2e945d20ba397522ed95db4bb958222eb55db6bb3d6ff2e165c56b855717ae1c5c02b84d7172e1b5c3eb8b56fcae1e5c1eb835719adf75c1cb8297162e145c20b86570c2e175c42b8756fc2dfd5c64b8997092e04 else (if page < 77 then 0x5ec0bd897abaf745e62bce5779af005dcebc257812ef25e7abba5786af0c5e08bbfd790aeeb5df0bc5177baeea5e1ebbb178daf1a5e3abbe977a2f155e24bc4d788af0e5e0abc41778aef95e38bbf575bae9a5d44bb5d7572ece5d5eba797712ea05dacba7575daeba5d8aba6576a2eca5dc6bb7d7602e97 else 0x5f6ec07980b2fb15f64bead7ecaff55f92befd7f02f9f5f7abf017dcafb85fc8c06d7eb30136032c0817ce2f9e5f9abef97e2afd86042bec17ee2fba5f5abf7d80eaf9d5fa4bf057f4afa65fb4bfd97e9afdb5f14bded7c3af985f10be6d7c6af9a5f02bde9795af4e5ecebdcd79aaf715e6cbd79799af2e)) else (if page < 79 then 0x60c6c0ad82eb048606ec091825306960a4c0f5821b0226072c1bd836b04f6098c0a5823b05b6078c15d8383045604ac15182ab0566076c0d981ab0346060c0a1813b05160d6c14d82d30466092c1057fbafce5fdabe9d7daafb65fa0bf5180fafa46024c0357e42fbc5f68bfc17d72ffa5f58beed7f42faf else (if page < 80 then 0x5860c29d4ae2a4c6256a8bd5a3a8e55e7cbb9947d2c576248a9c164429b45282c1715d6ac8755eea9bd67aaaa15e88b1d94e92f785c50b4f95c5af7e5518ae25847b07c60f6c1e983c307760ecc1d583a30716084c0e982f306c60a0c19983030656096c0f9820305960b0c0b1835302f6066c17d81fb068 else 0xaf596192bb4547abffd5272c6c)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10327 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10327)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 7, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5127) : wantedMask i=outRhs i := by
  by_cases he0_40 : i<2560
  · by_cases he0_20 : i<1280
    · by_cases he0_10 : i<640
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
        · by_cases he5_7 : i<448
          · by_cases he5_6 : i<384
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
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
      · by_cases he10_15 : i<960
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
            · by_cases he13_14 : i<896
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := outPg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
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
    · by_cases he20_30 : i<1920
      · by_cases he20_25 : i<1600
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases he22_23 : i<1472
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · by_cases he23_24 : i<1536
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_27 : i<1728
          · by_cases he25_26 : i<1664
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
      · by_cases he30_35 : i<2240
        · by_cases he30_32 : i<2048
          · by_cases he30_31 : i<1984
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
            · by_cases he38_39 : i<2496
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := outPg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
  · by_cases he40_60 : i<3840
    · by_cases he40_50 : i<3200
      · by_cases he40_45 : i<2880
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
      · by_cases he50_55 : i<3520
        · by_cases he50_52 : i<3328
          · by_cases he50_51 : i<3264
            · have h := outPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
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
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
    · by_cases he60_70 : i<4480
      · by_cases he60_65 : i<4160
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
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
        · by_cases he65_67 : i<4288
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
          · by_cases he67_68 : i<4352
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
      · by_cases he70_75 : i<4800
        · by_cases he70_72 : i<4608
          · by_cases he70_71 : i<4544
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · have h := outPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
          · by_cases he72_73 : i<4672
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_78 : i<4992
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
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
