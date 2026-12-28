import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 41).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x47811d046c10d043010b04281090420103040410003b40eb03a80e8039c0e6038c0dc03640d603540d203440cf03380cb02c80af02ac0a7026809502500930248091024008a0224087020007a01c006d01b0067018c05f017805d01640560154054013c048006c01a00640180058014 else 0x7241c8071c1c607101c307081c107001bf06f41b206c41b006981a5068c1a10680195064c191063818d063018b05b816c05ac164057c15e053814d05301490514144050c142050414004fc13e04f413b04e813904e013704d413404c813104c012f04b812d04b012904981250490123) else (if page < 3 then 0xaa82a70a902a20a842a00a7c29e0a742980a5c2960a3827009bc26e09ac26a09a426809902630988260097c25b0968258093824d091c24108e423808c021f08742190860215084420d08141ff07f81fd07f01fb07cc1f207c41f007bc1ed07ac1ea07901e307881e007681d1072c1ca else (if page < 4 then 0xda83680d8c3610d783400cf833d0cd03280c983250c903170c583150c503130c183050c103030c083010c002fe0bf42fc0be82f90bdc2f60bd02f10bc02ee0ba02e70b942df0b782d80b5c2d40b4c2d20b442cf0b342cc0b2c2c90b202c70b182c50b102b60ad02b30ac42b00ab42ab else 0x10d843410bc42d10b042b108041f107041b105840c102c40a10244080fec3fa0fe03f70fd83f50fd03f20fc43ef0fa43db0f603d60f543d00f343cb0f283c90f203c70f183c40f0c3c20f003bf0ee03b50ec83b10eb83ac0ea839e0e7439a0e283890e203870e183790de03760dd4374))) else (if page < 7 then (if page < 6 then 0x143c50e143050b142850613c04ee13b04ea13a44e613304ca13244c213044c012fc4be12f44bc12ec4ba12e04b212b84a71280494123848b122448811f847d11f047b11e847911e047611d447411ac4681198465118045f117445b11604571144450113444c112c44a11244481114439 else 0x17785d917545cd17145c417085bb16d85b416cc5b216c45ad16b05aa16a05911610583160857e15f457c15a0566158c561158055f157855d154054e1534546150454014f853d14f053a14e052c14a05231488521148051f147851d147051b14685191460517145851514505131448511) else (if page < 8 then 0x1ac46ac1aac69f1a706961a506921a246851a1068319d0668199c66519906631988661197c65e197465c196c65a1964658195c654194c652194464b1928648190c64018dc63318c863118c062f18b862a18a4627189460d18045ff17f85fc17ec5f817dc5f317c85ee17a85e917905e3 else (if page < 9 then 0x1f3c7ce1f307cb1f247c71f187c51f107c31ef47bc1eec7ae1e5c7961e547941e487911e4078a1e147831e087801dfc7781ddc7741dc075f1d307471d107431d087401ce07341ccc7321c9c71e1c7071b1c507131c487111c4070c1c287091c1c7061c046fb1bd86cd1b006bf1af46b3 else 0x23388cd23308cb22f88bd22f08bb22d88ad22b08ab22a88a922a088e2224887220c88221d087321c887121c086f21508532144848211882b20a882920a08272098825208c822207c7fd1fec7fa1fe47f81fdc7f61fd07f31fc87f11fc07ee1fb47ec1fac7ea1f9c7db1f607d51f507d2)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x26c09ad26a89a5267897d25f097b25e897725d497325c897125c09662590961255c953254094f253894d250093e24f492f24b492c24ac92a247891d247091b24689192460917245891524508fa23e08f123c08ef23b88ed23b08eb23a88e923a08e4236c8d923608d623548d223448cf else 0x2988a612980a5f2978a5c296ca5a2964a3a28dca3528d0a3328c8a3128c0a2f28b8a2c28aca2a28a4a28289ca21286ca122844a10283ca0e2834a0c2820a0727fc9fa27e49f727d89f527cc9f227909e327889e127809df27789dd27709db27649d8275c9d627549d427409cd26e49b6) else (if page < 13 then 0x3508d38344ccf633d4cf133c0cef33a4ce43364cab328cb222c84b202c74b1c2c6cb132c38b092c0cafd2bc4acc2b0cabb2a3ca8e2a34a8c2a2ca8a2a24a862a14a842a0ca822a00a7f29f8a7d29f0a7b29e4a7829dca7429cca7229c4a7029bca6e29b4a6c29aca69299ca662990a63 else (if page < 14 then 0x40f9019406101740510123fd8ff53fd0ff13fc0fef3fa4fd03f3cfcb3f24fc33ef8fa33e7cf9e3e74f963e40f703dbcf6e3dacf6a3d84f5b3d58f513be4ef83bdcef43bccef23bb0ee73b68dcd3730dcb3720dc63700dbb36d8db136acda13594d64358cd60357cd5e355cd523534d47 else 0x51a9465517d4595151451514144e513544c51254485119445510544050fd43e50f543c50e943950e143750d943450bd42d50ad42a50a54285095424508141f507941a50614175025408501d40650153f34fc93f14fb50a14161057415904f413904d412904941210454111043410903f))) else (if page < 17 then (if page < 16 then 0x54b552a549d51b545d516544550c542d509541d50554014ff53f14fb53e54f753d14f0539d4e3537d4de53754d853414ce53154c4530d4c253054bf52f94bd52dd4b652d54af52b94ad52954a4528d49d5269497525548f523948d523148b52294895211483520947e51f147251c146d else 0x5a9d69d5a696995a516875a1568259e167559cd66a59a16655959647591963f58f563c58ed63a58e563858d163258c162f58b962d584160e583560c5829609582160658155fe57b95e5574d5d156f55b356915a35659595560d57c55ad560557955d552954454f953d54e153654d552e) else (if page < 18 then 0x5ebd7a85e9d7a15e657945e4d7925e3177f5dd976f5db57575d4d7475d1573a5ce17365ccd7325cb972b5ca57265c917235c6d7165c5570c5c2d70a5bd56f45bcd6ec5ba96e95ba16e55b8d6e25b7d6dd5b696d95b616d75b516d35b396c95b216c65b156c15add6b45acd6b15ab56ac else (if page < 19 then 0x64bd92c64a9928649d921646d913643d90a6425905640d8ed63b18ea63898dc63598d363418cd632d8ca631d8c663098c163018b262b58a26275897625188d61c185f617985761558516125845610d84260b5827609181f607981b60618165ffd7f45fcd7f25f697cf5f157bf5ee57b3 else 0x6ac1aaf6a7da916a41a8e6a25a78698da5b693da4568fda3868c1a28689da256889a136819a0567e19f767cd9f167b59df67799dc67699d767599d4674d9d267399cd67319b966d59af66ad9a9669d9a3665198e6629968658995a6565955654d950653994264ed93864dd93364c9930))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x7141c4a7105c2b7081c197051c0c6ffdbf56fc5be66f81bbf6ebdbac6ea1b9d6e71b886e0db7f6df1b7b6de9b756db1b6b6da5b676d8db5d6d71b4b6d1db446d05b3a6ce1b376cd1b2a6c75b0e6c35b0c6c25b076c19b056c11b016bfdaf86b91ae16b65ad56b41ac96b21ac16af1aba else 0x7599d637575d527545d507531d467511d4374d5d3074a1d227481d1b7469d147449d10742dd097401ce37389cdd736dcda7335cca7321cc272fdcbd72e9cb872cdcb072bdcad7291ca17271c987249c917231c8a7219c847209c817201c7e71edc7171c1c6f71a5c5e7171c57714dc52) else (if page < 23 then 0x793de4d790de4278e9e3978e1e3778d9e3578cde3278c5e2a7899e237881e1d7871e18785de15784de0f77fddfc77e5df377c1deb77a5de87789de17771ddb7769dd0770ddc076d1db276bddad76adda8769dda67695da17681d9e7669d957645d90763dd8a75cdd6e75b5d6c75a5d68 else (if page < 24 then 0x7d8df597d5df547d1df467d0df407ce1f317cb5f297c95f207c5df147c2df067c15f037c09f017c01efe7bf5ef67b99ee17b7dedd7b65ed77b21ec67b11ec07afdeb87addeb27ab1e9f7a79e9d7a61e937a35e8b7a19e827a01e7f79d5e6f79b5e6a798de627979e5c7969e57794de52 else 0x81a60668196064818e06281760598162057815a04a811204280fa021808201f806e0168021ffb7fa5fe67f95fe07f7dfdd7f55fd47f3dfce7f15fc47eedfb67ed1fac7e99fa37e41f8f7e35f8c7e2df8a7e09f7f7df9f7d7dedf767dd5f747dc9f717dc1f6e7db5f6b7da5f687d9df66))) else (if page < 27 then (if page < 26 then 0x88021fe87ea1f987de1f687d61f387c61f087b61ec87a61e7879a1e0876a1d987621d4874e1d187421cf87221bc86b21a0866e199865a16e855a155852614284da11c84660e583920e0836a0d983620d6834e0ce830a0bd82ce0ac829e09c823608c822e089821e08181fe07281be06a else 0x8d263468d163448d063358c7631c8c6a3078c163018bf62fb8bd62f08ba22df8b722d88b2e2c78b1a2c58af62b98ae22b18ac22a08a7229b8a622978a522898a162828a0628089fe276899626489862608912242890223e88f223b88da22e88aa21b886220f883220b881e2058812203) else (if page < 28 then 0x921a485920a47191c246f918a461917645c916e455914644990d24318ffe3fc8fee3f98fe23f78fda3f18fae3ea8f9a3d98f223c68f123c08ece3b18ebe3a68e8e39d8e6a3978e1237e8dee37a8de63788dde3758dca3718dbe36d8db236b8daa3678d8a35e8d6a3588d5e3508d3234a else (if page < 29 then 0x97425cc970e5c196fe5bd96f25bb96e65b696c25ad96aa5a9969a5a5968a5a1967a59c9666598965a593963e58d9632589960658095fa57d95ce56e95a6560951a54494fa530949a50993a64e893924e193824dc936a4ce932e4ca92ea4b192ba4a9928a4a0926e498925a493924248c else 0x9eb67ab9e9e7a39e8a79c9e627979dca76f9d6271e9c667159c327079c026b89a566939a3e67d99f267899de67699d667499c266f99a66669992663998a661995a653994a650992e64998fe63e98f663c98de62998a261f9862611981260297e65f897da5ec979a5e397765dc976e5d2)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0xa10283fa0fa83ca0e6836a0d6832a0be82da0b282ba0a2826a096822a07a81da03a80da03280ba02a809a022807a01a805a0128029fe67f89fde7f69fd67f49fce7f19fc27ef9f9a7e49f8e7e19f827df9f7a7db9f667d29f467d09f3a7cd9f267c89f1a7ba9ee27b69ed67b39ec67af else 0xa5b296ba5aa95aa556950a52a947a51a945a4fe93ca4ba925a48e922a486905a412902a3e68f4a3ce8eca3a68e8a39e8e5a38a8dba35e8d4a3428cea32e8c8a31e8c0a2ee8baa2e28b5a28289fa27a897a25a88ba222887a20a880a1fe877a1da874a1ce868a17e859a152852a116841) else (if page < 33 then 0xabc6af0ab8eadfab6aacfab3aacdab22abfaaeaab4aac2aaaaaa2aa7aa9aa9faa3aa8aaa1ea81a9a2a65a982a4ba8e2a37a8b2a1ea86ea18a85ea16a856a13a84aa0fa836a01a7fa9fca7ee9f9a7ce9eea74a9d1a7069bea6f69b4a69e9a6a692996a652993a63a98da61697ba5c696f else (if page < 34 then 0xb222c81b202c5fb08ec20b07ec0cafeabf5afbabe5af62bd4af2abc7af1abc4af0abc1aefebbeaef2baeaeb6bacaeaaba8ae9eb9fae7ab9dae72b9aae66b98ae16b80ade2b6cada6b66ad22b47acfab3dacd6b34acceb31acc2b25ac92b20ac7eb1dac6eb18ac5eb12ac42b0cabf6afb else 0xb61ad85b612d83b60ad7fb5fad7cb5eed7ab5e6d78b5ded74b5ced72b5c2d6eb5b6d6ab5a6d68b59ad65b51ad45b4e2d36b48ad14b42ad09b41ad05b412d02b402cfeb3f2cf5b3becedb3aace2b382cdfb356cd1b32eccab2facb8b2dacb5b2d2cb3b2c6caeb2aac9cb25ac8eb236c8a))) else (if page < 37 then (if page < 36 then 0xb802dffb7fadfcb7eedfab7e6df5b7cedf1b7aade9b7a2de7b796de4b78eddeb776ddcb766dd0b72edc3b6fedbeb6f6dbcb6eedb9b6dedb6b6d2db2b6badadb6b2dabb6aada9b6a2da4b686da0b67ad9db672d9bb66ad98b65ed96b656d94b64ed92b642d8fb636d8cb62ed8ab626d88 else 0xbc82f1ebc76f1cbc6ef10bc2ef07bc0ef02bc06f00bbfaefbbbeaef8bbdeeecbb9aee2bb7eedabb5eed6bb56ecebb26ec8bb1aec4bb0aec1baeeeb6bab2eaabaa6ea5ba3ae88b9fee7ab9c6e70b9bae6cb9a6e5cb8fee34b8cee25b88ae21b876e1bb862e14b842e0eb822e06b812e01) else (if page < 38 then 0xbe8af9fbe6af98be5af94be4ef92be46f90be3ef8ebe32f8bbe2af89be22f87be1af85be12f82be06f80bdfef7ebdf6f7cbdeef7abde6f78bddef75bdcef72bdc6f6fbdbaf6dbdb2f6abd92f63bd7ef5ebd72f5abd66f58bd5ef56bd56f53bd2ef49bcf2f37bcd6f33bcc2f29bc92f21 else (if page < 39 then 0xbfcaff1bfbefeebfb6fecbfaefeabfa6fe8bf9efe6bf96fe3bf8afdfbf7afddbf72fdbbf6afd9bf5efd6bf4afd1bf42fcfbf3afcdbf32fcbbf2afc9bf1efc6bf16fc4bf0efc2bf06fc0befefbebef6fbcbeeefbabee6fb8bedafb5bed2fb3becafb1bec2fafbebafadbea6fa8be92fa3 else 0xc253035c0bf02ec0b302bc0ab029c0a3027c093023c087020c07701cc06b019c063017c053013c04300fc03b00dc03300ac01f006c013003c007000bffeffebff2ffbbfeaff9bfe2ff7bfdaff3))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2540 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 44, refAt (2496+i.val)<12437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2540) : refAt i<12437 := by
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
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7383, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2540) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7383, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122515804319583525 136454785462642602 128423312478380738 336437134298517078) (.w4 279576770891548738 110278703726005330 233951798446596598 150670388644742334)) (.seq (.w4 129135177571961574 208225024692784738 305756357549958082 336442756394066422) (.w4 208267179704264614 117733736095226893 336436331273068082 305763091950799966))) (.seq (.seq (.w4 305896794290588674 271844536078673814 271978518700432938 208224977371995170) (.w4 110277157338546506 357122010522657694 313041714236958614 83537673579757918)) (.seq (.w4 117447639558457006 67767370642296054 129980611798934699 136589131954328934) (.w4 30760239353005050 35396541447214854 2755288104379062 634407511457910)))) (.seq (.seq (.seq (.w4 40041213728987646 35821854776560606 45849405216853570 125189610162560525) (.w4 106891520531828050 356569325247077930 305761528666072410 223281552454754659)) (.seq (.w4 74339486467242 29069977436496038 46095463807257694 233976093757740662) (.w4 127973248241700646 125189610214331358 57071059659853138 110972718862375654))) (.seq (.seq (.w4 233976093752891986 128149774861932810 110277157364895530 357122010522657694) (.w4 294112520979425174 160941532073368569 29065652182778206 200763395269890527)) (.seq (.w4 110555939387775995 200906718332002902 251994383798048998 70903512633422) (.seq (.w4 111540710980391186 314767529623495694 29067202750121874 59469850452493594) (.w4 124485952836667042 208230088528432654 320814469937046006 20762140657650654)))))) (.seq (.seq (.seq (.seq (.w4 208265629542328230 59893626135324149 353747192533157534 41732404182977830) (.w4 357265466662391854 300694742860104010 86345848871390926 20767071000137510)) (.seq (.w4 129553026416189938 42432660022035558 4997497244418982 228347899854521390) (.w4 336439462091358210 357130712006986858 266601164920523838 115195457740670622))) (.seq (.seq (.w4 341643914558770470 300687050707509934 5700308553242970 71663722103718) (.w4 129552798663901202 325034545804543170 328276687919582778 305897099239431722)) (.seq (.w4 320814469937041098 356569325247079770 208224526498865650 271983457727455587) (.seq (.w4 59465387828256290 320814469985406134 305763075084190286 272020648018125302) (.w4 11621264780630069 314762663379930434 108861849699552530 124485802473758258))))) (.seq (.seq (.seq (.w4 208230290391895566 336442756394066422 305763075084190286 294215836435781407) (.w4 286051026302734758 64248499640016842 267612336366885210 59608882625973330)) (.seq (.w4 204705994690336322 122515597870302458 296331073424657978 136449163534738646) (.w4 133352835688107810 20769046751284286 356564781177186214 40330311227384306))) (.seq (.seq (.w4 122905130980281346 83960393786924310 12745472487656674 17109309398649874) (.w4 45106899771657738 128710723405545474 26673114954796610 271414073857213226)) (.seq (.w4 200484196501753014 117737176147891346 357127731223667954 305755558857615254) (.seq (.w4 332879867553194486 32721468190294990 83989277454173086 228382392778035753) (.w4 22031573898171717 20764472535485450 25720645752654894 164877719506193853))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108728439542195746 21885489210131162 228354475449581770 1059390332275230) (.w4 1196683131691558 59462402828995550 68189274013501094 117730403151842626)) (.seq (.w4 12740283923241058 332777701862089550 110277612817683602 208232012520558094) (.w4 305903039477916146 51581674749600295 42860760885166514 110277153229307906))) (.seq (.seq (.w4 126599725512330206 128145664583083206 262801463169581542 53277426594154574) (.w4 110972722944614206 212628848321062 219621239488580834 17103515481088846)) (.seq (.w4 28503410997535834 64254946334410394 114496065069189010 117727542830240914) (.w4 357127731223667954 305755558857615254 323028243368321526 286332166111168902)))) (.seq (.seq (.seq (.w4 134899517618463730 119417719585571302 106898405306078786 20764433963484826) (.w4 126603526335440218 320821986338215710 331235014240439358 17521849664831975)) (.seq (.w4 44824892513648674 17101007438420538 114500102253774490 208231222399798798) (.w4 305902262089351758 336436228239854654 137434930494023574 4574700922149738))) (.seq (.seq (.w4 108582754093171506 249881663509041606 167135098339918314 128989831657361186) (.w4 11613048382230074 59885615956305814 336442301323611534 127440873226801607)) (.seq (.w4 32587413949713458 124774050831073778 190038330530538398 299422358816623410) (.seq (.w4 356568694152302970 299463526258249178 109849498848138521 212710678533066) (.w4 36810088356184994 110277153172815874 128989827362400150 124774050673528378)))))) (.seq (.seq (.seq (.seq (.w4 123188023561757598 165580002479245434 219061214294639366 167135098254725430) (.w4 123923299249235290 76958012421115242 109849498848138521 212710678533066)) (.seq (.w4 36808718203556122 120825480952742286 246924801755650734 133634319042286022) (.w4 139544125304277378 61293184130943202 64397311819718398 118013716240991838))) (.seq (.seq (.w4 356707022140153610 106893487636947442 128427122200220302 128145423900151370) (.w4 119556850759962410 59894253401614230 346294960403711642 111397529635457354)) (.seq (.w4 336443864677819294 17243759165613979 111818900414995966 59463416657684378) (.seq (.w4 83679004910750910 111404603617643918 136589643143653286 305902721434461530) (.w4 249457217728062907 40181435543265962 128990067853033802 19918522987384406))))) (.seq (.seq (.seq (.w4 178955222017812379 59182121984396306 281828579344975446 68196296356470910) (.w4 356702812889351842 114775023139227430 339811273581862442 133217368124493274)) (.seq (.w4 356561787858914366 336437134298523558 57352594780104123 84240666317889270) (.w4 147566905215749206 352090854461898 210902361291555870 305896227611017566))) (.seq (.seq (.w4 128427118098845386 136589643136699974 147607771753948506 23999502328335593) (.w4 74389024808178146 279576762280511310 133358762560266010 256749626412829214)) (.seq (.w4 163752077185716034 303503780412725078 32581920446940050 40180555191616122) (.seq (.w4 311954179925279526 136307618386742274 26673922428440146 147565071396965402) (.w4 291087450 0 0 0))))))))
def a0 : List (Nat × Nat) := [(1930,2819495119154292719485038931320861),(2346,6110722726580005290654212096840265590253010972),(2539,1186375066645793097214615071634795977442722167813148562726378245554186),(325,23203635658601798712787242669962462130997071028254),(1789,23204014756297583151366532924531285453306033709061),(1143,1427420574427208246713491203924448256834510877),(1424,1416251143855014498702842379360790968216576016),(596,436941336054141586757542528616813402652679),(1622,742816011550917675550561902604),(2537,76774390527435207246610529),(2534,1717346598552481545590433391948802708325261340),(2414,4178683994220988350460988691701818),(1048,190836126967062900636248292711290307169724395757723677),(2220,3870605378280514298876201296062818411549175503241465451278686618570532896454543253535)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114773249386554033 305902721603011146 356569325544219994 339953144992408243) (.w4 312511241546180514 133358762595519770 114773249578837926 320821986290369098)) (.seq (.w4 41562281798869494 145171004981845602 108157114162290414 39621771364731998) (.w4 84240125140180719 37655780134160162 10064025380651150 304204091818052890))) (.seq (.seq (.w4 212871766927017170 134900295007544346 114773236433232562 133352835688104522) (.w4 128152381726598046 339811479843573546 194121719147472790 246786945182040394)) (.seq (.w4 327709524486589802 122091607306602142 114771814884612967 297734548471189723) (.w4 141513827428933982 129130006638043030 72413854338878862 95069979697678742)))) (.seq (.seq (.seq (.w4 68197936763439174 119558332534821082 14567328665507214 118008390431867282) (.w4 122099308376169034 110271891731980790 357126477074867102 136589643136175910)) (.seq (.w4 356568796971607386 130258074460594674 304631853508271794 37507831308424810) (.w4 51861766619595682 193304149289534754 220472428997188426 312508200657158570))) (.seq (.seq (.w4 305902262073230070 129130582030624662 339856117252558394 28784422016193849) (.w4 45529945539283922 72279169405231494 118293434745817418 136448356057287946)) (.seq (.w4 336437134298517078 288304814682341966 57352968294436554 305753033143426826) (.seq (.w4 123505162700231199 100840525786422571 262688487139772226 95211524430956706) (.w4 164461666040352638 8942162891444146 321940361156559718 14708336799452790)))))) (.seq (.seq (.seq (.seq (.w4 14009927799740358 4997480099283106 70383776891174 48767023626914834) (.w4 322227612972025182 167135557842306298 128989835944988226 133358762585296442)) (.seq (.w4 57071059462720514 57352968262983450 27517531250827018 11620671925326366) (.w4 110278089265061418 339811758987878902 14049445866842022 109996833605619169))) (.seq (.seq (.w4 214133357816783806 42433355618649134 351863048700190 43418835990548358) (.w4 14009876489372874 128990072381047566 20762947917516374 11614912575767546)) (.seq (.w4 322081128951383158 305896296379262394 108160825091367410 14048831638537882) (.w4 298152375568376773 214590119004543562 115054861771937049 111398702060866734)))) (.seq (.seq (.seq (.w4 109853901129066406 11620633367085838 336437134298519362 279576770891547214) (.w4 356568797246721106 163229633221430334 115619095972351377 91129342948608946)) (.seq (.w4 113791471391148850 163193327691304190 57352534493432770 280146502792316502) (.w4 322078968509434962 111398822430968834 35821614571654282 305896296066522666))) (.seq (.seq (.w4 128151853545882374 356568217439506218 322116996259717618 79314106734020833) (.w4 72270665536965426 141796655316536654 163222129684057226 290421808176505277)) (.seq (.w4 125047219119786526 59888781632283342 112946161684252314 119838364615741983) (.seq (.w4 111403989437451418 4153059707757255 128423351293253534 192775808309595706) (.w4 336441257640141509 313255795808209982 312792690738143997 313216260462677246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20767071299380162 109851491903933502 128151853545882382 305761984143232810) (.w4 270149424202753942 325881066728793638 134906806240355442 136589643140632270)) (.seq (.w4 341924998609806023 64395645167799410 313219490278083838 129975045788208182) (.w4 108157114335298718 35821627456556126 109854944875453994 86352239683765006))) (.seq (.seq (.w4 133352835528860786 43276792894391398 32863498496704798 43417534520033422) (.w4 20759262895606894 17812623425480122 111822430676516874 336437134298522562)) (.seq (.w4 313220826005537975 192602669500272574 43136050933072378 134900295245830050) (.w4 133214580431594434 357124823711682254 20767071093984826 339816547876539454)))) (.seq (.seq (.seq (.w4 322122257603045270 106471434245573961 105352492004084742 100841191549634370) (.w4 119846769635034782 119137846673870130 325881101101764298 58064197657076191)) (.seq (.w4 115336542877059250 157138059399466234 117308302349371858 139684265836748602) (.w4 64671300584541086 117171262956052850 111397787329170722 108864615627951242))) (.seq (.seq (.w4 327682162303239834 59463412352091938 71989173122704430 80017811315558882) (.w4 331128657733946306 108726996270780425 100841191471781150 115056373566474574)) (.seq (.w4 305058610212572310 128433856706052870 20767071000137290 241999518008282174) (.seq (.w4 128989849001067706 39624997043120022 280139712276793166 98169610169288930) (.w4 237075685976639070 128148623531246630 305762563777564458 320820933840020826)))))) (.seq (.seq (.seq (.seq (.w4 238764484297139395 81137943194706398 133211668526861646 251008893724757710) (.w4 330948771689598994 106899912839202466 271697889655065658 192749325516735054)) (.seq (.w4 79279701016257882 64389958669502722 305058068860439750 111962365067072474) (.w4 140391857622816338 32722803970089926 170795046250283014 59041818145393602))) (.seq (.seq (.w4 65797071558085498 279576762280511182 128433856902536986 20767071000137290) (.w4 46094849773079614 110971683554007774 356562363206017710 237073508393492982)) (.seq (.w4 128148623531246630 322088009347567402 296860652582544826 111398689293534058) (.seq (.w4 76498114685011230 80153171681285070 107179682712192858 27233200176172946) (.w4 35683119056228046 111959307074733242 43136050963615638 35827481268524962))))) (.seq (.seq (.seq (.w4 59612430296614694 119840752436840706 312370418116926182 233976093752891986) (.w4 128989848837235650 20767071093984826 110278089577801146 65339826311471602)) (.seq (.w4 162764913456647174 341924161158055510 136589643120314574 43136050963612958) (.w4 72552140298852258 157137757775956226 83387947656348334 91129969845537846))) (.seq (.seq (.w4 116745403849967262 357124737637748026 242001476353203754 129136178285577206) (.w4 242288921647189586 634459232207974 136449163345598970 213850628619045270)) (.seq (.w4 341641560800167130 212866767545238886 35827958214102122 320821475204465950) (.seq (.w4 59472022454116850 113367656868284206 142675263906843914 65909390307694581) (.w4 158964988172635010 64255723774092478 228772178331109022 140284371552898886))))))))
def a1 : List (Nat × Nat) := [(1979,17678427440191680196070932891275461689215213020253467309236229),(1379,792320314347832160783276810271),(1753,557711925968725741407346775921128655542960642770398695390841773363989198345191460),(2414,510093261013304241999632408655),(1524,39879132026016935130520257553244725253),(1369,42014341632661621106384913),(2225,23295314152794348557364747670211344358442000777274),(2288,4178683994220988350452741146361902),(2352,4746593940515504183445655426555962),(1156,358559862165379473298763537105656870138150045808909936199394531079348778217780219876710146076),(569,4178683994220988485577773605838906),(2109,42373909264277232832125679585161469982),(996,10348737539789050221861633901400731947404766545220524621753259033824859000073586393074080548496932295087073810926462621643595950092368119276395475134699678705254405)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 192743342539739025 42574179189856990 312374253521404066 271696983417753174) (.w4 305896296379253326 133352887245668550 71702362263242 494177039615170)) (.seq (.w4 237073508393490366 128148623531246630 357124823539978026 353327950270358) (.w4 331088353905673418 322079148736324954 80159330733598138 59463412324271567))) (.seq (.seq (.w4 140283675773962574 59746575027474961 86345548002959606 128145548458271770) (.w4 134901162579005226 330952942126535187 64251630670251682 186550858807838366)) (.seq (.w4 43709416242087374 351845899109734 201044818562973710 111825858218497982) (.w4 312374249499201274 5701008812999782 241998130587567290 133217861803907578)))) (.seq (.seq (.seq (.w4 357124639028088526 128989835944857382 35821859171536470 305896296066522666) (.w4 336443847529534822 23858622012432882 142925621832124494 174727419404159318)) (.seq (.w4 305902261867318426 113366617570836643 84236718199770366 84240364561736378) (.w4 59609720210660518 57633755980964526 138558327435889106 305901463152821854))) (.seq (.seq (.w4 336436331144482506 24140109799729046 109988913504131170 119846765600115666) (.w4 108723126685863214 214842194906390214 136445628744140026 305763074776436290)) (.seq (.w4 134906806240348566 136589643140632270 286335270391096666 343614187799381906) (.seq (.w4 59471134450714970 159002431734090814 113789770549503525 325178221250417062) (.w4 325885821392719610 44828208006764506 296331240887752538 192749819360126166)))))) (.seq (.seq (.seq (.seq (.w4 129137015783890474 136449163345595970 133217368124493602 356568693970243278) (.w4 312938959323637670 126427279040905994 109846449401301810 331833148397134322)) (.seq (.w4 64390478342198553 197385497989780763 190069837272914706 128989849010113810) (.w4 119416113303850558 80019172870137458 174734115244148318 83670251506703510))) (.seq (.seq (.w4 356568599484901286 72278031385693698 124492575672311330 197423581556843962) (.w4 184303633227517373 74805652867487850 203580150750059542 493889040614762)) (.seq (.w4 258606129168580610 269304605008530950 112945195319759382 119425549364953678) (.seq (.w4 139263848873797234 94647702830649210 57353758555965018 257484567408085642) (.w4 114492500190496422 133359037403308534 356567757590170622 120546647495318711))))) (.seq (.seq (.seq (.w4 123780972650104934 257628238125796394 27381333605293054 20762226347412538) (.w4 327436334536917322 85641134936100734 257484567408085650 357123930115081894)) (.seq (.w4 126182039920643254 72278031189615518 133358105644568018 123751330025901626) (.w4 257766334294727342 190076103527046298 197392219530397478 279296442650003682))) (.seq (.seq (.w4 20762849253725030 333340235181262490 72278031385693698 83679004705489226) (.w4 124493207032503842 356567762176124250 134476652499342827 198369492184243383)) (.seq (.w4 299985867124710994 20762041660670730 264941913749684554 106049556557536850) (.seq (.w4 270155644193409718 86345548015410358 119421782686764138 59886354720564850) (.w4 59472487433838114 126182039920643254 336442296832566174 197428847218331090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 266918793630000141 301390364284749002 245236896733003786 221313056982633794) (.w4 20769678136121374 126181331047220890 124492575672312734 27379465461638586)) (.seq (.w4 245281139142369778 89582639102626297 110974333593522750 217399519578930) (.w4 31883210863480450 126322571192631298 166002236288732250 88597480936379650))) (.seq (.seq (.w4 92543430806013534 110131149925846726 284364276677545054 301397477020864390) (.w4 333340235181131418 119418316582751294 245238984153438262 27383231980569166)) (.seq (.w4 336438989616521714 357124454169913238 164355537454829010 92572056583473733) (.w4 215968674651381493 126313989847977186 106471305385020838 166002236313897214)))) (.seq (.seq (.seq (.w4 57780399117899010 88596050732977090 92543430806013534 167129832702415422) (.w4 136026079187766330 324756021694762802 59744878711217570 64672241316596918)) (.seq (.w4 135888700170111310 126171792046624314 12323861073044382 357132258314622442) (.w4 133358105644568018 493128957071935 202173884020359694 306737362312955234))) (.seq (.seq (.w4 126454010059103766 245238984154354238 112952101627167498 339814516091463590) (.w4 305763075050381814 330385391269811690 634360259483854 129130582213990906)) (.seq (.w4 25128528766734911 272266706532108610 343475052373150946 66079246621154790) (.seq (.w4 94930328609556058 138143755717906158 112945199636221026 356568217243681358) (.w4 100848677581300210 225717082170919454 165163991815751501 223851283946735538)))))) (.seq (.seq (.seq (.seq (.w4 225677577071434662 20769678115671006 126181331047220890 108869778162000798) (.w4 124489792540444454 28921908309599578 356567762176118082 107181202213410282)) (.seq (.w4 27241008519121938 119416113414475174 20762144949740890 305763075050376706) (.w4 245238666383133718 327678945633575414 108158583078200062 357125235805329678))) (.seq (.seq (.w4 356568599484892826 305755558857608706 124489792540444454 225718014354073018) (.w4 107740189005909437 57071519243898278 281830138598985434 314768590672699518)) (.seq (.w4 119417582161168274 225673402483808654 133215516818474790 59462222670400570) (.seq (.w4 126182039920643254 336442296832566174 108869782670740946 139265226408039914) (.w4 85922188849390558 66219000517035610 272258786648590050 73712490709918))))) (.seq (.seq (.seq (.w4 218079372032541446 117728874249915366 119416113231242074 20769678115671098) (.w4 356568599484892826 305755558857608706 72554292157156374 339814464845847354)) (.seq (.w4 215829078722847222 108158583092741934 86346565887528654 28922393758963703) (.w4 215824582965789002 336436764995820346 356568599484901286 305755558857608706))) (.seq (.seq (.w4 332885369414296054 248473081550149554 198089232483418118 267621355716805538) (.w4 336436610203976486 126171791920932098 26679544706180538 248516551211947498)) (.seq (.w4 311244733195160929 221314418751767326 320814955163487810 305763074776435758) (.seq (.w4 305896296299955878 120516025438381402 184296499178315934 146833351647232906) (.w4 310084970 0 0 0))))))))
def a2 : List (Nat × Nat) := [(996,2843658106655745981553475689912923092571881488),(40,21595191754857246595454126582387577475651996045352041225371664),(2219,585328044932111647194917254512769394507792),(1721,8835094768464902206206753508173551120436386993678584337852277953334050832),(1833,190836126978213273235452722386695313729393198134312990),(1129,104913270201939138638135018743807992428434507518357715384818450460),(2414,62267243776038115478347855),(2288,15529715005814323833378877447035420346290953863173),(1350,1094416073084171366265869393978),(1837,38219929810485968266933255282667651211),(657,5172640920948773903405458912436363),(1167,65003858526567028852588371331722872011516935303723729652090486789),(1533,5172596343016883862882115562643595),(1402,62267243776038115478347834),(1765,510093261013304258493380567086),(2223,841212804716585438970921603341759473962124658970999311286655461591994222875197445),(2087,56452835706783892562764274393967001287586083618200190360490249284252033912567052577800217),(2365,158982600293001999151833136)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211121574975677 312938771132777386 116040384946178438 68612139114105970) (.w4 167832360497386006 324760277872348234 74381830721180518 132787798356067934)) (.seq (.w4 26673101989678074 59887871081649642 320814955454598326 84234687776367090) (.w4 110278192577715094 12317826951094774 100136790041536406 324760277991099018))) (.seq (.seq (.w4 77479043271922339 116040153096852046 38495480590968598 216810445196952458) (.w4 114490580387305618 305753007633147138 162452863416470530 24841929886861470)) (.seq (.w4 301116525839976918 139826970390236098 239438842336054314 281267725490785234) (.w4 88315499352232458 123787810144454810 110128057619778602 139826957566544218)))) (.seq (.seq (.seq (.w4 222862470877847919 33707927828237914 211125597962742 32581727165022210) (.w4 216810011506581870 290415125239762830 133211329127190206 20762226347412446)) (.seq (.w4 327431790375143066 114491774403415758 320814955476231426 248474606542594546) (.w4 305896296363662882 83953821421643686 164877745276002566 276058651550223350))) (.seq (.seq (.w4 327708983298033938 133076570482745098 91129604681572414 108159330462666002) (.w4 133216315628526486 20769678114491358 356568599484892826 305755558857608706)) (.seq (.w4 339814524845892954 133493924128858614 59182332405685294 72727920376613854) (.seq (.w4 281266501239378597 57634700952412618 117728732282685458 108297851635699010) (.w4 132789142730637738 110137351881428490 333340235144832934 110277612621866902)))))) (.seq (.seq (.seq (.seq (.w4 109715242656408050 130683907415709162 188099048396333387 33997253991930062) (.w4 42297252444569614 34270826145977986 137007947061600746 128150844275102806)) (.seq (.w4 12321159697466446 112801910832434270 233561933527483650 191759141148530174) (.w4 52848526943000554 51158508674942338 347839232968163342 128286157093673546))) (.seq (.seq (.w4 45109807459009102 214035870640054770 70392555311509 234679794045878318) (.w4 46661008006909746 140107573686372430 290416929023396882 117728989980731046)) (.seq (.w4 59887102056014314 133352835655998358 357124823568550878 333340235180868174) (.seq (.w4 305896296345964034 197385141627987386 132789262964303766 11610845233055023) (.w4 28228030707080190 110271874533098798 339814516091463002 305763075050381814))))) (.seq (.seq (.seq (.w4 85789426019440106 88456747742470026 285066705442638506 133352835493071658) (.w4 284116770396376826 272828359536354325 305474311278888738 108159330603568650)) (.seq (.w4 271419829113784330 134900295020520278 114491761584574142 339814516382564942) (.w4 305902262089354378 106899912886521546 147116759588742490 114775229297657654))) (.seq (.seq (.w4 305752822684000438 86064236455731702 57352328504223066 133352994577123978) (.w4 118017891002912855 29208838021514906 119558478541555718 305756086956002702)) (.seq (.w4 106899912886526454 59047917010363738 138423843248473694 223709952865963726) (.seq (.w4 125189631817220926 252810085015429618 113512495999555798 339819498289564874) (.w4 311532603241603574 305755558661662614 197429779242354358 157700266396425225))))))) (.seq (.seq (.seq (.seq (.seq (.w4 40322181927208202 125189631894159690 113332915977259998 132788025973482342) (.w4 106899457573590506 59047917010888026 138423843248473694 311532603241598670)) (.seq (.w4 110278720708749206 223709952807248370 252525951196273678 45392652624793366) (.w4 29210740759798958 122515606429041786 305761700672510870 336436228043776502))) (.seq (.seq (.w4 279859882279111774 248518101695664214 124767672604234489 114212554325924875) (.w4 60449725741339122 57353195910793614 133352994577123978 170898212478585406)) (.seq (.w4 252838610943543822 305755009038230786 110418350095409654 90010164659030414) (.w4 138423843248473694 76775337767571150 25125384851756186 332634026639950518)))) (.seq (.seq (.seq (.w4 352057960394459994 300132566138030578 67064177120581958 125189812143725870) (.w4 239608891855013918 87751638882395942 110130346768404170 86065194037480542)) (.seq (.w4 86907200855542866 89018800052307846 57916364876876562 147143949700630262) (.w4 64812433089825794 272827204254770522 94929186178670354 357125446312075010))) (.seq (.seq (.w4 27376738157405086 227688953097953778 12321477583768749 67768500212272126) (.w4 336434943802017742 272827204254770434 94929186178670354 320815174316400386)) (.seq (.w4 357124746435568118 117417198128532542 271273714376974778 333347008412981574) (.seq (.w4 279864821620090198 279296442650003966 305902721442451294 110278720708749206) (.w4 302237489855439346 272827204153576834 336435592617992694 94929186178670354)))))) (.seq (.seq (.seq (.seq (.w4 133359668825104130 165023537806220875 86913939682035354 138423843248473694) (.w4 113477183881285326 257627555306480958 305761700545897730 110418826836779510)) (.seq (.w4 112806468105474134 94929186185092682 133359668825104130 170929486312481694) (.w4 252839830884257498 60456258244643538 356568217228878326 110981776767650882))) (.seq (.seq (.w4 57353195910799122 357125601062095498 8521414047665870 222998573929529390) (.w4 214696148774492046 128141489621894166 183175882176266242 111115818538176462)) (.seq (.w4 301675571709545490 335451276090083774 45114226966337062 122093484258043138) (.seq (.w4 111397087425012374 110981776767650882 27518669442719506 112806468105478642) (.w4 94929186185092682 133359668825104130 247631211307705246 165728449304005638))))) (.seq (.seq (.seq (.w4 110271629838059846 110974136043506654 94929186157954702 60310083370688258) (.w4 162592042080864834 125189313858703366 352618844415006346 148829896306401246)) (.seq (.w4 247630967563815906 108016398357174302 111397082944703550 59042763026926658) (.w4 94929186160314246 147145113685925634 64812433089825794 311527487840526098))) (.seq (.seq (.w4 336443864724996878 272828952278147998 248474241263372239 70270775023967774) (.w4 165728565399854098 110418826836779510 176003110772736782 57353483843865734)) (.seq (.w4 357125601062095498 165763084119379662 184295743177163609 83812479512549834) (.seq (.w4 149677709851561098 59466354250033002 333344603213203902 60311071197957506) (.w4 154373122 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1192,4746653368588934831546731441897614),(516,27620719006538942410375354547173232444525444775327771763490832),(2130,2256107339102120137323282835863308277023429787310895661085),(2170,1471299743073197085477587414290433821665190462086904528925),(1520,16070643368589056926561516251705477732249614657980789589868549),(2018,42374274397168003029339898614650323103),(2537,7600981906254652768353),(1045,579418507860788910421333983281),(2414,1557165144279280377689450528737729249973104417770087759901),(943,856060591251194897243835617282510441994824606939420246273313839742992),(1795,1054452724688965023064468924742294384340383818490176593949),(1794,43299829677648774369573984987568393897758534729786),(1796,42373888962060589031576573096178958352),(1938,4746591463123235122338108797304878),(2213,4746591463123235257448296641675310),(1177,257600176572956272164289828646323584867425228243973732815070239885774892778248382652540867031864887853101)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 27519549984416405 305902262010842246 110411920725445694 61581192011254158) (.w4 57353483660102054 133352994577123978 272865687181135958 320117499846790713)) (.seq (.w4 11620560479918298 305756086951150398 106899912886526454 279859882279118170) (.w4 272830502809047126 336012155905022171 165756899352584690 333762864349257781))) (.seq (.seq (.w4 330419700340827310 5288472858267193 278449123157937362 116750136836432366) (.w4 156153614494534994 108723105051511814 60034269263499422 106899912865547930)) (.seq (.w4 61575277631704122 96900065063536470 138423843248473694 132787802492047054) (.w4 305762366336078438 110411946333509850 279865830808692630 335279470081288102)))) (.seq (.seq (.seq (.w4 115197098147522366 223853148013534106 336436331305181682 147149584721316930) (.w4 223886485727422374 119137941141787385 335873334119144347 248613127811048622)) (.seq (.w4 223845790815429890 320814470097740274 336435592414694466 95069932433771602) (.w4 279296442650003966 357125867214147422 119950356924147606 12322224958407478))) (.seq (.seq (.w4 336436331305181682 11620597965367190 305902261875576134 319730656589319230) (.w4 230179725034196121 248622529508351130 86064343633830390 86913939705242970)) (.seq (.w4 305753033372143702 223846417809352598 279296442650004162 320815174520082270) (.seq (.w4 348538020068367259 272961241400282438 305752569496405070 336442756394066422) (.w4 319731287753566102 264836576447761689 335877040532688117 319693286090546330)))))) (.seq (.seq (.seq (.seq (.w4 27519550061611582 305902261965229190 138277952009735230 279859882489612686) (.w4 96900412963489382 138423843248473694 356569325364776654 133919632782106186)) (.seq (.w4 355021170192223962 110418350277595174 57353522325424526 133352994577123978) (.w4 336441506516240050 235528119094775847 136174156639174658 116471015594069782))) (.seq (.seq (.w4 112099503372837262 147427086989338410 305902261838481050 356561787858914366) (.w4 61576037817322562 57352830836214270 133352994577123978 279858473483176982)) (.seq (.w4 302237266544534874 27377050439879854 108299578482564234 87751638752634666) (.seq (.w4 305762456586751214 110136875118698998 90003502931577922 279296442650003554) (.w4 356562917260726110 64811454035201046 336443864653568218 112100727506117975))))) (.seq (.seq (.seq (.w4 87754323248742950 127582680111841286 315044778503507134 110268198190261054) (.w4 110981776767650882 94929186176311058 133359668825104130 27521010373037078)) (.seq (.w4 124774665011406166 127553037479388062 317441486076321134 138284372971949530) (.w4 279296446945233294 60314339678555998 279863326826112346 81004452620198))) (.seq (.seq (.w4 38781508347301434 355576778940973406 108863073945979326 264841309341157042) (.w4 25129911680047641 31880561116250818 149677739908204446 87751638750532178)) (.seq (.w4 272968439751320906 317443577657498778 336295670866973578 108867278444497474) (.seq (.w4 75508619724660298 57633880610638262 110974406612158046 305902262017400578) (.w4 110136875118694094 138419539705669526 147186495899502990 156151844954639549))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59329366198787366 57071665098066334 285066709773649510 60449695542877142) (.w4 122093660379351046 133217368124493274 106899912886521550 336435592414826330)) (.seq (.w4 8801252441427050 142225907449141406 192036541247848650 258751835903426582) (.w4 106898199280950462 108016655924137018 118687563282055946 336055273244787518))) (.seq (.seq (.w4 60449721543892297 223989676382037326 339812879968964154 111397082944709534) (.w4 12315365621566530 88314524212463682 96345486023794426 336443847350094954)) (.seq (.w4 133217363829656638 205803763952455514 289711815718148322 305895140770652494) (.seq (.w4 86064343630679102 96335444391044442 112952715989549834 250727569218308806) (.w4 336015521944014210 195417359166807370 72418592600955102 305895892328449718))))) (.seq (.seq (.seq (.w4 110130346964487230 20762192197257614 356567757590170290 352477046041909471) (.w4 136169801485456082 151226341943348354 96484703090837350 72418674231542890)) (.seq (.w4 121671379173051086 305754871419441322 167129029552316918 129552270462749762) (.w4 96195875086992454 279014765809830326 60310233689689170 97327623753803098))) (.seq (.seq (.w4 156292453406018758 87470653471401402 88314524211415726 349806414009540346) (.w4 133217367865229662 111826201697783642 147143984291054158 110278720708749206)) (.seq (.w4 335310971414225394 110975562198879566 264907190936341566 88457224539539046) (.seq (.w4 60028591345051338 133352835484944026 138419539705662558 110977523912640910) (.w4 113374279685310246 113789774871727278 106893487636817338 339849262437698626)))))) (.seq (.seq (.seq (.seq (.w4 301677766374002145 72411269644093838 125053343789781339 291962619249886822) (.w4 133210242634555130 86065198358400718 281933588005717658 122373460461559850)) (.seq (.w4 87751655830130050 81143937765837198 115056356382151962 39794738266705070) (.w4 303790405096246537 86065039406467082 195451001658869426 121671293359951101))) (.seq (.seq (.w4 305895608907797938 195459454128956318 59607684365754349 113789744808397974) (.w4 223984926362244530 305755133376406786 110137351860068854 147151942657845142)) (.seq (.w4 349384201711687903 336436331305045546 114774099768708190 305902721429612454) (.seq (.w4 309140276573545043 27517578753412422 87753120709026290 357130712111844542) (.w4 309131866979082835 122091985498213566 133217368124493274 86071855727709246))))) (.seq (.seq (.seq (.w4 147144456740349862 158259822413322462 131243568402339462 30470789402793942) (.w4 77938815730110 184301794860142138 45114094013848010 38779687352730190)) (.seq (.w4 110277157249291770 111826201717187486 223984552488669270 335137654574883314) (.w4 92398054604481862 284926431886248510 264940286830122466 122093372534621854))) (.seq (.seq (.w4 133217368124493274 106899912886521550 138419539705669526 111826201950226830) (.w4 15948767473111126 214276144061546510 205973224903219478 45112419005306706)) (.seq (.w4 27520688309076558 305902261965360262 336436228239854654 224023387582048150) (.seq (.w4 286193331438297945 87751638910045738 124773406368795838 320814470097740274) (.w4 293702750 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1177,190083635620155065792721205619751733127080497583087645),(2347,433577604377024095707894978706717853069529791437909600697134230192095140547624976),(1033,42207735462587474547459111761797414928),(827,5285574733803113211729633979584253255651639312),(1045,70729724513340519701291066),(684,39050271342585728406552202931020972078),(2485,128718378412784464757837901597951231895373947123114013),(62,5464006561503542173432349050778733886214455342),(943,470632203466792394746059037223517463887557114398817002162711102127449077742534672),(1110,2843664914629375483717356423413295646390157370),(1591,61964827727568740186275886),(2240,96683788879892171446006046641412073229638214001406571078750568477)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 357124003176981249 223988203209958746 287430759873708382 113507728626229630) (.w4 318421528895491386 147151311479706214 333337117187834422 357124746435568386)) (.seq (.w4 127970619969571902 112105924397573934 150098290380573138 305895608907800506) (.w4 110411924845825738 19918845070741338 60316895344662750 286235134394569318))) (.seq (.seq (.w4 314654447371096541 333340256866864613 110415395348882158 305896296379262886) (.w4 101550074942956018 87760593888648455 286197660578680290 86070309395039922)) (.seq (.w4 315332515427198298 110278720708749206 17948600838627826 214277307819819534) (.w4 128141489781671266 45112994514408966 112807137824414718 27373817588421222)))) (.seq (.seq (.seq (.w4 336442756394066422 223984320592415850 285038222571676146 88461601055903602) (.w4 335310452848140190 110271891731975494 138419539705662558 165757470408247694)) (.seq (.w4 60316027605687661 64390345216823910 118012273197647886 165756989361556954) (.w4 216528188610911193 279014770105064810 87751638669135550 138277943245213386))) (.seq (.seq (.w4 19917676839636830 223993335746077954 305902721631588438 110278720708749206) (.w4 107178633797149170 16263870963066746 269163833181933198 335307420596110446)) (.seq (.w4 115197098152756026 19917767057542858 223993335746077954 305902721631588438) (.seq (.w4 110278720708749206 100137374345699826 125053773494946254 60030579778718986) (.w4 133218265569625754 333337348987621210 147147879809618534 356567762158429530)))))) (.seq (.seq (.seq (.seq (.w4 305755558891424834 352901951697757499 328138175141709414 133352835484944026) (.w4 72552801748454366 138706807601071918 197950792908089210 60309275855488814)) (.seq (.w4 304347823099651963 59463669801625390 114212056067017150 335310366745110394) (.w4 133217367994082562 110137352056147006 108864937963752514 356567757773275702))) (.seq (.seq (.w4 98454567346479874 127440740175650738 138419539727027482 335344464524675470) (.w4 88457121405017449 353893019696308266 133210710695806634 86065198358400718)) (.seq (.w4 98454567523289102 113366991340117938 335317238967766214 133358105612847118) (.seq (.w4 138277952009735230 97048765420474206 177965240787182907 60027182638499414) (.w4 96479033778964926 117449250421410334 305757251088223706 320814469936914934))))) (.seq (.seq (.seq (.w4 86065194037487510 315326833361758118 119559174575526503 315041260683726014) (.w4 305755794900846374 106899912886526454 151901168454141966 214278832533209598)) (.seq (.w4 205973224903219590 45112419005306706 177998578168571138 263115484103118013) (.w4 261423533205558666 27519610075817274 223984320749048422 305902261893794922))) (.seq (.seq (.w4 356568694166326334 147187127029927006 200199758144411277 203021379912531970) (.w4 128152197070917430 116329406434839590 111962348030723954 108723130763773982)) (.seq (.w4 59470408873876574 110411924845693374 26673102050496346 94647702631555570) (.seq (.w4 57915544565909206 28502247017088758 247068099015149234 57353273397020466) (.w4 133352994577123978 336442301323611462 114771449968109303 119558474521585398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127441689177957654 320814470097740274 147144392105338202 279859882508353886) (.w4 53419365798487974 350967373735465150 203021379652626105 262830818211866358)) (.seq (.w4 72834968191046822 287037524377275506 60032336357040682 122514747506493082) (.w4 333059172572930926 334041062429500658 61575397867980398 95210661124704642))) (.seq (.seq (.w4 279296932311272066 110271891892805394 138418689512645534 305756683865106342) (.w4 226202096943956318 316316741507286894 119558706416002854 318707122747936890)) (.seq (.w4 133211307722606234 86064343630679102 147141858285135782 111826815809430002) (.seq (.w4 96485338930417194 20627553494410083 127579403221798078 320814470097735206) (.w4 356562917161379162 128116025856565746 108024618906357554 128430360644327875))))) (.seq (.seq (.seq (.w4 224130730747726846 232009703297060410 74806740439993430 66922426122832294) (.w4 197113514780199930 72419090957672554 96478226235067086 333059172572925338)) (.seq (.w4 318700676198769906 133217367893675114 111396984359685182 357124003202927682) (.w4 305756683865105754 119523080770617694 100706883535970518 279859882279112230))) (.seq (.seq (.w4 319968657936786275 110417894781557546 110974857808513422 94929186176311058) (.w4 226274766513708802 148550397066939545 115054741509704494 333346905420401826)) (.seq (.w4 110974325216051790 305902262017400578 336442756394061518 147151942683921474) (.seq (.w4 57924357769333758 72418279264262431 295763557766202478 110277153054204762) (.w4 357124003176975454 356558802694907226 305896820243891822 352908053828051870)))))) (.seq (.seq (.seq (.seq (.w4 107315012838958486 57923743910136206 320820439936080158 75224393754007) (.w4 263400373677138178 338547530803780710 336442756394066422 147141858304396354)) (.seq (.w4 111826815809430002 96482507503671582 110411946494337926 319862958544849294) (.w4 65094711380874721 88316169168036050 305902691513343822 86065194034204362))) (.seq (.seq (.w4 110418732264131630 59464267026992190 122343143393527466 92686397391185710) (.w4 305895608908323266 232043895619127694 110982262294252697 285065541535211258)) (.seq (.w4 115055106581007146 333346905425775778 226238474226434638 133217368124491374) (.seq (.w4 138277951813652174 336443864473079646 356558802658463830 114774099960301167) (.w4 305902262050169670 110418827032857662 333029697283883358 128289471908905526))))) (.seq (.seq (.seq (.w4 87750637997205062 12324179171019966 336436335369195606 320820435625125782) (.w4 352593114630922742 114774396339685962 320820719109082510 147141420179596102)) (.seq (.w4 336443864495752814 305761528666072982 332783491684279111 57923125398143566) (.w4 110277157522571614 110419441227735966 157661548350482342 351210404649572454))) (.seq (.seq (.w4 349381169427844178 317155656175783238 110277153042794942 357124746207241562) (.w4 127579402936454426 147151925673927158 182044407361215979 88462026307344010)) (.seq (.w4 119565183194957414 220606109924133958 6545081338758330 60450898167009078) (.seq (.w4 70383777153034 33144681496251962 333064777428304810 114772050978476046) (.w4 250977770 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2235,174245675650106047989847980500900311834653),(1857,77077691902505088734978187),(1406,319899822838462291641238890710416939876380),(1264,12053089792898384730714012493629612139824753438479166302691356),(1045,7564065884712980979770),(2493,1434529578852051581123636764483957033741046148838203793412),(1723,128721027507146693052297796644431931834277804680364037),(2264,23295358752923782304426734586592614593501942210589),(2272,1563321319566822356924188627531634319809835112117876252718),(2246,2596341570885789530179115449425952),(87,7564065884712980979741),(1914,9545578058929123300544763148721469434898713481873526977626378296636978674497976059545603652533201935141794037768)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133211926142721513 110413659987971134 26680652603002714 59611657467007062) (.w4 118012273163707738 269477481936790006 92255392953208957 110412629356912386)) (.seq (.w4 324897539663302494 144609979135631402 60034217606056658 110277153042794942) (.w4 357124003176982422 127440576834119002 12324320893930778 195281779094560234))) (.seq (.seq (.w4 285065541535205890 144609979135626026 333058992133311186 324895994433306990) (.w4 133217363663461866 110419441017097934 357124003203059546 305896532407428442)) (.seq (.w4 306991870275167134 303785517515082834 178106794354871694 110271715540802906) (.w4 357124746207241562 305763074888631030 12324320893930778 100137391459507690)))) (.seq (.seq (.seq (.w4 279865019185040010 87297863636160206 64535605513096066 72411269617880030) (.w4 356812185307386822 88314524199487554 178105501502217978 11611708521257102)) (.seq (.w4 122092745696021830 107315012838957878 356561791979168242 86065194037480542) (.w4 118010203041638310 336433342021837302 348792360545361386 247493069050021358))) (.seq (.seq (.w4 334893639192349714 110982232007707138 110411924845830642 118010202984746846) (.w4 305902721431963318 197111392222291290 67204059910972718 278029478843713394)) (.seq (.w4 119558341137074762 12887644520648078 112951513220842058 118010203155537242) (.seq (.w4 320814469936914934 357124003176975326 356562917161379162 60842003141698034) (.w4 83952134660754438 116745657444671006 118431466368607934 26672380539904502)))))) (.seq (.seq (.seq (.seq (.w4 333337374688743510 110271191860321770 60026353488962034 94929186152195418) (.w4 133359668825104130 203014366174944799 83949913951637050 20759593459057570)) (.seq (.w4 118572074931887451 108305316415211794 239046281347400598 86916203302298042) (.w4 94929186152187734 138418680733572866 87750457522064430 264383538811700890))) (.seq (.seq (.w4 110408935734840402 305896296360519590 305760416303884182 118300628701845807) (.w4 119840915829203767 97322183253762490 59464266822392110 333340127997533622)) (.seq (.w4 336443864495751518 147151925660027966 145423932541443562 226802085398521718) (.w4 305896317768244662 333337117116278106 110271191860321770 226844545417945586)))) (.seq (.seq (.seq (.w4 20761341734096441 282958005404737087 272398394696729266 156151368014695254) (.w4 188521432858823330 169945033437020970 66642810766566494 97322183141958074)) (.seq (.w4 320820440142782570 138418719366646750 12319020644239758 356566649773556302) (.w4 87759154908695618 111826201673533082 86908334726913810 76633712122857054))) (.seq (.seq (.w4 88033040668363414 279014774400158470 99336381015068362 99294036990436025) (.w4 147151311479707950 356566649773556062 305755558891424834 318563743849683247)) (.seq (.w4 333064979272240234 109714207495621654 333337374688743510 110271191860321770) (.seq (.w4 336434797772349938 175997264175015846 94929186175781570 320815174447603230) (.w4 336443864473079646 305759114833759366 1060166758800874 17522841870863962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198375685327224866 305896317774662762 147141858071356318 356568599397597534) (.w4 59464954269600834 226799839126693210 145003077252227570 38357560661313006)) (.seq (.w4 118438166658352550 303785263971372026 349389724855899618 133217368092385042) (.w4 138277981875282846 12319020644239758 110419441224843854 336434780639799206))) (.seq (.seq (.w4 305759114833759366 355436148825234922 117029340045058746 109714207537040794) (.w4 269452094097789014 305755558661662614 336434797772343742 80076696692646)) (.seq (.w4 271281673096724810 110277157449043078 147151942657844570 356566649482445150) (.w4 261986310486991346 333201555092868266 66219485895530814 264377130791012078)))) (.seq (.seq (.seq (.w4 133211419394516738 109709096375881422 60448570186597110 278028869004500890) (.w4 147144559692942490 333346076492237974 110271191860321770 336436227952550386)) (.seq (.w4 197111392163047334 200484016113131038 86064236281007266 113365865896153174) (.w4 269452094371207470 110278720708749206 200526003665052146 111819398445605725))) (.seq (.seq (.w4 108870611579371850 226801922136282690 147144392315838966 269452094105649502) (.w4 110278720708749206 267615895920550386 92260890663790374 147151311479704658)) (.seq (.w4 356566649773556062 97470041605213250 145000916965333294 51305409590003182) (.seq (.w4 198377060044178498 107884306514773250 288447497589563434 111818144445701966) (.w4 320815170177405894 26672380544617438 269452094105653334 305755558661662614)))))) (.seq (.seq (.seq (.seq (.w4 60026353488959790 118683006642890074 110982356754308534 269452094223361370) (.w4 110278720708749206 12323865451504114 312792463316658039 318570152094801926)) (.seq (.w4 86070309427416318 20759155479088174 110419441165346050 87756745614101566) (.w4 357131643876869786 288865672790447683 11614255401476958 108870611296920406))) (.seq (.seq (.w4 305894745619895874 357124746416819262 20759155479088174 200525067682782698) (.w4 24418613695026189 184299196302560274 45111680308024738 112663454053238670)) (.seq (.w4 195279181552094406 267614406513331354 64538861042992742 138418581949320274) (.seq (.w4 226799096129323766 305899049226798750 110419441165346050 60447127343008830) (.w4 264347110230271910 113512951514203246 226807003210647330 86064236281007266))))) (.seq (.seq (.seq (.w4 113365865808203862 269452094371206722 110278720708749206 226843913987498482) (.w4 111819398445605725 108870611579371850 200484011813837102 12322752965321986)) (.seq (.w4 357124746240527406 336436331305181682 257484051010791318 123926984315439422) (.w4 10773777577220006 124772044863900998 106899912886526454 110417890456700570))) (.seq (.seq (.w4 299672657894114982 136449154748057014 174730469030924375 119701724312439770) (.w4 119137902470045970 128144852673569750 57071909871226666 279576770886311706)) (.seq (.w4 299670175193828434 124912915545523638 278175907215909138 93670795174678974) (.seq (.w4 57072425352758990 49893074117920082 214492827813218 10769830253102330) (.w4 298159595641834502 59891160740995778 106899912886526454 159844417123198886))))))))
def a6 : List (Nat × Nat) := [(1265,77077655009016942322638993),(1738,631415616362043221803038548107),(1878,3579458820137344106470052149862137931061493776),(1935,240216064415856147434832881127417113831661742638465040),(2537,923347886317502561),(1713,34065524307240202487431598608254189597),(1045,285880501668966818571437757520967901766000832431063070),(1135,694302968832127338738558023572454189639588246199630906139819322351621)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 356567757590172093 128144852676448034 118681765378068266 108297825957781630) (.w4 121677113116527042 128146360357293450 305902261883964482 356561787858914366)) (.seq (.w4 159852869574272934 269340472280554981 116041913981541825 126460898974958278) (.w4 95352691520642534 322079492353492570 110692931635055238 120551569673490294))) (.seq (.seq (.w4 133356628006343526 10767051434165926 123788845296061494 126174433442857778) (.w4 236659417511437214 356561792187698686 106893921556565314 305897808188999322)) (.seq (.w4 205835416567324135 126454907657195910 106049114212075110 258615170163351038) (.w4 86345414875488590 123786839554067562 335028947573607950 20762423822195250)))) (.seq (.seq (.seq (.w4 126178380550178822 133358105445469650 357124639028087870 305753028878470122) (.w4 336434793570838422 123926696556790579 109008810678490302 29203357468006278)) (.seq (.w4 88316667442169438 291968434451319350 72272112711704678 126737916016271394) (.w4 320814469936914934 59885616251479958 87760091189022554 289430464192152370))) (.seq (.seq (.w4 59885616018824210 107881944179971975 291965934814039130 127160141374234462) (.w4 59464850960486090 136029248636127630 257866554142428950 74803351709881862)) (.seq (.w4 180358478054631242 350087304923652202 299985867124703502 211883701161101322) (.seq (.w4 10773618683874358 106899912886526454 159808253498566566 87760091189020326) (.w4 356561366672671538 53416964609516018 216103592385384474 198373151527479050)))))) (.seq (.seq (.seq (.seq (.w4 45109760275057658 111819591934875106 289428850531573862 305893221087776058) (.w4 106899912886521546 159808253454002086 28783442869946022 356561366672680282)) (.seq (.w4 72982318840127986 352619634707990550 91974059880423530 87752763995397858) (.w4 305894758475696526 59464864075287518 353893018389554522 87752450447581026))) (.seq (.seq (.w4 105625779686704810 69177056364660358 122522207893530474 87751656056883890) (.w4 271415967995726222 305757070414122382 110136875118698998 59464864075294614)) (.seq (.w4 87899491937527130 305896798674554182 357132258103862174 105166967881402010) (.w4 29065952898911190 216527896633871414 88455261684173762 279015723664345550)))) (.seq (.seq (.seq (.w4 292530972141364250 115478766442056214 133352835543141690 59464863845262238) (.w4 11751908943531030 110980844782297794 32722056613798198 136589643237097478)) (.seq (.w4 159808025790850394 195031138743953302 87894364900629469 75225989404102354) (.w4 279576762280511182 110136875300888346 108862261966481318 59753945391235638))) (.seq (.seq (.w4 87899487722906970 325182103776595426 194993613559107322 325878532801627422) (.w4 108297826133019730 305897099497639482 357124741932715722 159808026078676634)) (.seq (.w4 235917166938628594 126565847576937270 90426634745881938 119417870118488466) (.seq (.w4 124486159108873182 305902261938359806 356561787858914366 336434780637046694) (.w4 251717069422432702 108157088506258266 150554815104355386 72552475298702321))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69174449394753138 96338704307260742 305756061186203506 106899912886526454) (.w4 59472487641713722 86064343679962134 336438916646504894 119839348084351835)) (.seq (.w4 111821997108822018 336162355160091174 96338472265909530 59471379445255482) (.w4 336434797797114422 110411237823421406 357124651763045798 305761528666072982))) (.seq (.seq (.w4 127159428276332423 96342800677185386 279016591430587918 285769228976982530) (.w4 133217368124491566 356568217228873422 108862261966481318 87752450490829890)) (.seq (.w4 302767585557808810 274230816503827386 283237002140656978 251016174786514390) (.w4 86063652097303386 159810740366281794 320814470097740274 107323233682525242)))) (.seq (.seq (.seq (.w4 219872019505546906 236791565039895458 80857374522281390 119565380764634162) (.w4 72270832781690534 118012109951933966 305902261874789850 357132258100847518)) (.seq (.w4 128145647267153562 118119889166470954 90849353967543306 305896541167619322) (.w4 20760594256039630 59886483787032470 90994956630599002 57219858632345382))) (.seq (.seq (.w4 284362343719438414 170508065207820026 93663635417801678 257480976608724814) (.w4 133352835664125706 108158574527325086 14427798077901250 110981454785872798)) (.seq (.w4 204984153953346506 136313592890983230 336437134298523558 93003177015181902) (.seq (.w4 291119104667622777 325181116118404146 110974346519710826 17522811885394518) (.w4 330100670334042114 159810783258545866 136589643143647010 305763074933195342)))))) (.seq (.seq (.seq (.seq (.w4 357124677684627906 72270528063939486 106618634388481370 235074094814006562) (.w4 52426185639265682 51018853553997154 234404997742657542 27522041142254154)) (.seq (.w4 57212407021898886 265644901973558522 93664030723481342 257480976608727910) (.w4 133358105588997898 159809232949939262 128145423900151590 305763074770931498))) (.seq (.seq (.w4 336435171434891714 118261979559692618 109846449417298002 111818900391403006) (.w4 92967562939538066 159809232706930694 336437134298517286 305763074933195342)) (.seq (.w4 320822003286221782 105626170525590006 292524864818710350 237216423318587650) (.seq (.w4 204984153953346506 110271887427044158 128145642878740390 305763074770931498) (.w4 336434930926029250 239368618540730906 170927687603128821 90989417160444458))))) (.seq (.seq (.seq (.w4 138558756932591103 133214640807806566 59464864041471038 51054656434021722) (.w4 96762372701623177 133357319402227534 342070675495748995 132649873857121386)) (.seq (.w4 270154510265290422 117025354078689938 136449871998421586 20769046778940986) (.w4 87899892626429350 320822003286221782 275778919228613110 57212072093879642))) (.seq (.seq (.w4 279016187472715138 110975325919061018 14426127580076630 125186887288684546) (.w4 357124741932715722 128145642878733290 305763074770931498 69886430143515074)) (.seq (.w4 305897807985052186 125047996594689731 234400294778635862 86210600112556586) (.seq (.w4 128150818543701074 307410754442432298 124906511673265202 238342606662076166) (.w4 93670795277308802 107321665744471886 121669386273621658 322397178211411290))))))))
def a7 : List (Nat × Nat) := [(1505,38884117843112614033214281930418749498),(684,77077322967623614543831179),(204,296760455734338998477810374356414061035550),(1748,21376892507617830883804420901578952310509642571781),(1783,19000948686818026062958703321066009351047333781520),(1069,2832383858479621172480657961228735509864636445),(1135,61964827727578088115486749),(1385,34231779280658337194237783708921184302),(1919,347125403239093998630576080140194464268333),(362,20554797836619197992364370016467496377562724155440),(352,326710455370117039223764875081229488308369),(660,280426735867190244657251029306576407478303),(1456,190085919595640048752842253701445139683914132685799455),(1139,23295191476917518901051218667542904625515354079280),(2290,1819901312248237332739505838723726972992235389499934273521437930389509)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 322403736861609225 342063000391978465 287324299374428162 160379269600839254) (.w4 121671142898472642 108166610390420050 159818316805775862 336437134298517286)) (.seq (.w4 305763074933195342 63263427459713619 65521858856684874 111819342595429250) (.w4 65797788818547806 118578483198756558 109848085785282134 90995670601113554))) (.seq (.seq (.w4 116744429019531046 59886007013024726 133352835688112626 59464863842247582) (.w4 269026861244327258 87893948115261482 121952605216509230 320814470097733378)) (.seq (.w4 59464864075287610 136589643143647678 356564377444754778 147811474598339058) (.w4 91692486162843226 87892376201535574 124878226136565538 307446689349043414)))) (.seq (.seq (.seq (.w4 109855550475142746 57639880681129558 281413123000050786 325178083842400714) (.w4 59885762032508078 119137868124854894 92959037467594114 136589643198169678)) (.seq (.w4 133217368124493606 357132258103856846 159817685202177002 120549525126682023) (.w4 64396285329344770 59886006981298114 126034219838278930 110277157419425314))) (.seq (.seq (.w4 357132258100847518 195031851737089690 49616658670358053 17525865453128814) (.w4 110971511987307946 245657747825956662 108863808081690686 129137527150412342)) (.seq (.w4 126736790598258234 64396736366584734 294353334336988506 118010516631915846) (.seq (.w4 320820439935421914 107323233682531674 235073171354751422 9078545119122122) (.w4 108160120759588074 57071059486151915 280140446704797478 305759643191020822)))))) (.seq (.seq (.seq (.seq (.w4 357132258314625526 118440580268589315 109424915768346386 132365997968787058) (.w4 117165494615479614 71989396601374454 31178088946665238 85642113911559702)) (.seq (.w4 298294856821442150 88033998435851954 279015676419574222 292530972141364250) (.w4 133211642755746326 110136875118694094 110974831780760554 194572891253316178))) (.seq (.seq (.w4 49329965020157550 70903688529306 14148058255136362 232152983220191238) (.w4 186269371147682358 37658176741510738 136589643234476050 305902261883839834)) (.seq (.w4 103655171465644482 109853716575357546 111958186105573114 291680001665601902) (.w4 9080250379470630 216855147118906 17522811625216598 232149804904421282)))) (.seq (.seq (.seq (.w4 2188919382677098 320820439918117686 19917676814863418 128708352385558422) (.w4 10350370862599766 37373038134100110 136589643234476050 9123019775086374)) (.seq (.w4 266634681565127705 169381164326389650 357125446307226102 37373038134101658) (.w4 136589643234476050 9087835402997542 246119559878350646 342068875711941965))) (.seq (.seq (.w4 156996084953058410 64396302289800890 87897826687651062 320820439825849170) (.w4 159809232751103034 110982390886370326 233976093752891986 136589643198175030)) (.seq (.w4 9123019775086374 276484248360390045 219200388428924758 11056407716366798) (.seq (.w4 14149866665876858 43002541860130274 76864898532254 40468189213956550) (.w4 133208915346135870 108862262165310526 129130805573911094 4996496704865566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 634459232210002 136449163345598970 69878845488833010 124627922983389722) (.w4 50990594026316278 276482431619499810 110971786709634314 233976093752891986)) (.seq (.w4 136449163345598262 357124737826890230 194992397955568062 274198193268007410) (.w4 292102403042904158 57636118269337746 320815174389144990 64389533429205994))) (.seq (.seq (.w4 336435596706122266 45957874684043411 315613728391760994 133357134921403062) (.w4 134484460618982746 110275044387130342 19923690046295550 356561787661525490)) (.seq (.w4 232152896215551574 126453472995384082 107181387878039810 117730274336514194) (.w4 209069385210991038 305752801474717606 356561787741735958 228488714769563907)))) (.seq (.seq (.seq (.w4 274793362750120714 108863722468744814 126182039894950454 357125223065265054) (.w4 175824745967591926 276482654927783170 9081478891241474 336436331305045074)) (.seq (.w4 126174957390735254 159811010852365214 305903829614530046 58058889130705155) (.w4 64114870274428326 11051236529346902 253405585220635010 93804420084997274))) (.seq (.seq (.w4 265645868428496766 49614081689986070 291680001665601902 110131149851525378) (.w4 194992397955565210 320814955476230642 64389533476526662 117729686018919890)) (.seq (.w4 357127756992942526 293376224795927030 69876440105027234 126034219830417990) (.seq (.w4 194995112292063030 320814470097740274 59472487641713722 291789949632456026) (.w4 59465185974224902 218213684160929895 127018978412659470 136026929484202814)))))) (.seq (.seq (.seq (.seq (.w4 127159733219431490 262415731039211066 110277157522574730 110419458426342366) (.w4 302516990092840018 133351396718085942 302349994248709466 302516990094018498)) (.seq (.w4 86062788881876790 254638529673760462 291828410101081822 159809232983761398) (.w4 336438916646504894 229894719456059495 50741991445172626 351640184656435198))) (.seq (.seq (.w4 118290698670773766 20761719701703974 57640086867348758 279865010471373266) (.w4 133217368124498022 106899912886521550 59464864075294614 138419539705663934)) (.seq (.w4 336438916646504846 94091212417310823 64529897258157914 50775273109661442) (.seq (.w4 214277204740604325 248053781239898170 27515555695240970 279865276759346658) (.w4 175715270481741218 20767423219173914 124767586733853962 133217368124498022))))) (.seq (.seq (.seq (.w4 356568217228873422 159809232751110054 87752450490829890 291864633777784490) (.w4 292948520227775373 117870586487836802 159818316609692150 305761099085188162)) (.seq (.w4 57634752511420310 59465812990960022 194993622044051854 244535295606236506) (.w4 305896038630759714 357132258314625950 291825132863687746 116745051801684815))) (.seq (.seq (.w4 57640087023589386 305896038608996818 110136875140189898 110413436605500394) (.w4 87752450490961754 108870714543769258 356567757836452406 279016196225010511)) (.seq (.w4 57212488458248018 149680926743266918 117455155954780098 108861055075552726) (.seq (.w4 86063652097302630 305757070568918874 320814469936914934 357132258103856094) (.w4 159852869574265834 195031142972460601 0 0))))))))
def a8 : List (Nat × Nat) := [(2290,27118642810705860446982172708323420617653814422844053712502789),(1338,963462560406778846158040668915842529834285142751384898812242716030702785797406726),(2487,1373279898873256748066052503543309260801955723530998235167),(360,11450812975975636109985014231766771301738662274595731773587484),(1135,7564065884714122084410),(1385,5128600219892454916141)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126737954426525093 336442756576256498 147956236717074326 127441212408011910) (.w4 210194744110422974 242987390589933402 136592168763067962 133352835688107810)) (.seq (.w4 107323233649232958 159808232237106842 291857753343338390 45394812923748553) (.w4 182158508488197370 111960110123516110 323769231302265874 147846477502286330))) (.seq (.seq (.w4 26533159061884130 70392382817182 28508354569903294 357124638832004622) (.w4 87893192200752106 320814955163486730 91692451560360962 195001125541061414)) (.seq (.w4 356563303708429394 175157469033112050 194994588620098518 26531587377660662) (.w4 159818299621967526 316774237340503122 57219454907785325 26536247404601290)))) (.seq (.seq (.seq (.w4 316590807628318514 110277157509602850 59464949741593502 90426518788704658) (.w4 159808232027133350 128115205748631446 117730510466520922 336442756576256102)) (.seq (.w4 305763074900427510 256920800348834898 249883299772040870 234404705880187062) (.w4 328277705753431802 133352835688107818 59464864041471038 110980840409474394))) (.seq (.seq (.w4 91558139365334151 229158657693387734 1478286953742366 43137347998777346) (.w4 241581527447836518 212216522409314 348959588191377842 327428607897436970)) (.seq (.w4 133357134769752758 59472487412206558 336436262400761178 256920135450168382) (.seq (.w4 110977460327221186 320820439966221046 1583343199659926 202732384335627190) (.w4 175855668555749902 257201078030896698 58345582552745558 292104060980889178)))))) (.seq (.seq (.seq (.seq (.w4 106894192189842234 59472487412208270 90426467061009454 108019297471498026) (.w4 110276105026601550 1481602697864538 291821314795310594 26673140806650306)) (.seq (.w4 305903812388790770 103655776883942302 134899092650140658 256924567892852778) (.w4 87899467157669674 134478056785515942 59464850960490998 356563303708435802))) (.seq (.seq (.w4 74525831484121586 348118431665693718 127020752334693926 159107048757464606) (.w4 59890237580056010 20767238779115378 126737829962913190 357131167203664374)) (.seq (.w4 305763074900427510 128145647390106670 260821796778741546 212587624749663014) (.w4 320820439918249902 128152364472018854 336437843045191466 270013956640186866)))) (.seq (.seq (.seq (.w4 14144562139301086 249880173152108550 324615533168233834 279014761557984978) (.w4 59886573997465722 133217367953444390 107315695981628478 136455876284974746)) (.seq (.w4 210897808634744378 323107420021526974 297909778867883569 297874147813294241) (.w4 132653829780874250 74382414818643650 88173786706937434 134901149720840646))) (.seq (.seq (.w4 305901858332548858 356561688878583498 159817685202177002 291575573979014190) (.w4 174728231130963709 348115936305416618 119841877663091034 111112691857165718)) (.seq (.w4 7388724681971674 111958040035000494 211183772016648434 199363111389308106) (.seq (.w4 305899367249674830 59464954061197002 305763074900427510 128567614897332326) (.w4 336437134298517078 311356368786622914 227223980193948682 108163750065145658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88179430294226522 325041744254929358 106611420077822462 108723324079642586) (.w4 331368243883214074 117023855260802758 1480426135686426 136589643136175702)) (.seq (.w4 110271887597834022 59464863842247582 159808232025957722 1521833899272086) (.w4 235982397522516529 28503119092846093 252280265285639674 324616486650056034))) (.seq (.seq (.w4 61574719275082846 88173786706937434 279016333501729222 133210805402149910) (.w4 336434780637039674 110275044262740726 356568217243681358 126034065166377458)) (.seq (.w4 171744003232573350 213994162153654350 15278132930742730 110696230228532986) (.w4 203296300509234654 306878099817562126 211183827714906078 59466689227856658)))) (.seq (.seq (.seq (.w4 119417869865255670 236657287459311114 320814955253796350 356569325327684030) (.w4 110276105026609650 305892976309249370 42861937711817235 211108413900130)) (.seq (.w4 20759593630507082 275778962293490946 220587386407898 129836386934787178) (.w4 126597229921242174 352484612857630050 52846933320335774 257903013151839134))) (.seq (.seq (.w4 325742386551526486 84242010435946202 136871388778008078 45115730313416478) (.w4 119417870123077130 236650720232938034 126034271370026530 110271887597830186)) (.seq (.w4 107323233506108318 26673102283671194 291828513253298622 242283703232528427) (.seq (.w4 107316400215232934 1481040286917678 108725793617677910 214845888593338054) (.w4 126734741953254858 136454330404512670 336437134298517058 305763074900427510)))))) (.seq (.seq (.seq (.seq (.w4 178674236663304615 57071617832326606 244117972053730838 127018364380056578) (.w4 116180173292771290 199364764938607226 121954984595489358 110271887597833746)) (.seq (.w4 59472487412212638 305763074900427510 1481040286917678 128145423899627302) (.w4 266175726916276010 153052025042043810 249883170969027270 147990921585167722))) (.seq (.seq (.w4 61574667947680778 88173786706937434 292531384401463750 110271887597833350) (.w4 336434780637045662 305763074900427510 90988918754839550 134899754021589483)) (.seq (.w4 336434849552074342 317330628630612418 43848813760028153 111675203465576862) (.seq (.w4 120830759753816650 493588674580590 59888725593888734 110136875300883854) (.w4 26673102025722858 291828513253298622 136589643136831270 194993922649433434))))) (.seq (.seq (.seq (.w4 63268773619400746 93666444398629842 51025764164241230 285912264313996886) (.w4 331369833250492782 291683368815760930 194994472388463130 133217367966944826)) (.seq (.w4 59472487412206654 159808232025957722 108024928212166550 272544856194383914) (.w4 147989323851045890 57211659567571978 280142233408439894 297592363630141178))) (.seq (.seq (.w4 107316400312754298 291824059064977050 126033197583637062 126171791819614118) (.w4 59893132443722654 305896296228789794 42861189394703706 48484066922530270)) (.seq (.w4 211640956421074 243834925022783134 167129132648304214 20759593761318234) (.seq (.w4 305756052522084246 243872673610534402 310683595548464857 14569587855796002) (.w4 352512230518099390 0 0 0))))))))
def a9 : List (Nat × Nat) := [(2098,57450358194791843495980925235901138613012922161144123854906691045362430623760),(1825,36391835633425500312577160487178346555),(661,42374274424411147112301895608761057376),(2073,542280004450772598522435862574),(2116,49186588190159926796931416087597686789),(1676,19000948686818026062958703321066063394242862227472),(1539,12052820064703452109137429073725869503901751741522564559798276),(10,510093261013304257395010043950),(2254,36631694985791125116409434916754453770365429751868),(1385,510093261013304251346554839086),(2114,626459927122178457215576309806),(1732,343038857635586629509124392283628877611013),(2504,19503467432768391076057124575488103599058479170360695504826630238884183180383650520164501958416530578554287611908)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 231443561979258657 20763879832492138 136171592487077122 136871388778008078) (.w4 317297183882284602 110130432589897830 336441248813614746 108019868676327362)) (.seq (.w4 126180240136667178 356569325327684030 195001121035461534 57212478986101238) (.w4 64254547118857978 216669226892463426 243831609270800182 297593278450962542))) (.seq (.seq (.w4 271419468345837222 108021973107281410 133217368111513642 357124737812335678) (.w4 109715139347680234 305763074900427510 279013829535899751 59745175055702026)) (.seq (.w4 87894210171309138 126741605334718982 305897099464216122 110136875118694090) (.w4 336434780637046694 356559034587480822 159816749115703722 634437761531947)))) (.seq (.seq (.seq (.w4 128426886089740854 228487314680647226 130678750152557818 126034271480783702) (.w4 305761099085185066 336442756394066422 159810693272643478 295057774466080871)) (.seq (.w4 97464591215567050 148131375815527538 26673029269228606 291821860119712190) (.w4 357131167197626958 110980840716706294 61436429937573931 349525308332638898))) (.seq (.seq (.w4 216673182429284626 57635882085320538 351358606626325398 28365804526045522) (.w4 110130449869111338 159808231979158506 60027216775810910 305761983947932238)) (.seq (.w4 262408957733834546 305901836657829798 324294404027000726 53272483076181114) (.seq (.w4 53694789958959826 356458687562662 120686272714574518 324474795587868686) (.w4 66922713737006622 107315695785549830 138420196757670958 126734741827553726)))))) (.seq (.seq (.seq (.seq (.w4 137012122054370206 356561796394454586 111255194396200042 279862510796742762) (.w4 336436228021225114 57353462184216278 88455270286690766 279014774400157854)) (.seq (.w4 305903829533392938 66964765828517578 289712571716275737 66928447781667622) (.w4 72415452964129786 135882090364870762 121957041745760026 106893487636816374))) (.seq (.seq (.w4 159808231979165606 86064343815890838 119521358469996646 72840468927848662) (.w4 133210010700031782 59470232533535722 149571555411035818 118010516484461441)) (.seq (.w4 133211758751713134 283236873330036430 110974135996581530 264660988321696266) (.w4 320814766388224202 20759593530893658 291822551588346418 356569325327684030)))) (.seq (.seq (.seq (.w4 264701362325621822 198511333504259625 203021379930619906 264662282237453186) (.w4 26673059086011602 20761569217022350 50738542683951258 110418350306033706)) (.seq (.w4 357124651763048550 305761528666072982 239046036488887651 43559015144954850) (.w4 118574716308884810 264661363241980318 107315695806913074 283237564741782574))) (.seq (.seq (.w4 57634872750443602 91411625143508910 110269636831807146 357126253684261454) (.w4 305763075036488606 336441871529480346 158684230682451299 219905630670363550)) (.seq (.w4 264664915056990574 26673029079961754 89442060695309378 90432544368167538) (.seq (.w4 87751655878232462 50736498162468506 357126253908787242 356567762158429530) (.w4 62984867787416050 64814108344256198 117032986395346862 107316400342244706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67909224976944194 57634872750442962 91411625143508910 110269636831807146) (.w4 159816323643540898 320821372157372326 268740094856372726 108017991620303170)) (.seq (.w4 66219717810521506 91417706786653934 107323233453148682 59461634191067582) (.w4 336441871608252074 197109615079229167 86064236270653562 57353195887599378))) (.seq (.seq (.w4 138278647755508174 197105659414350319 86062788852523114 88314524202770194) (.w4 291999323894652666 216531826411769133 89439307629399294 320814470097740274)) (.seq (.w4 107323233682525242 110413436652291738 1488010802956734 62425590940632678) (.w4 89482763965370058 50884541337244501 305896820144541226 159808232023329854)))) (.seq (.seq (.seq (.w4 111824591107727858 111962257693155090 108025293080568730 69884531880037354) (.w4 320821986108180974 59464266798145394 336435592287291490 279014765809830326)) (.seq (.w4 291823402034202350 128851537997628839 237779681516293714 305902261943736306) (.w4 9923601609824243 128144045231773802 208654057583351794 111819304185037606))) (.seq (.seq (.w4 107316851129655058 111965315778808858 88314524223087514 107878650196986970) (.w4 57634679696987274 69879510951332306 283659768675371546 88033040576874894)) (.seq (.w4 138278647553793786 26680021218041958 50885933188977086 147000313042084907) (.seq (.w4 239050937205725186 325740574073490770 111965942841410982 320674883631123482) (.w4 89441970302293074 57353178728564834 279020727275162062 1486387307552530)))))) (.seq (.seq (.seq (.seq (.w4 320814469936914934 59464864075287610 356563303708429358 86065194037486066) (.w4 336441871584004542 61574955544772651 111824457949316702 19924518938807302)) (.seq (.w4 87751655794478102 159816323744993118 305902261856700058 336442756394061518) (.w4 322751123512036410 249601437370916578 291863701873036570 299138993969106069))) (.seq (.seq (.w4 291819815654196494 119521358441554418 122093273946200898 320820440102145498) (.w4 128146360414964702 115167094855503658 9227267038976062 133218050869890950)) (.seq (.w4 53692354691796686 49891587832872970 110978744474992646 338266067623578778) (.seq (.w4 4858748334579198 137292905548942490 47925132760387394 20760147521896926) (.w4 59604295718346610 48765748022414334 492591950397950 37226197513473610))))) (.seq (.seq (.seq (.w4 136592967514000954 159818299426677234 320821372157895638 265888346149560822) (.w4 637586025551934 18088124075549710 316032715424599146 117727744625672534)) (.seq (.w4 90427222975254222 159810912315974614 320814955163486006 271414452043720598) (.w4 1481542839635006 218358075680334326 131659922581428174 16818291035016858))) (.seq (.seq (.w4 270433541496836310 128567623480316290 110132185014406722 20769046712224850) (.w4 356563303790215490 126180489168751842 139832687221219830 133352874162070542)) (.seq (.w4 40889396636458503 310959482677690554 110271810255392314 110982408361020382) (.seq (.w4 159810911993925074 270471603466348438 170084658538814877 210620503118812946) (.w4 7112399518633530 258894162529681430 248485514 0))))))))
def a10 : List (Nat × Nat) := [(475,326704306148960446382791195474334478458909),(1062,557139214004920405309225312395),(1482,42014083364737088623992858),(1135,923347886317641856),(2293,39881383643391955174444781609756868654),(2073,4868273532881681330017276145442821),(10,4442357796460729127086445449134126),(1889,4442357796460729127101841900257326),(1921,168384995221436803134536500984135840333018919118037020),(1895,3460775482984429167428668357643099352433037302842618897463188597880471795804087132170)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133352311669071261 110975613742025790 119416104674855314 336436764911541774) (.w4 356563303968476342 29204414195736071 93106522351406054 27517930745169634)) (.seq (.w4 126182057074819846 270712203141784478 114500213995931294 69605569440195062) (.w4 252451939323028570 146722695035951165 357131227311708682 119416104633698102))) (.seq (.seq (.w4 106898237802094094 336436331273063890 44835771489651894 305892976154976754) (.w4 324756021734876062 128427027730992234 109991249029598794 80294007724378318)) (.seq (.w4 162201718678290534 110551322237930302 252418653336833546 266771261424861966) (.w4 64953737577173378 72278031204418126 106898383886680386 356563303790218706)))) (.seq (.seq (.seq (.w4 108017841483220922 265923529447251490 320821372157895638 157387838659437046) (.w4 218358075664604070 27240304043819838 266771819977313702 111825927042174854)) (.seq (.w4 20760761785061070 119416104899120642 114493745775189518 59610579430216126) (.w4 110276105218493438 336443864693538858 273918479180702622 126455985807894330))) (.seq (.seq (.w4 237217376791628774 357124741992485602 20763656574405010 356568217411063298) (.w4 17532084475077106 172896015220118243 168960545357895574 777429889384746)) (.seq (.w4 258751715871883266 69602829291297982 270712203141783046 72276815711766174) (.seq (.w4 124486158995103266 106893487616098346 357131227357980566 1522263410025818) (.w4 209491211023098561 291819815715152374 159817685274005050 209532266937525150)))))) (.seq (.seq (.seq (.seq (.w4 60167825395229769 114211944387119110 74381830930111414 305902262017132126) (.w4 1482620895170254 209498018663435834 64672181107336363 101125406619797830)) (.seq (.w4 113367609549195278 355427980086562 43139392428376846 325180463260700538) (.w4 209497829683301482 305902262028534350 167135557924097738 128427122243872662))) (.seq (.seq (.w4 330285968044396090 276620300292263105 190069493481808234 27233543768968390) (.w4 108020190697824754 235075976071679150 32728176952410818 136454179968581638)) (.seq (.w4 90997053468249658 320815981748224590 301011634368487926 115052903407229465) (.w4 109848085914917450 69599728196717734 128427122375330962 59605622833090106)))) (.seq (.seq (.seq (.w4 320814607271135770 114210437032650646 301012570488119798 211847137270297) (.w4 80860913485417638 108297791555570738 65797930534117738 280146502576965214)) (.seq (.w4 136448407353754894 59605622833090106 320814607271135770 114210437032650646) (.w4 301012570488119798 77899945780906125 243410062504036574 114074453865859174))) (.seq (.seq (.w4 113228508581006322 114212412552580154 280107415113632930 57073099664595946) (.w4 65803449752428354 165157334774785126 64389219965274042 113223646677996119)) (.seq (.w4 115053899610002006 351863048309926 43418823000523534 300973615263581386) (.seq (.w4 113786892902926342 305902261863648430 357132258156946334 128145647245267390) (.w4 203691516196884266 80015062707405630 74258097440350 124767509511605354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 11337289883129334 300967748289239858 322792310998245874 325886989696968614) (.w4 128145419604656170 301012381674049322 119530893276417177 215296434955427342)) (.seq (.w4 242427558697441637 37366969278731406 131800677175984326 45532986484919966) (.w4 128428058497451258 20622210429161034 57071058393990142 64389606627804994))) (.seq (.seq (.w4 88706947843296254 258325689508104578 115760327296095190 108304642083982650) (.w4 276763541570650886 204146004231788446 215259086079722766 129130809538186954)) (.seq (.w4 90988605267578426 20627832754611158 330243813093483226 305761528876700094) (.w4 327856493012821910 107175301899558298 212730990769144162 296465608764498202)))) (.seq (.seq (.seq (.w4 122093484258034686 300976698791630506 128151561388885662 133217363671846698) (.w4 357131227357980566 1487079037936986 169096356543505579 70388077625462)) (.seq (.w4 17522369324323318 219061815787717882 263390576971028626 114493208914363146) (.w4 336436764879294910 126171791920930338 356568217411069098 275920301155787250))) (.seq (.seq (.w4 262125043221987478 43981961957277698 45387859541164974 116041922655748926) (.w4 65376422433985818 20763879908377358 357131227293879294 270712203141777190)) (.seq (.w4 271415508601210526 114500214012316734 129130560760779198 126180489168752262) (.seq (.w4 65804566468961450 57352968454604374 197278819503382282 107174975507604501) (.w4 3730593705037626 146727866176569350 279576770886309350 133211445201667322)))))) (.seq (.seq (.seq (.seq (.w4 20760984999496762 11338698927836674 300968938018639170 124485673809939422) (.w4 305903009187702106 128426873319002558 48454900956859978 154780749545801178)) (.seq (.w4 49470771382915505 32722481802575894 103056536723197522 299000657433266994) (.w4 226943054729512318 90989696154930042 126453464477928498 305903812524704526))) (.seq (.seq (.w4 244815096676649623 95921315211189390 95316898228668634 154750787777924982) (.w4 69598229385776226 79729528823809858 133211384975920650 126171791819613230)) (.seq (.w4 322784206339908082 11331333058930598 300968938018639170 124485673809939422) (.seq (.w4 305903009187702106 95390852461564350 100840886775516017 126456050036181974) (.w4 237780709068705294 95356797513701898 72272619547989478 90996117155676750))))) (.seq (.seq (.seq (.w4 11339158523159510 300968938018639170 124485673809939422 305903009187702106) (.w4 249287297051857342 310963343844246334 126454757325606114 305755545699551042)) (.seq (.w4 64390177719520318 106891941576641858 336436876766023122 126312662558608023) (.w4 162064618861955002 86487234734269462 211220200229958 126458004349064302))) (.seq (.seq (.w4 109987238473307418 74382204373506982 65797419445717694 280146502576965214) (.w4 133352835507359362 126171791885533226 322784206339908082 356558772791879590)) (.seq (.w4 119421778504257082 106899307248950798 336436764914687522 159816753446456502) (.seq (.w4 157979581138377827 126599171228240098 107458271417277466 247488881266334558) (.w4 249178156340151894 27233543777357322 232098866 0))))))))
def a11 : List (Nat × Nat) := [(1769,174235373098644211497028370330579112116231),(10,542280004450772598521294438446),(1488,510093261013304257393868791839),(1529,326705304023381584168543807728036621008926),(323,12698222890803756570457046041685533516445163683857),(1663,4462637725045887891570148764663947),(2346,510093261013304241997417496622),(2138,510093261013304257393868619822),(1099,39879436301783837387727654950904635397),(351,6510970431996049628826673183301637),(566,732329694871299177176247288810401143283770),(1401,510093261013304241996008112133),(1816,510093261013304241999296544814),(1770,69269606887071791822933643124503426707985406422844560587646146245023791510534359653817593004035939251158862748778500)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 357126477207380465 11331332844882942 106891941576641858 159816753245523410) (.w4 128145660129912726 157986361789752666 100840852415776350 126455109512924118)) (.seq (.w4 15946074414714322 225960576820510734 112802473638566186 109987238473309050) (.w4 137015746954075046 11335387328614194 108017841483484482 271414451778298218))) (.seq (.seq (.w4 330244315441859766 305902262057369642 336436228239854654 1517805267789718) (.w4 305755790719519929 92123171525075446 113508299896457562 84234198156747115)) (.seq (.w4 249601545810414886 330249851821957482 159817685274005050 116997614230775718) (.w4 325887230022327222 331367792911387730 209488385200559962 159817208690319462)))) (.seq (.seq (.seq (.w4 305763074752971510 313819681906822714 113931362757714173 343330853208393794) (.w4 281133052521286094 133352835723235194 59605622833090106 297212336115876646)) (.seq (.w4 114073187016969381 297169463745914398 5140429561597074 111959989952253130) (.w4 219627819383855470 296331240866129098 245524955941241422 3589340697265054))) (.seq (.seq (.w4 28368188123187738 320820439918125730 26674631311297594 128432289272758314) (.w4 59605622833090106 236903080957649622 64249981403733962 238065920799737518)) (.seq (.w4 114634186917219482 106899913068716530 128146360415496086 336434784932663082) (.seq (.w4 108729852590194835 243273207868891874 305902261874793542 357132258100847518) (.w4 59606494703587774 313780932589462874 296611598174355498 57071119727139770)))))) (.seq (.seq (.seq (.seq (.w4 134899577762547294 57641920968328802 60167237207923886 133217367951084778) (.w4 109715770755064734 128150814296048374 90997053396553514 181485906939905635)) (.seq (.w4 286057683359568462 106893783974086434 118965984581061630 178668807820743138) (.w4 139824702647502886 279154549815447438 115482984278990602 133358105560686618))) (.seq (.seq (.w4 108299316308676182 90990173080977762 277185801454167242 159808515583183846) (.w4 136589643234874826 42854567372456694 5137547813656250 136454326090278806)) (.seq (.w4 64255401765805223 107179472316730934 296469508653651670 57499723239851006) (.w4 59605588631036642 53559708924054534 185147319302825006 236790830603770458)))) (.seq (.seq (.seq (.w4 167130644484391670 336437134298517058 313780932589453898 237399840067747882) (.w4 57073718097288845 107179446701989826 122518261016758842 196261204267699218)) (.seq (.w4 277192595849814250 122093492847971542 234401591844739674 219621007364006166) (.w4 136589643308795550 106899913068711718 26674631311304026 313818745808814122))) (.seq (.seq (.w4 162067621025095677 108729629084427310 48768943680195666 106609955435781454) (.w4 70375187093066 111958040018488842 32581727164896766 188803818241725714)) (.seq (.w4 28366410314744130 110137351860063946 114500845373948662 305896781397823934) (.seq (.w4 128432289272767390 4159174525423178 18084769401733190 297312662334669298) (.w4 26673346794690706 126171791967063222 128291551784412062 146722475946217026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 313782513445961770 289117406368566334 210476772981410390 3311735612050502) (.w4 52994336805557266 42855920298165346 2603757383255010 211108380606486)) (.seq (.w4 236791358898110982 15271385646310490 106894191991524998 159810912008213134) (.w4 356568217243681358 60169217024008690 243126100736025946 110276105107475778))) (.seq (.seq (.w4 357130952448606250 86211367780327926 47223751786439702 73785636228166) (.w4 112942704327993022 20763656574406346 305763075050376706 60169217024003646)) (.seq (.w4 126032510564370078 336440385529259942 110276105107475778 2612978938216490) (.w4 185008703685296203 57070801851193686 67773838879688282 236940201035892606)))) (.seq (.seq (.seq (.w4 258323739451001178 59605103078606626 119417595194444798 336436228065136714) (.w4 1478557626207290 357125223129622422 305896296339414562 129548860387921995)) (.seq (.w4 188802787589817246 26670619787329858 182159590983008846 211898660230198) (.w4 112945221072263698 32582358515882515 122937973746113478 185001496636232270))) (.seq (.seq (.w4 57070801788542630 51587455896067850 133211445094057226 26673102072908766) (.w4 59606503458931278 126032510379821594 114500042208904994 357131167197106622)) (.seq (.w4 305896523993779262 329784695099949866 90988605225770566 53410582364653466) (.seq (.w4 123786616323113886 185004881057615270 57071068078349990 110129779812009566) (.w4 117736239850523694 184969276983807298 236940836690922426 67520770754807470)))))) (.seq (.seq (.seq (.seq (.w4 126594240554535469 280703551499339646 64254547000237818 330807110714984346) (.w4 263393802252651034 271412879937572410 313778076548926646 305752238651278070)) (.seq (.w4 320814469936914934 357132258103862618 111823649334727102 10776642308213962) (.w4 87612348631548682 1481113362177314 356568217233064526 336436451346686450))) (.seq (.seq (.w4 313814291880545442 197104611315883937 59604291535576426 113788104315964566) (.w4 106894192011447470 86065198358401470 110418827066678562 313820296244822058)) (.seq (.w4 122093372545639181 110277157522574810 357132258314625950 159922607977991234) (.seq (.w4 161777749314961514 20622034257910346 283480751159443778 255372207809956974) (.w4 110274648984986390 11329997105466334 90010563887796675 94931050164066658))))) (.seq (.seq (.seq (.w4 279865019220429350 110419441038598642 117455701231996766 248058921177424374) (.w4 111824556755321614 110272703466115146 305752822784795550 87618662141338382)) (.seq (.w4 110418827066678562 159983385317155318 122521628029951841 27380268554060022) (.w4 315749436468825342 262407720758354418 305896300655486886 356568002388361258))) (.seq (.seq (.w4 110977370337874371 287180860105362538 197668007920730114 110271887429143950) (.w4 86065851164205982 110419458338654650 305752822666043894 197711253941987222)) (.seq (.w4 73806969901245 87468883874746866 57633751696345602 91419721161051154) (.seq (.w4 279302331100104490 305755605845221138 110411821745114830 59605000015777630) (.w4 335562121879029430 16821546768998274 192039053803723350 178880514))))))))
def a12 : List (Nat × Nat) := [(1758,190834208567759304198665451177995899372635171481780282),(2346,4543754979223254603225324031844357),(2138,1508143997115901063912165508775580557286927565303417389072),(2111,2570119156138604505447385063926749771502704867925073106329934300843892540903064744704937205948432),(1774,8503807581641868825349679889261947784929118840301511226105834506473897989),(1668,92570629806321193899954430302822738589721692470177627892940505098),(10,7600981906254652768302),(2229,4158389196752839460165139556335621),(2243,283148994802520609327448924931621040422929),(61,25922238095029887936514692582375301125),(1136,4158389196753872793091839283683333),(1404,279064775064027366626971255170516320919557),(2040,2509115622700029947710718910005869542434439180),(1364,309119977973540560808870716499541435789708769352038797032672870855060886596107340367154667450817908391941)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203021723303613777 305755580118804226 138418581949325814 336434784932661646) (.w4 258784975990890466 125046098300838169 279865276838774566 133217363812228282)) (.seq (.w4 86064236455726142 262408983495904834 305892976140298150 287220296535975830) (.w4 228630796737645973 91411895756326494 133357311019261794 262408983456190302))) (.seq (.seq (.w4 1481113342912422 197674566389140478 313774859649876290 228672569648816626) (.w4 269023443696296217 287181822267563906 20618387937891826 305756130033869526)) (.seq (.w4 336442756394066422 1481113362179990 57212531511173847 87330998190409526) (.w4 91838927216648014 140637049527667086 57635388148353538 64396186524915170)))) (.seq (.seq (.seq (.w4 335029050681526810 72270545114959050 114774907225706614 133217368124492986) (.w4 106899912886521550 110413436882724758 336433011090722654 57636234437109043)) (.seq (.w4 72279422924433118 124630684647759590 138285480912822774 335033629141307230) (.w4 313777595679844246 250347074532738742 29203138405145517 64953617308914506))) (.seq (.seq (.w4 106898663217897314 117447278731530006 214274318536966975 198376385617925442) (.w4 282534117818959106 117447639525428330 106899913068716814 128145664425666470)) (.seq (.w4 335033629071704650 110277153256187798 1485382308668118 111819321269060415) (.seq (.w4 64396233522877922 110271887429145222 60449377723943902 310963012213376670) (.w4 112102011743436802 161639953976068946 94085680377958530 108721468597012994)))))) (.seq (.seq (.seq (.seq (.w4 64530928319400586 289435297282460754 130676126145650434 133358105612848234) (.w4 110130346964487230 110413436882724758 87610931269799774 102002271695210142)) (.seq (.w4 212454046957897061 133357310862494246 87298911560863542 91418879409587802) (.w4 263788047008466730 74382067081743414 88314738943921634 97330781742765538))) (.seq (.seq (.w4 101970793830877194 87609977762419334 133217367896038346 110130346964487230) (.w4 86065194083493798 313778140956655658 11338698648266074 96588741389002034)) (.seq (.w4 57353273226633350 279302197937900170 133352182609944338 210581416600604510) (.seq (.w4 110975441724840850 133357311019130722 248370195701895006 214278669324452293) (.w4 45112418985384214 283799359574707606 117025040576093074 250305349037657474))))) (.seq (.seq (.seq (.w4 335026220253125950 313778140983398198 320814470097740274 357132258314619870) (.w4 278175416696143914 114771789267510579 159818299625901338 357130952643250618)) (.seq (.w4 315779784879318362 235246016909353101 148692710595431554 72119027173254) (.w4 295485329784769162 45396380797176802 111819922417191610 357131167182294734))) (.seq (.seq (.w4 87611713002605634 113506757981700686 336437843133664430 295524422758499082) (.w4 57356859517897965 279300028982693434 320815174472376082 336435592414826942)) (.seq (.w4 235287227306541646 107038923731308645 190350758097262298 155868145083815430) (.seq (.w4 282533477950365454 27376957191035422 167550529035765550 305896416411978902) (.w4 106899912886521546 60449424945910206 305763074770937178 83563251176084123))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108299599953988813 116750686717807906 110411924799425802 356559060312197518) (.w4 335035226945036786 279861016151008602 90011199765422582 279296442650003334)) (.seq (.w4 298613835400810334 230322201830817897 129833599440587782 207098162882744882) (.w4 263394386422074614 90003692108058170 110976030109664862 130816863634005762))) (.seq (.seq (.w4 133358101137264258 110419441213180990 167549824655626078 336443864704951054) (.w4 207130443876344310 320817588237176377 357130952643250574 336433011066872310)) (.seq (.w4 305763075045655118 103655850175076094 309418130835048882 72412408023026934) (.w4 315749668476625190 356561791979168242 335028264727154522 305903198392230614)))) (.seq (.seq (.seq (.w4 98455649817952298 148128176063712570 138419389539622946 119107933250193078) (.w4 354171904607848226 59611158986164942 106894187648721678 313784454539446670)) (.seq (.w4 1487079052486566 297312799856567055 263566966699793726 59612103903223145) (.w4 91973922423115006 121671031274800818 313784454751920310 110271891892806130))) (.seq (.seq (.w4 159818316839068574 1480370129144898 263393805710632282 305902262001142970) (.w4 357132258314619966 235949858044219838 110277157522574526 159818316839068574)) (.seq (.w4 110418195455484630 356143074666446890 203018639477640762 110411924982271058) (.seq (.w4 35009805330482146 269727010733498189 34976678396890194 33290461162569750) (.w4 255796146894341022 28366689198735682 357131167182299638 313775044497836430)))))) (.seq (.seq (.seq (.seq (.w4 315747229027084182 202986728931527746 28508354655618542 110974930600398026) (.w4 336436331280933418 26669799243327398 114772055367164630 356567762158424510)) (.seq (.w4 207526301331202546 167413437996269570 88180551330630154 221594686632560218) (.w4 295341031755816794 113508243974064694 133217368124492990 159818299625901118))) (.seq (.seq (.w4 87618662210932570 60454836627383054 307274135827709994 111115221590020758) (.w4 317583215736458794 12042837287701046 110277157347724614 313776856993309598)) (.seq (.w4 264941691524811194 20628309164754614 307346371780354250 67208608237161713) (.seq (.w4 64814331511640926 263399948572235922 26673119460786518 305761206460031702) (.w4 67768487511009174 57353195977509586 133352994577123978 110418195455478158))))) (.seq (.seq (.seq (.w4 357130712073703538 1488010803354986 348959970512774407 234791498748071510) (.w4 128145660201075122 28503879129831038 333481041443620658 87473281887177426)) (.seq (.w4 148129103502838270 305901471742889042 357124639028088526 313775044264660830) (.w4 264941691524811194 20628309164754614 307311187408265418 45109657357296903))) (.seq (.seq (.w4 255373028225256534 12041093562569010 154917419544677342 118440348273943537) (.w4 110974269240575794 87329357510811386 91980566698462498 72412407872949494)) (.seq (.w4 20627420415724650 305754038387155146 106893487636816374 86065194267256726) (.seq (.w4 315747229034554714 150773120751701058 25267092990787586 44834281135345962) (.w4 297314698090840498 25305601707412782 0 0))))))))
def a13 : List (Nat × Nat) := [(1509,2676407965507849123241274832895981464465047559),(2516,323986202288477616801481002248516085579915),(686,326708460980448775579396203903499002273837),(2380,4543767367085500788845993458515998),(593,12972377063786445531583069510112508624802827870213),(1872,12972377063784451689589392136303152922458811768849),(2229,7564065884712980660270),(2243,67707409964303948643827790),(248,3286055081456128663526615455510657441767303017103932776476),(1439,23203256530960833292761020921963787962237409665029),(1100,1054473677872564039140037494139843302560993674601445957649),(1882,61964827741103732284194862),(179,14218857065677960559047734733642255905624413852148477866520752807837298720630691184816900171920146442)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 255790752306365133 122098762768256254 305902566781033834 336436228239854654) (.w4 1481113178417062 305763075043820278 175995362605571435 90145318477435010)) (.seq (.w4 57633751894001498 64538860885187930 279865019221216338 356561791979299314) (.w4 1480370129144898 264940140848161494 114782320340051290 229094782080586174))) (.seq (.seq (.w4 285351917090836541 216104172345696314 351640184618028646 354167266167955194) (.w4 283799355119832262 90987419942718570 305896429298061430 357131167182294730)) (.seq (.w4 86065194037481918 264940141032309494 60457632840483622 320642174291869738) (.w4 193586165536197030 279015981314415906 111822130091989162 110556661009023970)))) (.seq (.seq (.seq (.w4 9781377881281026 70375187087382 32581727164892082 305893560163570934) (.w4 159818316609687242 1480370129013826 108025353154012506 356568002404228458)) (.seq (.w4 188806330793891063 285315836189549046 91973909505051374 114634148294625818) (.w4 229087265669188670 73673751858961 73117005843990390 110277213220047986))) (.seq (.seq (.w4 20627617753795650 159814408313317270 110974771854778266 87470193969400850) (.w4 112668882879448670 351352898552141190 133359037464905374 1486284346039366)) (.seq (.w4 126743439122177386 158585300448387998 16963168940004769 17664055920755626) (.seq (.w4 211129855312262 152348444965273714 32550194577212150 45395835216659950) (.w4 178672235403480490 181905254856467614 158544154470976518 110130449866622202)))))) (.seq (.seq (.seq (.seq (.w4 108025597967141934 320814972608774730 128146360296217346 356567761962474786) (.w4 110974771854778266 60455536705473042 193869328407005018 59613048758012418)) (.seq (.w4 254668554973810526 1486284346042278 17526388295441770 81846368078856194) (.w4 138419389547088914 20619861254931190 264944083583834478 128145664582947262))) (.seq (.seq (.w4 1481113362177314 287923984254312950 203015203539325829 352339688763756058) (.w4 111818144349623778 262412819008397302 320814469936909842 26672380518665182)) (.seq (.w4 108025353461244630 188801185530447518 357126253638393194 212416841014519130) (.w4 348962126517053210 119986003925731258 175995362457753014 96902298476941810)))) (.seq (.seq (.seq (.w4 66219739496122806 94930852595828318 110976030081361666 133357311019261818) (.w4 138418689498090558 59611902050240910 188801185530446410 336443864541764970)) (.seq (.w4 87619968085598710 16511249077837814 131243800449843286 216103979180959422) (.w4 91841942230076754 45112419005308234 119840241295105966 64248413687057734))) (.seq (.seq (.w4 279018085848386002 72412407993018194 87611863495937130 60453741327097846) (.w4 320814469936914934 159818316609555422 1480370129013826 305763075043820278)) (.seq (.w4 188809607994738334 227927366986801879 90988626700863266 313777951987927482) (.seq (.w4 86069059460732150 336436331305173034 27381469854148518 209491245482443074) (.w4 356568694152438258 113335256632070590 305902261863652318 357132258300070974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 315747228743700926 250837475166063682 11337397548417802 305899324101959018) (.w4 1478351678934078 191303825511621106 137437242096419630 15130648158998842)) (.seq (.w4 46095695720680470 136451160506306114 28640815497255291 131944033543490618) (.w4 28643560123469498 114919162381929582 133354171277057938 14153908064554046))) (.seq (.seq (.w4 236790830645445538 357124875037118246 93663442159208238 57352594792449622) (.w4 128148636518915850 1478351678934826 305896425180964758 29068618936455614)) (.seq (.w4 92120036084518026 79489300368586 140391857346380994 105910171960675398) (.w4 108868979248794342 108298904223812794 110277376292097170 320814607445855430)))) (.seq (.seq (.seq (.w4 48491218109801518 136589643237097478 27373486600824154 114494111032616854) (.w4 93627094967198198 106617248188008022 298862385264134478 139263998932615170)) (.seq (.w4 134900295242946466 133211518154507618 108298903996927694 234401673540215490) (.w4 90856930058502710 136589643210624198 114780752676857178 357124874953892766))) (.seq (.seq (.w4 277148779782545910 114774881395081642 320820440102145206 1482620895176026) (.w4 196259815904876354 249604247328724722 320815273091080294 19919231870248282)) (.seq (.w4 209498633001304106 159108891132860147 70388077625582 3738723950330370) (.seq (.w4 263259120818782214 117727744391585086 305894410749021698 336436228239854654) (.w4 356567757566050870 104502121708230466 57635306542671526 94930337456260702)))))) (.seq (.seq (.seq (.seq (.w4 282680636567784622 288444242056644402 60308820834454730 133217367946628250) (.w4 357131167182294734 305752238567657918 86065198424729494 110418195455485274)) (.seq (.w4 315888893182969186 320814470097740274 1488642439325018 48487434434316730) (.w4 169100809304122706 633518421381546 300826916099784706 221317734175277162))) (.seq (.seq (.w4 106890957788224830 282682078549082678 300863406206683534 265361133473039869) (.w4 29065613725860382 274652813300040986 108297585482732106 93808852480758138)) (.seq (.w4 101128460338792934 153900053540833814 237217209312153430 86065039435306586) (.seq (.w4 50455383876635066 48352327396823118 91982847375245314 118434008829592118) (.w4 110418195654057222 116745331039734806 336154680156030306 336443847214438210))))) (.seq (.seq (.seq (.w4 294959922322017342 254527929096934961 48347809323093562 29063693907722242) (.w4 300829793954499878 221313263223507510 336442756394066422 1478351466997670)) (.seq (.w4 315750948516078066 104507843678374978 57635186523933595 279295386123183978) (.w4 111824582523691562 333064979362283862 315747229055388570 48487434269165966))) (.seq (.seq (.w4 133352835688109890 357131644119747646 305752238567656470 322930015205435286) (.w4 65796534648374970 108299973398955866 218345575353542 42995837446326054)) (.seq (.w4 14995038647946414 40469112638737426 108157642418887486 108026903630908438) (.seq (.w4 357124875037247134 129128052294752066 237072451615528558 128148623531246630) (.w4 320814607253180202 228560678 0 0))))))))
def a14 : List (Nat × Nat) := [(10,923347886317502510),(203,792320315233275876871560888367),(1473,2596462902913688560222474045087749),(1572,14251191040010950081396631971724923506336272195601),(1703,104023750510709804881803537975663490045371841698381830),(1488,923347886317731968),(1743,2297255820223718178761690068312405079694237712)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 305896425124733425 115025202020946366 65797634270240430 237075685801002654) (.w4 128148623531246630 320814607253180202 336436460154064678 114638172762606746)) (.seq (.w4 114214864959776678 115023067257709046 115196612971011030 111819291093309346) (.w4 285635282012016378 175431020933483230 46094849717636270 634459232210002))) (.seq (.seq (.w4 1481912012839418 305756357721525438 357124875174218934 245379274898476030) (.w4 209498018821116350 245376268619651903 356568694152301750 320815981748224042)) (.seq (.w4 53416848865075702 115197051054392602 279865122300431442 110412062267345982) (.w4 36493460005128590 199642666544726030 210054612129877810 27515555695238026)))) (.seq (.seq (.seq (.w4 96623550957423814 1478351468301486 209489570667635186 114782320340051290) (.w4 110417895024955838 232153270061079358 318566277871501314 130678750151771410)) (.seq (.w4 109705733610343530 245379180487448286 320814470097734846 19917676908324774) (.w4 59613207902879786 212697018939545410 108860793216500142 212764066406269494))) (.seq (.seq (.w4 89728698220355717 314479659463543238 133217625613338446 64390177674431486) (.w4 62841342810621850 93662866588240478 110551038765762382 205691389282688778)) (.seq (.w4 12458654386948430 298018784979255726 127438635663956814 305752801338660574) (.seq (.w4 136446813979748246 128141528473206842 336434930945691434 126740501434140570) (.w4 206013834024133534 219342023553393561 93802079420876378 110552146814245866)))))) (.seq (.seq (.seq (.seq (.w4 205692089231279306 111818569763592098 119558586051268346 126737915837224862) (.w4 320815174311551478 305752801338664870 136451388074829718 128141528473206842)) (.seq (.w4 45499680182570794 205975625938573126 159818316839068146 245382204106932266) (.w4 159852869646093882 243975649511277041 128147464038318882 19924621848805434))) (.seq (.seq (.w4 245386692531912746 108861334464271811 57353757421044278 92115244041964446) (.w4 139823581709673214 150803596869444622 34691793235152698 197525084250375114)) (.seq (.w4 44826284063005178 305755605925298606 336436228043771598 129130560727485954) (.seq (.w4 1485004381161370 126036814109550486 197569584722810306 285635282010972293) (.w4 65796517497342454 68470607127585510 45113935093341995 104047759340405518))))) (.seq (.seq (.seq (.w4 280705741687294586 126461019503659266 119417848555051914 356561792139860586) (.w4 336434784833440790 90996576717183806 124488701841706494 126423478260405698)) (.seq (.w4 320114446089396010 235524193325747818 44826283914232358 305752801291209790) (.w4 126036813981624214 124492098945755046 1485511360976322 197528975601244990))) (.seq (.seq (.w4 16118901885871450 3588821219476010 262973247589515554 28931322770692150) (.w4 253228582175572534 236091773150494806 199642666320200190 198376407092104842)) (.seq (.w4 280704779578443010 19917616732641830 320814955476749822 119419940147629522) (.seq (.w4 197528975711475766 1484136787155774 305902262070093718 94367661216208322) (.w4 314339656437401438 59605648593460866 119417848487021082 197528975711475766))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356558471945984830 126036814165779802 235533522206660034 18507072296361603) (.w4 493129037451486 225958034207479754 27515555695237418 235527599370079366)) (.seq (.w4 197528975601897270 357131643920518206 356567757566050870 126178646781135870) (.w4 197570039941633474 128711517652193289 45670683040222786 211198793121875))) (.seq (.seq (.w4 254531510862026326 318281822130208850 26670615198246138 305898911799776750) (.w4 108870714660949054 356567757566050870 98454593144462142 64389241401710926)) (.seq (.w4 59606395916193094 60309648588638606 305755605893456734 237923679819729942) (.w4 357129384896692266 209493732490939458 96660805538227546 279156194838782437)))) (.seq (.seq (.seq (.w4 138419389539622778 64389615283773927 305338641904897358 87616042290715530) (.w4 128989848954542698 106899912886526454 305752238567663526 245382204061853590)) (.seq (.w4 336438946735524930 227966502581083427 144327645180529137 57351598140623358) (.w4 64532658952404998 279294136302504466 44826283914239762 110271891712049582))) (.seq (.seq (.w4 86065198331005918 254530402954710814 245379180593745466 305763074752973822) (.w4 336443864588031426 119100460236481438 110558688160848234 146865197757826330)) (.seq (.w4 57350528736101726 90709831786501770 279865019217153106 227926988892868302) (.seq (.w4 277929835658645619 153474795842509853 130956247963736630 225960130165149330) (.w4 27515555695237418 137012121788156894 72560188074462778 198373147117946658)))))) (.seq (.seq (.seq (.seq (.w4 148134686988509058 137014600178009330 305900939026177090 336436228239854654) (.w4 305752238567663526 245382204106942358 65345388191747138 185008080918612846)) (.seq (.w4 57074220628772694 94647801441879646 318562073058806410 12458680331607810) (.w4 333064979362283842 86068982197977846 245381791792303966 19920747761698462))) (.seq (.seq (.w4 110137983118937110 133358105612855190 341756688785542206 257489695652390002) (.w4 213154058011479590 72270527834429414 124767509421034686 133352835687976430)) (.seq (.w4 187401816379821626 342810672671696218 114352682024373449 336441309206062431) (.seq (.w4 341827056193834126 341784832413078617 279583818911779778 72276558046241906) (.w4 322783106832993994 305902721631589582 341820244629464982 78744366423017829))))) (.seq (.seq (.seq (.w4 120121961089803402 183349480363199890 59467183080809969 56226303888008542) (.w4 336438684962989974 133358762742981534 183355093790428186 84661727546253089)) (.seq (.w4 288585232885032054 342487081000050690 82122139134795806 122375152516664690) (.w4 133213627040337094 54959692262608590 187401816584685118 109010520141407578))) (.seq (.seq (.w4 266316107893768774 344182742885141346 88456571694287206 303080584261077366) (.w4 120262715738228390 121671374878215646 20482898866408622 113086637364808730)) (.seq (.w4 356560142638843442 320821371999822806 183349832741364214 83678888724078981) (.seq (.w4 59894231693069818 187401816303799438 327436648243209118 341826442017705678) (.w4 98593763886697849 301962776154541138 289323606464990002 0))))))))
def a15 : List (Nat × Nat) := [(1691,12053469902683194789471931174377932014093942829181151673180176),(1511,280415767951147640782583821961679851479057),(1994,626468390340808048813595140235),(1762,2676323559362299896212747636656746723518291973),(1549,1550076028831033287972443882968918996769947655),(1409,849337058926828577099724984431466013808145295732215829335259840913412),(2533,112713365028992),(2435,280426735867153101619151483646319826157584),(2391,23386847521988796682276597786370940396465954340880),(1302,21376758701784678896942306829818266239240988114960),(2428,1551060605763564544750663590292823548308520214944373227566),(2055,3885810273399996706175486795338368336411333984283130946492288798545205272180372512773)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117026960605908369 305762465184550278 55806582517992590 322792310894954010) (.w4 305902721631589582 342771747208504410 78744808903581727 99714381131225474)) (.seq (.w4 78041340628212099 133491296632637798 95211524426373506 57360549071095438) (.w4 288591434858039346 257480976815693826 59886007067420166 127721776865674906))) (.seq (.seq (.w4 125752457095220790 113085834045235230 342767868780021298 336438684962989974) (.w4 133358762742981534 84656728377434143 266065714253571591 120263926889386790)) (.seq (.w4 342488021618067630 106056201099484922 57634602166586146 74944527228674470) (.w4 125049078893447478 124345056441208074 44834882453315614 133352835687976042)))) (.seq (.seq (.seq (.w4 136589643136175246 342767868780021298 336438684962989974 118260270144103326) (.w4 117589742895570522 108162354194488754 342767830126103694 320821371999822806)) (.seq (.w4 122482394841948662 59469850313172578 336436228225967454 127976113280060558) (.w4 128152038136817262 322783106779647786 305902721631589582 345584722278328214))) (.seq (.seq (.w4 345725434854837634 187401816303806054 356567762158429530 119846314420250215) (.w4 345870136602201402 342767855895123034 187401816584686734 342810672671696218)) (.seq (.w4 125471197066759357 105625492004898462 122514498483856522 113092843626106246) (.seq (.w4 187401816303798054 342771747406423958 327435102068876634 336999649589300942) (.w4 337032919274687686 112100388202029989 285065812134267098 85640507621575402)))))) (.seq (.seq (.seq (.seq (.w4 104219269171840614 96485566581640074 86347270274353978 91137795446476538) (.w4 55804091631476178 133352835463189594 136589643348642958 305902721492788182)) (.seq (.w4 183356030393452190 303084969422686581 55804091434077670 124767578136972674) (.w4 187401816571843674 336442756415562230 241157188088211350 320820439931096346))) (.seq (.seq (.w4 119979037679459015 110277157522580646 162069140460119386 327433624557785958) (.w4 136589643140763338 87892376186193926 313181429316257446 183313132103600822)) (.seq (.w4 106899457572675086 174771657570198874 83668765714746521 305755653155398338) (.seq (.w4 313256731928895990 118293516137341633 313213095121198606 106893487797641714) (.w4 292667229057819994 313073929529000242 117025036273000758 128144848546106530))))) (.seq (.seq (.seq (.w4 305752827062193962 56656689622615582 336443426638338758 119108659329049502) (.w4 10774520422801034 299147085757350222 114212056035166658 313215100824653278)) (.seq (.w4 56648546365023190 305759552897746462 356568217228878326 342776420135931450) (.w4 127581868460645063 69314898842294602 246507060297016278 133211475229477122))) (.seq (.seq (.w4 103373693152070654 72270528018581078 175325545097268622 87897835087799401) (.w4 127588383786338242 127439455762848370 57071059512529782 114773627275254926)) (.seq (.w4 257234909344501134 292386249024147425 110270027647879498 292419998697326238) (.seq (.w4 132653949893412225 292385866579773698 69878845427097698 320820440102151334) (.w4 336434930916461566 315612348823079450 343894494632281694 83670913052904242))))))) (.seq (.seq (.seq (.seq (.seq (.w4 330103251525635274 56648546613135898 305760042524018206 113092839311614454) (.w4 241164146792277910 292525556308417679 69878845228650958 125195846516024266)) (.seq (.w4 20760461064865334 108023871481646254 305902262075988678 356568217228873418) (.w4 336437134298517286 183875274514802191 127441826854151322 54260871024806886))) (.seq (.seq (.w4 133352835676969434 72271206511087162 127444927610264027 232854068126361202) (.w4 305902261866660186 128152364552496030 232887865282727722 279578218274425793)) (.seq (.w4 110981501913997314 215543356908180846 1908926142682942 232851993603022350) (.seq (.w4 133211861805369630 356561877853998798 128145402432261922 290985024594579242) (.w4 342769428086854862 110978962486698910 119982323359482202 345447923274452474))))) (.seq (.seq (.seq (.w4 133352835724811866 187401816303799438 244964480066986910 20909784267296314) (.w4 345345072729491742 345303085166956085 305759668974585394 54968449722814010)) (.seq (.w4 336438684962982174 345345493636424606 27659359697309049 12176870302754350) (.w4 122374985007827190 106900660221578494 56226329672092814 305759668974584402))) (.seq (.seq (.w4 54968449722814010 336438684962982174 345345493636424606 119278678800403793) (.w4 349215436152184334 122374985004550038 59604291587739014 244954236417156694)) (.seq (.w4 305754699617338906 136589643348642958 187401816571841514 82164844237628762) (.seq (.w4 78181416483496417 110974917738962714 231872466172445458 167129029460956546) (.w4 55806230330937126 137722513707699678 124764421329590774 128150814248870814)))))) (.seq (.seq (.seq (.seq (.w4 349068359505874730 137715216831055766 125189631851570266 55804091545751010) (.w4 82124132059647362 305757912501526606 113092362395656694 336437134298523542)) (.seq (.w4 116709069725043690 244957212829492850 291822766363969054 107323216469369334) (.w4 136589643093056438 137757277405390170 127582083117289901 80011257319327674))) (.seq (.seq (.w4 279576762280511310 31322859369988254 496470405483570 220749527181754390) (.w4 4292615985633050 1900302138277990 215261401081649986 320814470097738962)) (.seq (.w4 249602095606076046 82120953795251770 64389220160446962 279547759700021066) (.seq (.w4 80014083284214538 81138239557936686 141796676794386970 56648546540659670) (.w4 305760455063307806 113085834219954678 342770321274513302 336437168594422046))))) (.seq (.seq (.seq (.w4 280711415424392719 118715148856527106 122521834234777534 55100455467555634) (.w4 305902262008876430 128152364552496030 82130785161514794 160379191169617738)) (.seq (.w4 125048894157293230 55950627128419286 124767496477541962 82120953796304398) (.w4 305756361837061646 356568694166331894 126460976379110927 125330579575604762))) (.seq (.seq (.w4 298407003838420174 322078294125248530 27374075272173650 134901158521774415) (.w4 265506217739887694 133209847572399782 90848602194120398 314908168332944119)) (.seq (.w4 10775572701322686 113085834205924626 56656689655121926 346288234430139914) (.seq (.w4 273384252727822666 124492098945755030 305903198162329122 91555144935253518) (.w4 346292142873840018 9843 0 0))))))))
def a16 : List (Nat × Nat) := [(2433,5620397618571667289661722464044148966318014528),(1302,345764273487444126391660677390960284934192),(2480,631425892157668926660791214219),(2435,62267243776038112189693998),(1942,280426735867190245563724037610956441321536),(2131,11048741267992733623480650216209050883391474761780480541016069),(2460,859452389478809083675393177425784095894323787358340062507310403502126)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126455186729936497 56648546430428118 124484514170603038 305903391450668578) (.w4 356568694166326334 98589769676924431 112662951555958362 141232206485065658)) (.seq (.w4 116320223580455558 18652456863343166 10064369126679142 356690604786218) (.w4 37085008979886094 209213511312671778 10908072608072110 113085872577910698))) (.seq (.seq (.w4 125471407333379094 136589643303292094 40043258138142042 356560095461573926) (.w4 320820439991914002 104218723694322171 123218057085520226 8092614043837794)) (.seq (.w4 101267857778606090 69042310203640334 127306397735127330 106894015844648050) (.w4 307866758655184014 128151943714901522 112810428046577450 305902721435109622)))) (.seq (.seq (.seq (.w4 215822688852419067 338975709275032514 306037115216668062 125478352273739466) (.w4 187395833649892542 336437134298523150 306078188210954738 15129793348309685)) (.seq (.w4 320958158048007090 134478056859966122 78900855767538 287324299416507002) (.w4 104078613275150926 57353148673886586 66078009625740886 179512687241135950))) (.seq (.seq (.w4 118010348998429214 356561877859508730 125471398735973398 187395833649892542) (.w4 336437134298523150 306078188210954738 116328732060231081 108297860274390690)) (.seq (.w4 118015515956684198 125471394441006794 127587928541955738 187395833695241734) (.seq (.w4 70607413649910 136589643301328414 227755573525030234 230741691566065838) (.w4 57071639303751502 64389859856295474 127299573236439538 54255996244403614)))))) (.seq (.seq (.seq (.seq (.w4 307866758608129574 133217363661622802 342777034294371230 136589643301459150) (.w4 346435770010936666 54959198343335418 305898650021339694 634459232210002)) (.seq (.w4 128151943825398266 336442296856940330 303363029903255159 130395574380336970) (.w4 13866952676150630 126881341991226598 9218449525899914 40463692308748742))) (.seq (.seq (.w4 5987341311220966 108156826601194326 259875369520926238 108871328666560118) (.w4 128990068038374606 202034838568371486 110971636274364710 233976093752891986)) (.seq (.w4 136589643335803386 5041632612781862 8377469219573053 71434163617236006) (.w4 78044162199590198 171246597508243230 171210760426556745 99714681678137558)))) (.seq (.seq (.seq (.w4 85648685256739038 72551921204528742 106048942459129594 343901267747081142) (.w4 80715464543904370 133352835671725686 136589643143517390 237075686019760366)) (.seq (.w4 202348401331995686 279580795254803393 59463412244750706 166571348413876558) (.w4 105906705945004254 114351672741399486 202312113126311918 133217368126457406))) (.seq (.seq (.w4 110974832057453710 233976093752891986 136589643335803386 100848677810671398) (.w4 108167283733135502 108860599902608470 301923272268523022 112811042233848202)) (.seq (.w4 343755061748271922 65376100358754234 11191913839657606 145878179830107142) (.seq (.w4 49334728289747206 212866758955041402 2187209980448382 136589643123068222) (.w4 39620899462776094 166566174063135014 59605768838124750 324086032377120550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71434864645842629 346428405232503118 320820440104109630 20199152068267150) (.w4 110972598352025198 233976093752891986 136589643335803386 108019465013759782)) (.seq (.w4 81145429216134814 336858675857430134 255230736042894922 320817279023258842) (.w4 110980844854119446 233976093752891986 136589643335803386 202355591286951718))) (.seq (.seq (.w4 280421900194613601 89019474397173162 280146584258283094 59749650203484530) (.w4 82408918451947310 125752555884447386 307864958784179398 356561877878640330)) (.seq (.w4 8378040517858510 37373038134109230 136589643234476050 301294045600747302) (.w4 301252191053745689 187402426422722702 336437134298522102 227748594264515066)))) (.seq (.seq (.seq (.w4 230741691347568814 57071639303751502 127721398915507762 346428838839524066) (.w4 305902326233237054 110982390973140682 233976093752891986 136589643335803386)) (.seq (.w4 108022196612960038 336433118444717726 27798039919109751 69737940379044194) (.w4 127160192656154634 45113870741736634 108164235242047014 259879561289599218))) (.seq (.seq (.w4 110977683588327030 233976093752891986 133217363829785150 342769475378678926) (.w4 128145647403209934 123471302453169962 109566516375650698 124346469450845530)) (.seq (.w4 88315829910802355 191054269585892438 57074804729647882 115765184917738746) (.seq (.w4 198233642179824634 85923155202870322 348124771037415130 119141583245346730) (.w4 128989831649892838 187395769054465622 344989888347832558 343092757554465462)))))) (.seq (.seq (.seq (.seq (.w4 58057957292970965 115760254353737922 11191913839657606 9222757335892610) (.w4 343050984460064154 71049542440626 34836512148358338 119143082135328006)) (.seq (.w4 128145423907098314 59465400656531242 91131326940515410 39656371559271906) (.w4 39619563680245409 110981454782205194 35678093667277394 125049078893445414))) (.seq (.seq (.w4 54959705042783406 242004276939261490 124345374174288378 136589643301588442) (.w4 133217363671715622 113092839311608894 305898650008496022 325038454258442747)) (.seq (.w4 301961088222431246 325880731706007554 105765968477620330 71146019494759186) (.seq (.w4 85641134732412518 133210547720621006 105488045624822711 105906705945004254) (.w4 82405864907541438 79455531584889459 85641074578491554 89019474397169242))))) (.seq (.seq (.seq (.w4 57072279295035754 327435810569786626 64960540988350354 145595940617129710) (.w4 80716026992600622 56228485743971846 125330579575604762 187401305269013970)) (.seq (.w4 336442756415562230 342769475378678926 2182657514971643 294359610274546542) (.w4 128990067853036626 225535327967314294 118010349060689466 305755558577380906))) (.seq (.seq (.w4 336442301323611610 314481094005399727 41871427965748842 9220420879976258) (.w4 42574239239573490 123919378082890022 40183097984359346 119561579478581310)) (.seq (.w4 81137943302309870 118011461385389862 271697614776503486 13160666758322442) (.seq (.w4 106893487616493090 19925236007244430 136314718149747194 136589643136699974) (.w4 210085210 0 0 0))))))))
def a17 : List (Nat × Nat) := [(2435,7600981906254652194862),(507,2854842514968976063014782686766774849570431055),(1183,23386869886710237516251122724656395415490624184478),(2437,190836766240242457395700695241145743321513625312346212),(2204,12857067688863428855644240888198122306058471508695334919864378),(2174,7600981906254652244026),(1602,326705304023381587796501736587205750095930)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 305902721528303065 280708417501436171 299141648239496474 133211419615762170) (.w4 306034276267921102 136589643335803378 225535692823668058 116293480065213342)) (.seq (.w4 265504576770609298 291822783516711590 320814470097740274 336437134298517078) (.w4 96485144527079958 336435648185573442 342775483990868534 315436763910703638))) (.seq (.seq (.w4 110552945939253942 114771484219348894 245659250947334210 46376887329694006) (.w4 356563527072941578 342775483990868534 128145423900151362 126737916065812266)) (.seq (.w4 245701805706516746 71431600417082693 110277153214631194 306044129153584270) (.w4 336437134298517078 127582340776534326 299182506534181702 83817740948148617)))) (.seq (.seq (.seq (.w4 290556047453523270 100847539419547906 336442296834918934 306044129153584270) (.w4 127585415997230554 245702260959157062 235668229500898629 118010198691486374)) (.seq (.w4 129130006480625766 110978392371301850 245661175042742790 136589643315356150) (.w4 342775492314342746 132654868003660274 336435648392136106 306034276269100054))) (.seq (.seq (.w4 144011193278210546 207664656083786474 64388957955096634 6826930193370110) (.w4 210052017882071050 15132666583259042 199221420440616962 126741605248074510)) (.seq (.w4 320820439933589770 19925236057574366 136455455638102522 128145423900151362) (.seq (.w4 150208968519388970 117870724065200110 110277157356250282 56648520662977678) (.w4 237075686001289110 225538965473133606 136449163345602062 115442105906438642)))))) (.seq (.seq (.seq (.seq (.w4 108297856030675090 305902261980304454 336437134298517078 110270594609651066) (.w4 11056368019147858 157136972925308110 118152684258918462 105204629140213906)) (.seq (.w4 167135102704094002 128567855573172790 325178234025086546 336437134298517198) (.w4 99715205645142978 162067732695811670 356561877857148282 110975574836578838))) (.seq (.seq (.w4 108158871050032219 320812919411512410 356560146933943354 325877970192245242) (.w4 634459232210002 128151943750425082 336442296856940330 322644150802417646)) (.seq (.w4 136313592868313906 113512401591772115 93631209681920498 113233357714032214) (.seq (.w4 108297856004983118 249605260772183234 113085937285276146 136589643136837134) (.w4 225533545275139418 3272506592798614 11755039875728382 71431660837082202))))) (.seq (.seq (.seq (.w4 19919454978646518 356560134050483778 633445406941690 128151943750425082) (.w4 305756357736075050 59464271309734127 182610402377665870 127019193393158822)) (.seq (.w4 320814470097731822 55944880465841210 110971825533298582 233976093752891986) (.w4 136589643335801098 8419332333309734 279156040245906353 2189963238245982))) (.seq (.seq (.w4 169385017124913974 290556425472117554 113086641499087350 56648520662975030) (.w4 110981454849976214 233976093752891986 136589643335801098 336434931145707302)) (.seq (.w4 94197432123328770 113226485714323050 31317568192324790 110550755419292422) (.seq (.w4 136304538914068298 40465328636628562 244957105376005306 17523537719534066) (.w4 61997872405843583 210054156777622638 31737263559613726 73446209817606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114634199803172770 2188906676295274 19917805893387062 56648520585645654) (.w4 306044549780801078 634459232207142 128151943750425082 64396731866091306)) (.seq (.w4 8376661624038746 2040793655386178 3278309079583930 157942709659436030) (.w4 100846976796927534 201887989430029466 81137943298775494 113087672465957366))) (.seq (.seq (.w4 56648520662319670 4161095644939830 342773035792400402 136455262207020602) (.w4 106160118633538034 265647689452685946 134899981533258778 133210714982909314)) (.seq (.w4 110974960873180878 233976093752891986 136449163345602062 336433221523939826) (.w4 290556451035090458 225533532390236662 115017969267713942 305901797908086842)))) (.seq (.seq (.seq (.w4 55947070797451918 633445684160406 128151943750425082 305756357736075050) (.w4 8411876148289603 219208544578771261 8378435479340994 57070797493831398)) (.seq (.w4 88315460527130206 87898664084643578 110271887412889242 110982390973146458) (.w4 305896734218456542 149252168784187539 237081166211124706 633634381562918))) (.seq (.seq (.w4 56648546365020666 128145402515228190 167135102660448042 306034276498613594) (.w4 315575517342802418 45680092121900858 199923849359458734 325037346186661690)) (.seq (.w4 107171724331389438 71414608631602 133208915354130454 19917676864801758) (.seq (.w4 126596448438919666 126455405804586526 236660353844184630 320814955196911102) (.w4 225541160485857174 216985963423796286 92115244062279541 119417732471391906)))))) (.seq (.seq (.seq (.seq (.w4 240453539262596762 189927785386413502 57072283583843246 139825389854983774) (.w4 325041744231337858 265502266218185626 270575996833440814 27373770252160570)) (.seq (.w4 19917715519508170 100840130658640370 236651794036754966 126039618521599038) (.w4 126172839908148810 225535624320066462 342775492580681050 96485179777914903))) (.seq (.seq (.w4 216950431099854446 124485759769840702 56650685257551374 320814955196255754) (.w4 305899813910423446 15133255217354775 47788170655764982 263249478414569682)) (.seq (.w4 117727744391585086 19924621821152318 55944880664814066 306044550027087362) (.seq (.w4 225541160402881718 83819669215284855 81137934532157226 19497259771660547) (.w4 10208645489296706 128148262880087838 237926492978348082 108018498472575798))))) (.seq (.seq (.seq (.w4 126459254085979766 56648546430422526 225535675643528734 342769475331621430) (.w4 336442756576256498 25800606539779214 15270256021405698 109705050612634058)) (.seq (.w4 201607274674982466 128145423900151586 262235631106854698 237076059412694510) (.w4 337702989992364206 213150574766007890 133352835454144034 125471639253886870))) (.seq (.seq (.w4 320814830764625426 336434780642157046 337744118816375550 321236966061843049) (.w4 337703496773740138 128433418801843482 136589643136699974 187395833480029530)) (.seq (.w4 337744123090898318 177120532202857509 58478309834294986 66219013401937514) (.seq (.w4 327533105477389290 308575492476175958 21015007682563050 21189111813178046) (.w4 351845868831482 21217484227415470 0 0))))))))
def a18 : List (Nat × Nat) := [(2292,212532849144901226949604088246335933935152953888595973),(1302,4056907819862174163094646749904901),(1434,3033228055294849568627905748864818282257022984),(14,5517171973079637750708365370163208),(59,9736190512130238944365836789489760),(2141,347125402975422677713109348513209735774238),(2435,927854236603351098),(1514,344185717895132648007081910301),(2399,344399987103270383362535245435473626660910),(415,4605452374016579048341630331875436128235520064),(2313,190088477703010875347068754756562520852851697871077516),(150,1762652563947696796695786474939802632396740598994937584758588715433989)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 212871277280298185 116329470636657334 127298843014931970 113091902828774930) (.w4 136589643118749590 107315777461751314 74952979724306074 125469959867272590)) (.seq (.w4 21218957645783966 222444849649355125 336437035709432410 320814830706959886) (.w4 304776992450912758 58197148384044178 127299950943603050 74099956267157078))) (.seq (.seq (.w4 304067662300121150 340102158706214706 119560183892216114 1903282563910762) (.w4 303647829326498790 118009206483526150 110271891731980786 128145643142588310)) (.seq (.w4 126737937540648746 337708483260386702 306500855928657102 160514492336246121) (.w4 57071656688231642 177683104186959466 119559024005941142 54677736452066850)))) (.seq (.seq (.seq (.w4 356561877878514162 187395833490378298 81567641676746126 330566511184776686) (.w4 279578218274425793 110974930814574594 213575716501392490 349102988450791478)) (.seq (.w4 306465967743240502 133218338609242190 342777034294365902 136589643143647010) (.w4 187395833480029530 337744123090898318 189647414189559825 57633799207587006))) (.seq (.seq (.w4 105767458760492634 139401798721011722 72412403736582050 118012500816234902) (.w4 82974694697411198 54261815925083218 305755919650590246 106893487636942538)) (.seq (.w4 109715753577943694 136589643136181774 187395833480029530 253654445521052574) (.seq (.w4 99996388577452514 57354213800085506 139970959201075762 234402403712438146) (.w4 110974140541372210 133352835688112626 136589643136443294 304317162301629786)))))) (.seq (.seq (.seq (.seq (.w4 95077530023955450 246652775907923706 127306865830856618 133211926167099306) (.w4 109715753575321294 14992478967107138 128150878495377050 210899015418449706)) (.seq (.w4 305902262070086938 339392100899595166 320814933771494834 348089355862352374) (.w4 57634537715337130 339680246893055302 118015911232349586 128426323355307722))) (.seq (.seq (.w4 114775250837245510 128147202014519854 320820435835752234 26815908788937206) (.w4 204564948228050350 26108442666407338 214170774734030 57774484874526730)) (.seq (.w4 65936649347859482 237076562019944286 110981527639495782 109708323303395018) (.w4 305761588799799722 128990067941246066 336437134298517078 127439464419102502)))) (.seq (.seq (.seq (.w4 305896798890427910 57215485251396510 339675148766612506 108863795362600610) (.w4 136310410055975754 136589643136831058 203893502927507238 14144708162167353)) (.seq (.w4 44684158995726618 308570360007300678 136448342991635422 26107236021215811) (.w4 351850387543946 297027785621439642 2187652617017250 40043266567507658))) (.seq (.seq (.w4 136310410055975754 136589643136831058 347944409276813094 201616259686663842) (.w4 54258186677584926 14999423928305170 342773679884535450 126744414324722878)) (.seq (.w4 336437134298518734 305902721435116018 84382000603235359 70791942801759) (.seq (.w4 109003476354796906 132366131206883678 179512657273626026 98167630148601462) (.w4 57071647893161814 46240797138159198 129130573469256810 59464911114538554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 325881156897541118 288303526004066574 46273168169831426 133913453294199293) (.w4 58056612968335038 355393623885394 43136381732323890 46238761339394890)) (.seq (.w4 356561877878506614 69738721922843050 339532637485341538 337708998656459806) (.w4 136589643191094802 305902721603020122 347939667662022158 46235913559279266))) (.seq (.seq (.w4 339536717642796526 337708998656459806 136589643191094802 305902721603020122) (.w4 78746311206741518 19776153615405030 245942645810203674 339533079801832054)) (.seq (.w4 114778948748903454 126744414051967534 305902261931281902 356561878053228234) (.w4 336437134298523150 256919590196258175 128145642926050386 260829166942621482)))) (.seq (.seq (.seq (.w4 324614322066882994 162067732695942746 90848731166743930 54818177397886498) (.w4 113085937124443682 59464863767537558 127441964090859622 305762460681181034)) (.seq (.w4 147528999106454006 13165442813469786 342777034502377166 70606239147390) (.w4 136589643307095198 271700209092433055 59743989491108926 305755794954980678))) (.seq (.seq (.w4 336437134298521702 320820440136623486 8381296065419163 212587843863382466) (.w4 119558319599717930 118014820113126558 110277157522579558 342777034294371230)) (.seq (.w4 337709870555139642 327570543820841063 279018760157988438 69884003703659898) (.seq (.w4 127300947394890178 55241137119890962 320814469936914934 336434784932669334) (.w4 57353577033599978 98589005133845258 78372530494170 36806270084121474)))))) (.seq (.seq (.seq (.seq (.w4 210198592256806794 133211419615763026 128152364552490702 305753007661584170) (.w4 320820439935946278 286476889296508759 61122636411899114 241859489064100270)) (.seq (.w4 123218164375423158 109008810475068702 311944645091988854 128567146774466250) (.w4 305753007475461690 111396997259134622 91133938362286454 356560138345319974))) (.seq (.seq (.w4 320820439845637674 245805554770149751 108723985726906326 294216841208464998) (.w4 289569953091494346 13162603795777426 133352835516925606 136589643136437390)) (.seq (.w4 336434785116816118 56509990752425814 30332822460499514 337709393971454054) (.seq (.w4 98455159909885454 64248486711330834 304493057328483434 13162277332386358) (.w4 56509990752425814 356562492219524666 336437134298516526 30332822228372538))))) (.seq (.seq (.seq (.w4 305903391647670374 59892830442857374 305902261858279606 356561878067782558) (.w4 311948290636351938 265507170927706114 356561877857143942 26680021289864762)) (.seq (.w4 320814972405883378 258186608834093558 183455042134017702 311948532084316282) (.w4 211537890313438 256925220867873354 126736885042186178 107313260555208262))) (.seq (.seq (.w4 167135557923971574 128708597403815054 337700417332121146 291821001308186126) (.w4 99718305512662362 325176378522275714 78252269182950 193306666222949710)) (.seq (.w4 54400083806983262 167129837027526166 108301425369091214 11333016399318546) (.seq (.w4 320820199310822634 19351849191154166 20625268326728926 336437134298517286) (.w4 123891401765749494 123217739101704774 153323102 0))))))))
def a19 : List (Nat × Nat) := [(599,22499609431771248104233744528078235360828826605156121000280080),(2399,62267243776038114404458560),(1319,42013087109938424322449437),(2073,62267243776038117357518927),(215,62267243776038116619321423),(1682,334871914574503255169382061977333949489169),(1169,409337289916182670993093092476898166760339699678011443)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 279575800320823877 111816400550561614 42863333578180182 112806996054442718) (.w4 108019370538508790 128148636518909598 64249440415321898 281797536356574554)) (.seq (.w4 220467017231567194 127584432450376842 325880431042959946 110975377297575146) (.w4 12877825940980594 20627136855608326 291821001051671742 305762499328541430))) (.seq (.seq (.w4 356568217250243062 136589643335797806 110977927637607770 136589643041678978) (.w4 117025753770927747 636894475785470 237078717997974266 305755580118010670)) (.seq (.w4 136455455685414030 337709870555139642 234372009457028386 117164583998526922) (.w4 342487081019706618 57641216413207330 288306090288555558 345583189803868582)))) (.seq (.seq (.seq (.w4 113086641499081982 291829127211717838 54961603470101790 346856875272644502) (.w4 136589643234085950 136455301053752666 347245115795377954 17808985358402298)) (.seq (.w4 196264923689713674 233414264859859538 202030071154671634 128433504430397946) (.w4 118158027199155786 356560104043251262 110278407358188814 336437134298520046))) (.seq (.seq (.w4 136308421757445646 102532492932653554 280850340454404962 95070769790389010) (.w4 57634408864089686 348117697432985370 12598532895875110 116748882787896326)) (.seq (.w4 244954236502088162 291829127423397014 117589781551189278 233555539162769026) (.seq (.w4 133352835688112626 356561877910096958 128427122221983246 136589643136831058) (.w4 266037944366605658 120682411411702430 85083566314561882 211037614041143202)))))) (.seq (.seq (.seq (.seq (.w4 196403281808263622 245096855271972602 133352835473022658 210335563047046190) (.w4 10629225939799046 211183922372612814 128145642926051110 305753016251518762)) (.seq (.w4 305898649807428826 202029281079237283 169384888120967594 128145647403083414) (.w4 305898650002591530 239933114616710670 244964209425718341 127131748274605626))) (.seq (.seq (.w4 347558548422993482 210899002832260282 336442297001643286 305898650003777038) (.w4 100418584080064615 66358544004617254 183739210006597514 305755580339390250)) (.seq (.w4 136589643140763338 85081215946958170 262266210175223390 181487942638830330) (.w4 96482044583412930 58486362879233130 109708937415304706 59605622833090106)))) (.seq (.seq (.seq (.w4 325633491923306766 119980669531137697 202030071154678250 100426134462464426) (.w4 291821001128747934 136589643234086454 136308421762164058 54961891297796594)) (.seq (.w4 305903237046404670 177119892258720551 116606431572068190 122515288602380066) (.w4 20906627556248914 81560439068367666 305896837330308658 128989827340636814))) (.seq (.seq (.w4 233562767595867734 342776420135931450 54967320146153254 100461688419714622) (.w4 171491788605950741 120403929985649526 122200558872890786 303081357414569214)) (.seq (.w4 66219013401937514 176837279195927654 492600553314810 37367171207725818) (.seq (.w4 210336439232431138 64531211680814842 305902261860115570 356561877878640330) (.w4 336437134298517286 57072093744433694 339678438711434642 136589643136700194))))))) (.seq (.seq (.seq (.seq (.seq (.w4 212868863680095671 211117009999558 128990067762725150 205164242035084886) (.w4 123638779025096969 108299612668764110 286509982021129422 57076106136593501)) (.seq (.w4 111826399447031026 336434785164135566 328526948039855082 343796990191669118) (.w4 107773028195837474 84094422425338121 276021685837040694 343619127271294550))) (.seq (.seq (.w4 115897663119233906 6269078413446134 122796467287696822 133211384964776698) (.w4 59605622811201230 128148610951481886 17385239614787370 356560142704641350)) (.seq (.w4 59893132130717022 305896570962519386 15271329797276091 122828945948344326) (.w4 44262474860922093 15271080539264182 128708352421733926 115863201493880378)))) (.seq (.seq (.seq (.w4 69351702428975370 9397867342921993 58056625853236937 34834643648056542) (.w4 40181027715219634 59894377763250178 133211750139497822 59611661604424846)) (.seq (.w4 100426216256244714 136589643234084414 109010090472836902 356559876414046790) (.w4 336443426620768750 138566078562542066 273848323903524602 57072210807037721))) (.seq (.seq (.w4 141091924167951962 273808513886259390 69737914736517122 133211359199561030) (.w4 328279526874745998 233564743277677350 136455262207020602 337708509208055586)) (.seq (.w4 17944541984433678 37225531715682318 128708352479401722 343441892032450106) (.seq (.w4 9369516361328158 343612834903166394 119283819659067570 187396031045117562) (.w4 91129342729331190 56227691362853934 136308421660452758 49329170430238822)))))) (.seq (.seq (.seq (.seq (.w4 192602669500661762 43136050934907330 47506137375119266 305756361837061646) (.w4 280104292972307838 57211530722092902 78746930518624618 82968479676434518)) (.seq (.w4 81567955422357014 47641145373034430 17803732524275042 351845868569026) (.w4 212866767584822470 133209482500576714 187395906497483406 56227691362853366))) (.seq (.seq (.w4 136589643234092950 305756353254860122 47544547399376998 99547179278081081) (.w4 99856866674024786 13865913278073318 18792086143960666 82686446338507294)) (.seq (.w4 78182683621264438 288304397876274710 26821080838514322 168678752538528818) (.seq (.w4 212866767545238010 20202953003046346 108860904845018398 91137542024791366) (.w4 187395906482933450 291821001124028918 336437134298520046 305756353254860302))))) (.seq (.seq (.seq (.w4 100426504047625790 76576351423466 6270821923226434 78045356236541382) (.w4 187536055531146282 119839730203038234 133352505013641638 127723211417128078)) (.seq (.w4 128148610977826366 337710064014790442 305902261883703078 109852650509404094) (.w4 17805300479627706 347137615700756054 64248486725223626 196262084779513762))) (.seq (.seq (.w4 46092143981566546 69746006145963630 107322352999271982 291821001147490806) (.w4 336437134298520046 305756353254860302 100426504047625790 196121106834302067)) (.seq (.w4 74429689168370 107177711542542090 121817743261507622 254249409022858698) (.seq (.w4 114356684698753502 113087672465951806 187395906497744450 128148610701271542) (.w4 136455455666671402 356560104217710370 328273256362476538 1094414699038))))))))
def a20 : List (Nat × Nat) := [(2399,7600981906254652637263),(2464,3488918633314742076925078980108317),(2073,62267243776038117357248576),(713,628935807200749217762152931392),(1457,86745556247657472481255466),(2442,8377174962875397368611766849904664),(765,344402313515887289184744965971854146805900),(872,86745556247657472481255469),(1684,425893387855771950988610895917),(2332,510093261013304251344474464320),(254,5131959722984886011596835004211264)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113792029701121581 26811129440439490 110974582813170258 356561878039339506) (.w4 336437134298523150 100137318435628414 288306090061537034 113656175590574270)) (.seq (.w4 20900142045531298 336437031384714266 305898650021334158 244957069995641102) (.w4 288311213955943726 305898649809522378 254245741120787914 136308421660445214))) (.seq (.seq (.w4 56227691362845690 128151943812163478 337708934438391594 68330587099931231) (.w4 113654968687339202 233555681143102522 342776420135931450 56233957541351206)) (.seq (.w4 328273256362485654 254278550426946078 64248748718237381 46092143981563034) (.w4 108860904845025838 305902261790121018 128145647437554590 291821001337933610)))) (.seq (.seq (.seq (.w4 35862893263267162 86344658921784961 110980797724296806 108300767966857522) (.w4 233838994287824278 244954236502088162 328271284775095494 305759321001364262)) (.seq (.w4 167129029573681654 342769501148482702 128989827362393890 337703771693715030) (.w4 233599313688856222 58479972145767937 59608045123215054 233379725939902398))) (.seq (.seq (.w4 121949491262063166 54537196342543998 305754682706693662 136455876365460382) (.w4 291829449351302714 342776759468891354 305898649906783614 121951565801105047)) (.seq (.w4 246229712841411666 305762799991981570 342769501148489050 233561792757310846) (.seq (.w4 53410281955238390 108297894800071514 276908780303226314 114638159675464162) (.w4 59609454058743446 305757912472685566 128151943839162870 291864672564219690)))))) (.seq (.seq (.seq (.seq (.w4 59886084171178201 122515684019210690 305902261867056670 59472470235089982) (.w4 57775441795589466 162061784354856698 168119032405494770 87893333944636634)) (.seq (.w4 117871213576657534 305902261857624770 113087672269868746 136589643136313238) (.w4 185708283960862042 107638329615912214 258186489531141417 168114213424799930))) (.seq (.seq (.w4 356561878039339506 59885616018820142 57352795477878106 84239918993182690) (.w4 133350597881831462 129130809868881038 168156381459058234 90849671785545965)) (.seq (.w4 117026943329569218 110277157522576042 168156995617498458 59886084171178201) (.w4 122374942026179266 233558992382397730 113085937285276146 233599313472464790)))) (.seq (.seq (.seq (.w4 254075244928372253 116187346029710266 120690864020064334 56650779819713014) (.w4 191901984304469450 167136648997569866 234961243265237394 20762698817143542)) (.seq (.w4 337708509181444522 128145411214352882 327962001155100458 57072743372231754) (.w4 285912264260133966 265511058140897402 133351452488835170 91129338433702974))) (.seq (.seq (.w4 289575844726015654 295904252459944014 291400386338688142 204703984630438382) (.w4 167134810519967054 325881582047920530 136452165408587930 108720167271861826)) (.seq (.w4 26676173054746310 356560155491894838 136589643288356042 305762654159316314) (.seq (.w4 132652961094279670 69885064586797242 107316056571972034 69884041094071962) (.w4 295904445770567026 59468716410209958 109708323464088554 55944880654191674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 5421810049422794 191901984304473134 14149218185446730 26676924491432350) (.w4 128712892052999746 42854567478890042 291819815888426682 305762499545212250)) (.seq (.w4 84241871883177766 300974736082668090 128147077627322866 113756670545170218) (.w4 305902261865749430 183318195817447827 330250362651484522 56656951666221558))) (.seq (.seq (.w4 136451439890990646 277182940749174218 26676172975318062 336437134298521702) (.w4 14576636103566862 84238810902075251 127159819272396838 26673205149114870)) (.seq (.w4 56651007448130762 291827641144125334 14576790722389374 314101156952999582) (.w4 250586403093814201 115201109826535778 196268540167660022 47788836335982426)))) (.seq (.seq (.seq (.w4 234961243255154582 136589643136172790 204703984630432378 336441871547441382) (.w4 136454326091458062 249780302141915550 112662925991680425 24424935805226150)) (.seq (.w4 180499284245021354 110130389680193798 103800951109813374 24420649427732062) (.w4 113231888589328814 128145548610840102 297205172329189162 113223646559146413))) (.seq (.seq (.w4 114072650008171478 297169463745914398 300967984289612926 325881822671867074) (.w4 91129342729325650 104218723676622019 262267936865326038 119700538853100754)) (.seq (.w4 114919634849825122 14991860680690830 196264983883357894 141934059806594906) (.seq (.w4 26676924491433002 56374699324673602 71049531952722 142780000868697282) (.w4 136589643069328382 353040201352758 20767822776698058 337710064014794854)))))) (.seq (.seq (.seq (.seq (.w4 211179382395576818 236897694987920094 64248752991838154 106899706857981130) (.w4 337708509181447186 211178420515054066 178669945095169370 115619117545758658)) (.seq (.w4 250586720922436486 113794666950885730 320820439902266078 56367071491460062) (.w4 14991860567971274 3740424785567430 128423772239364102 42854567478890042))) (.seq (.seq (.w4 291819815888426682 136454326091458062 211178420296417694 286337649855145306) (.w4 119841276411709218 122378721732664274 314059581580054070 3729988167206558)) (.seq (.w4 108720167168705870 234967655913821642 20760508308856518 337708508948145354) (.seq (.w4 136449163345595970 167129029734506994 136490640057509210 29344417299104465) (.w4 78041323262643622 5840938731644422 345167205075325266 88456571694294582))))) (.seq (.seq (.seq (.w4 82973998651214198 133211354941294674 125330081410125518 100312459623468542) (.w4 348395723440330957 2463492341171146 119415761017570978 159677188396876290)) (.seq (.w4 106893487632223830 107323216222561626 20206289985798910 320820439944465922) (.w4 53419696520536562 211493593513400186 35117441600393281 348817871635943010))) (.seq (.seq (.w4 57350528670305218 45677847112122906 106893534879089914 342766610635492494) (.w4 126174523670200894 305761984114790182 336436876607950614 230885344244245550)) (.seq (.w4 81418928493104482 47079071492936006 19357007451327934 85928768785547270) (.seq (.w4 348265508796302950 119417582147406138 136167696967079802 20206337335824150) (.w4 26954289437016490 336436331144356338 125337193875442830 100314508200316426))))))))
def a21 : List (Nat × Nat) := [(2070,628933992040884641473933992008),(969,927854236603351119),(1502,130211119179250022040294051642560215285873858173845508),(712,186342739859721423935292045368572762376524665543196701)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 56228481382288161 126182039784721918 100319980063761310 222444849649355125) (.w4 281548383277648918 57211530718677446 98593665173097338 159667498844883118)) (.seq (.w4 44831338934632946 325886452848200814 133211677328868166 107314050828012686) (.w4 69737914498483866 271412862940283306 126596431049463986 126032123894498842))) (.seq (.seq (.w4 336436790913864910 136448845501370062 344499518236991990 64248486972171937) (.w4 126456458274868270 126032098124826162 356568217243686094 100279053506643610)) (.seq (.w4 321622169678455286 196825331175984234 211108381271898 218780606817042978) (.w4 119426270829415994 271412703726077602 59464649103972530 110271891892669418)))) (.seq (.seq (.seq (.w4 125337194086599646 54961852577811978 320814955318676990 100319980063762326) (.w4 264100500609769693 70375220904162 12179704768561258 20904617319530522)) (.seq (.w4 84797560367912323 78751423054156658 204004991691196490 129132042234173114) (.w4 167129832728366674 81559090458987662 3588808140458294 14707181349962230))) (.seq (.seq (.w4 11477915702591498 55806273486130498 117730733728796174 336436331339519362) (.w4 100278954693821010 356564145614554114 320820439944465922 57211801374065859)) (.seq (.w4 69460992181345518 175153914018991330 136871959910483054 36803022896041530) (.seq (.w4 4011020566069526 119416109147684966 36102616846640834 56228481382288910) (.w4 117729397998289490 342769213160232322 126461964206417242 126176877176882738)))))) (.seq (.seq (.seq (.seq (.w4 305896755940762526 29492330639757094 349206201984155974 42856525920405818) (.w4 117728728253013538 100278954428536194 55804091435388430 305757912317627902)) (.seq (.w4 356568693967096894 305897095028614670 70167521855382430 77618638538219570) (.w4 57775352510744690 140106873422285258 84095595249868538 110975287295417722))) (.seq (.seq (.w4 133211677302921934 59464863827299374 59920813278566982 8383928731503205) (.w4 59885912357407066 182855010445363734 316589158306488962 327434169769987394)) (.seq (.w4 271413107674909802 336436331144480422 20769239950101646 126313577396511218) (.w4 55947010733966914 356562251469360638 305897095209881090 276060623130756775)))) (.seq (.seq (.seq (.w4 275361445303748182 69879107473443414 236651914287717998 133352835503163034) (.w4 55102590327524414 126455405741149702 125328462222132790 136454785455957910)) (.seq (.w4 642425322447350 16541591963500718 211220190266702 263390576796570086) (.w4 336436331129929754 305752827278852854 126032128189467158 126182039726917194))) (.seq (.seq (.w4 305900153034449822 47787834543279910 352061284618409174 103656022023570166) (.w4 91552809377670202 91587044493166994 275363635635886165 130853452303896198)) (.seq (.w4 47780400935928277 325881646686477502 106900866374634026 342766967099036302) (.seq (.w4 55102590298948174 55947010702118398 126182039662693894 114490292631577502) (.w4 125330897636104774 172724075949788738 275322984843379962 123783566741672818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 5425323406330950 336438066367365126 90847730330963086 56650685258337802) (.w4 114490292623320982 129693519091538502 111544378878403630 128423149411178494)) (.seq (.w4 125327547296056102 305762654143581698 129130010957778726 193623664913222738) (.w4 122939541257003233 24420116824003170 180501831147785258 5560137973568730))) (.seq (.seq (.w4 4011136530186250 167131675193973870 126596731692852570 126313603166176798) (.w4 114490292853999170 325881582154095174 325037487946534774 6268090505432162)) (.seq (.w4 26670387577425474 342775943384862186 110277157364900338 133212025003773526) (.w4 96477758296592255 69599715507374486 325037483651697890 325882926560382050)))) (.seq (.seq (.seq (.w4 129130637841465522 336436331144351298 305752826984467598 56369218870775310) (.w4 126032128189467158 320814955476223562 28362196928630566 170190801156253198)) (.seq (.w4 275354641951820194 59605098924018282 9788035255933015 110554247056261122) (.w4 225119557729196118 28362596195047674 20769240238588226 126032102419800562))) (.seq (.seq (.w4 126313603166176842 126182039726917186 305900153034449822 130854272639110950) (.w4 60174100362502589 336436958196729754 126455405739970062 125328462222132790)) (.seq (.w4 136454785455957910 219167447096828406 225114790315494470 11333278507011870) (.seq (.w4 28221360488520298 162172032776085026 116041432857386390 68471599397147774) (.w4 327434169983765826 28218324125682794 114493539639041570 126034279967955526)))))) (.seq (.seq (.seq (.seq (.w4 56648546365017614 126174982998263326 305902262075985702 336442756394061518) (.w4 337147314857027478 189081659681187531 57635418224791530 353327922281127038)) (.seq (.w4 110974273440123710 320815174472376818 86065198561692814 80716392301405710) (.w4 140527226198593515 57354699162198582 101122829665638162 143349672692223082))) (.seq (.seq (.w4 113085937124450802 112811557438426178 305903812290874914 5986515603006366) (.w4 310961102062685266 172192886120324286 19492148580384770 492884014203158)) (.seq (.w4 136167697049262362 116323908669217870 19774087525377746 60035201153565526) (.seq (.w4 110277152998230462 86065198332447710 127579776900474382 126737756848859030) (.w4 109010520141401562 342776446092870195 124767432120536594 123894468372538270))))) (.seq (.seq (.seq (.w4 120831253465072286 188940093175171426 17952694976579526 16821280393071850) (.w4 84938091533766634 57635319448012498 302523991044589146 64953441434019534)) (.seq (.w4 133352835687975438 112803723418209422 126744989614542370 320814933744489678) (.w4 60027216751043062 128708352577840474 493962282573791 7671037084111054))) (.seq (.seq (.w4 140529773099945390 57635169285644694 96478243441935966 279020761634900794) (.w4 128567636512415506 133352835687976514 138419539708152894 356560095461575054)) (.seq (.w4 87751638731260214 122090688142182058 112811389912819402 187395794824662298) (.seq (.w4 127582182082160142 257312074043957750 53131788441419778 136873274261051530) (.w4 30056213469011022 349426661488921998 0 0))))))))
def a22 : List (Nat × Nat) := [(1580,631425893006219154051296272523),(1376,234138197365064530024230038356509828816913),(304,280425904247648437935814836647945014747146),(2501,175604478502222523450879691711855657566213),(650,5172640921854988652770512331808907),(1227,234133045957489276217949249814537185738764),(2435,113263456616620),(2396,2832499567279674651644343785649296533648285713),(2482,1165238977184148709402349404416632331861679165667472893339360175967387177979936877091876838871961570646401034)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124774076641512637 110418826833628222 40746945412015630 119556829549891114) (.w4 305896532444909074 70606355276702 209913874698409226 209946056645083902)) (.seq (.w4 51729258325154961 5841514347826258 305755842036835698 110418826833628222) (.w4 127579776697050638 187401756241110934 134202005512626678 82269602642994678))) (.seq (.seq (.w4 124774080686262062 60309456256700110 338687379272279415 279865010471373274) (.w4 138278647595607426 320821372144526710 70863517208650230 326443089180041394)) (.seq (.w4 62708681026507746 67766876677670910 57352268193794418 113085468937095826) (.w4 60309314571413398 336434944065079874 20340254370106394 320814933954071742)))) (.seq (.seq (.seq (.w4 148415615403270646 109002960960293686 82828236310777550 305902721435110798) (.w4 162166548319373890 190488196969857130 12174615505867006 231724276756422915)) (.seq (.w4 26960302257803414 285178409983475738 82833085117040246 337843843630304654) (.w4 337280691582084470 305756086890728994 110419441227729982 126737937337230862))) (.seq (.seq (.w4 112810432202744734 96478509915219315 114746626150833938 125477931579155918) (.w4 305898649988042258 153618878351379590 8233145216735190 111253214519951582)) (.seq (.w4 87754589406301270 285067285441351350 340796727929014710 122091521401094570) (.seq (.w4 100559896892082642 279015483105814278 10907333906210578 106893487636942538) (.w4 86065198358400066 112945276995964434 337287778338145022 118018651222124046)))))) (.seq (.seq (.seq (.seq (.w4 7573971114336758 179794836559170497 119566909766704890 133218325722628310) (.w4 125477931390412122 223114397663044510 5277658191692298 123215806368649794)) (.seq (.w4 78742764400085230 109011383304260842 110419441019720334 187395833373330926) (.w4 60027216751037914 29908587053000026 305902721431965122 23011234513982631))) (.seq (.seq (.w4 493244803519638 146156472233164806 142359880165822238 99012604804535462) (.w4 106049118515039354 57072777550563702 328700927517722214 353893621013619102)) (.seq (.w4 305754008157357738 356561877853998798 10909781848951874 125469985746652690) (.w4 342768968553793334 305896824444357450 96058761726108574 105772745914911226)))) (.seq (.seq (.seq (.w4 72271674697650302 114780915892684470 64953166321755262 336436331144481874) (.w4 342770377092566158 305753046039203310 55524824004628010 124774664901168658)) (.seq (.w4 46770062760813470 137856843262264686 116326215120522810 38917285243322806) (.w4 111816267643028250 133915136898565718 85086079097835242 122090683933460182))) (.seq (.seq (.w4 123922066553513026 57353758565665534 138278647755508174 328700944690907846) (.w4 82405250757496090 55524824070950362 337281279986961962 320816823572965270)) (.seq (.w4 775487565832694 222158834810294342 190773576270810934 29913083894499782) (.seq (.w4 110417890735361422 88737599999770934 123922560498601070 55524824052075262) (.w4 105910451384814586 101545548936840798 138417946286819622 133216547583362662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 287460419636236122 127582340943252166 187395833695241734 337281280047785086) (.w4 342775943552240922 74671099973838170 308992881833871398 179935900454423742)) (.seq (.w4 74382994624940974 88315473383327334 111818148648520390 82411830588808954) (.w4 336437031384714714 342770377118518414 54258195265686810 337281279988141602))) (.seq (.seq (.w4 119567377832021522 259987357619135390 82967723816192834 260050509539772498) (.w4 248894271786652649 122099016169495742 57071695170575582 59464266798145950)) (.seq (.w4 106893487797505002 10917422547012674 110975110903696430 54258195468061246) (.w4 320820440149462566 203017239599286975 122090009609699330 114771449988453354)))) (.seq (.seq (.seq (.w4 336436331123641022 305753046322187330 356562315891641898 305896532275822902) (.w4 135180145435583390 106891937085460822 311244641779419534 72411681980745802)) (.seq (.w4 122095245140363574 135181860398891034 86908184557328434 57352796449998650) (.w4 279015483106331086 109705050504240914 133211681313203326 138277952024284222))) (.seq (.seq (.w4 118009236653811214 127439451534467570 187395833695249778 254498595587170806) (.w4 4011630705449398 194439532484431246 342776420108275162 54258195174851666)) (.seq (.w4 305752221469976470 320820439927292250 68753284872307483 289850770842520482) (.seq (.w4 57353140055509954 138283105760119442 92678172360904542 103656386856585938) (.w4 101403570266645490 133359458333559442 83107327347461086 128109205454916170)))))) (.seq (.seq (.seq (.seq (.w4 231587537892612558 122090228580948150 113085958501239442 55524823990340674) (.w4 114771793553195034 356560082576942898 305896532583720462 170650875825071006)) (.seq (.w4 52992614318806238 2469101540279238 8514620193439766 107880758767452394) (.w4 105908162011661954 134056265200371342 261422846082223174 279865010635869290))) (.seq (.seq (.w4 114771449682396242 60308550024767282 54258195454954498 125471338800942630) (.w4 110271887597702426 113087672266728350 86065194037487510 305898650002597390)) (.seq (.w4 259873449550062963 203015220998344187 223005028489595870 42155449887561862) (.seq (.w4 70903498867718 111258522930979966 90145533348615422 256636568906304622) (.w4 60035321580691418 133352045184616894 86065198332447806 64952814124076114))))) (.seq (.seq (.seq (.w4 328658245124033342 111817302459482114 115199159982030950 337139743698256826) (.w4 336436331305045478 110981970063854734 54961891232517686 10916490791028286)) (.seq (.w4 94930492091433915 173322007478342022 350510071293217882 181623865577380262) (.w4 110271891677712418 26951562008924814 305896592405373426 60027216751038230))) (.seq (.seq (.w4 211425180344853850 305902261870854718 54968449698434110 128145660129781654) (.w4 87329897690015066 57211569337600062 138417134502880974 110981777006725518)) (.seq (.w4 58346424301291131 33576596298077226 128004359985889590 305753896457667586) (.seq (.w4 342769522604575806 356568719754597582 184120844667658742 243687508701544462) (.w4 208503433078837194 240174294270545322 111959989932854154 96831078))))))))
def a23 : List (Nat × Nat) := [(1491,212359294871181236561981050344880747044893),(2112,70763928038175086578366913490699281916293427224219573356941516817),(2418,77078355985291742681718923),(2422,42041277722017032940639863382854819871),(1847,631415616362043231699851157643),(960,9330883985463234676782085461647499),(2396,7564065884714860150848),(894,76774169107920490953506880),(2335,384643301465558760697871444187525637578908536223948842),(238,5152274319029559011828244463493184),(738,308542133272213825907683975579606677563095795211270607330647099927095861335040036478677505328288681418781)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 302523063189446617 59464266798147386 113085937124581874 342768779390822294) (.w4 80715713493011538 121952124202190646 53409985607868918 353324963010518270)) (.seq (.w4 337140374963159894 336438066471833046 269586256298970178 356560091166213634) (.w4 167170287079990642 288022252899471857 109001642475981930 98028095249911178))) (.seq (.seq (.w4 349523298291878322 148270249015051946 26958661656448186 54121791438130222) (.w4 117872815609152810 320820435625771962 342768779390815298 337281232866321754)) (.seq (.w4 228734628657833878 37930340222705102 166985044966048746 39902997226657722) (.w4 167266507102785111 129130556325435350 107875901414510178 58620902843417362)))) (.seq (.seq (.seq (.w4 97323364199371814 101124174012551026 125188210181214842 59042002842886642) (.w4 88314524231732102 36103385692577530 128003689911619122 106899324383462962)) (.seq (.w4 356560104043259226 342774693536009282 115161420993077750 281730602711454746) (.w4 60031176781530753 227229271382100414 256353667989834798 106891799700901202))) (.seq (.seq (.w4 125895402396125582 111825269941806450 59042067215359762 279014765809829690) (.w4 342770372818830266 241579895273720267 208784091907692542 128149263792279350)) (.seq (.w4 27658208784487274 111116342422479254 166425166045056882 48354200075836374) (.seq (.w4 20196746561782790 121949035925539510 54537196274785774 169381447981145346) (.w4 103796833354321174 88315473383327334 33574431775067242 133352835687976442)))))) (.seq (.seq (.seq (.seq (.w4 356561878053227582 86065198358400066 305898650002597390 57640712780227954) (.w4 301814294794930870 138419389339472634 100700436815612302 305762928829174523)) (.seq (.w4 342769522393948662 178106235926126515 228102962244159158 228068817192818553) (.w4 128145630065926066 10912371701130994 305755782134435318 110418826836779510))) (.seq (.seq (.w4 55805800745870862 285531472722068482 29912100109225397 128149263624506422) (.w4 112100701593213394 189085748458753438 103374350322698754 285346999302948454)) (.seq (.w4 87751656075110094 138418685189097114 90564906719971726 113085645259869570) (.seq (.w4 340377062384543638 122697240898512398 45669776730040117 308989265309926650) (.w4 20199572749360234 340384011672030594 110277157522574126 110412010934307806))))) (.seq (.seq (.seq (.w4 342768968343817354 356559528459699762 70902508126518 290131700520518110) (.w4 106894037388168778 199781332830356030 35115594671788038 19355336691619406)) (.seq (.w4 128149263616907526 99012609099505718 20199065941250966 108723444282232958) (.w4 301678741523472130 305754008131544906 113085834023866062 86065198332454806))) (.seq (.seq (.w4 342768968343817354 101693102516537638 353147526141644258 174306800383492526) (.w4 94929186193478886 73781137448706 20907327422143606 127722373856824518)) (.seq (.w4 305752526426148322 106893487636947446 138418689304634714 342768968343817354) (.seq (.w4 356559528459699762 118300246450408863 119144671382767415 336442301085322654) (.w4 122698786825381390 29349150155804029 7817696278318134 10913802006626306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 96483465168916246 57634894225678082 133351997983360602 105802480004566878) (.w4 29379850517155217 5851311175568953 17497339232977206 128287093524989422)) (.seq (.w4 128149263624478119 112100701592427942 189085748458753282 57635156216318466) (.w4 349530260429801050 59464266798145950 138418582064008342 118151885337725326))) (.seq (.seq (.w4 29354471637058110 110975252684540862 340664425778187330 92264305021881134) (.w4 305762460676466190 82686295990115451 117172521286962438 342636219567383602)) (.seq (.w4 71004423030509678 57633872020441978 349530260429801050 59464266798145950) (.w4 11473625132239042 117031049246212414 105765118326410526 305754957357196754)))) (.seq (.seq (.seq (.w4 110412010723680758 112952101604626270 55812874611657810 122656069360748094) (.w4 260023245114344259 118300564196101526 110277157522572098 110981970063861082)) (.seq (.w4 122663602434934322 149819512427545411 111960299190950358 14426127320548702) (.w4 75134186492402 348539033560615346 128143224810049334 60035171257099982))) (.seq (.seq (.w4 110271097094343102 86065198332453790 56228279501261906 14989158862752270) (.w4 113085645259869486 55806071616768574 305903198164821910 193728615863001586)) (.seq (.w4 122653616711083694 110277157522579378 285522204164695386 168257287339049469) (.seq (.w4 774654416880382 208507848224217694 29489638563188530 100708069000151614) (.w4 356561878039202950 92256810303825266 261705162795719898 342769522604575806)))))) (.seq (.seq (.seq (.seq (.w4 112845616574827798 57353900283073009 279297043980429070 260436566980762846) (.w4 138425110299615730 259874587702528398 336436331264019926 305898650008489026)) (.seq (.w4 86907213965207311 279296442650004162 261112471386263390 302940942097647086) (.w4 351777073760774034 261705162895330842 285493925895672526 336442756394066418))) (.seq (.seq (.w4 305898650008489026 211290867839608178 356277568126779394 285067577380768786) (.w4 100559879863472330 305755782134435318 110411924845830646 337287658043019102)) (.seq (.w4 33574431605591146 57353462197323366 133216745329330638 278843926235254618) (.seq (.w4 111115642402576578 107315012928479054 57353178749930558 96484247847242190) (.w4 279014770105061214 97041567103913674 71474778410702 36283628270196362))))) (.seq (.seq (.seq (.w4 305902261925383341 128141721691262647 10913604391731202 194714083050488942) (.w4 36244844713804626 285064399092780726 351494821483842946 133358101126784458)) (.seq (.w4 57634962941611870 88314524240775634 56228846527389434 106899324705375234) (.w4 10910520739302466 279859908259421302 181062288947521038 7920198077850098))) (.seq (.seq (.w4 128287892351682010 200027114331898166 9929846276949450 254952782861631490) (.w4 29917528976461370 121672852344341054 111256276752865674 327289811670993662)) (.seq (.w4 72553592018768890 319266890093628230 10914978746797538 110277157522579834) (.seq (.w4 110412010720535454 111819381522893198 59041646515915462 85922931786320834) (.w4 133216547583362662 116363098 0 0))))))))
def a24 : List (Nat × Nat) := [(238,76774353611413667588571200),(1214,77078356039336038527099019),(1620,631425892674240827613189906571),(461,347122412192137370531586881232612310335516),(1547,26255072411874566812010718757329780743),(751,18853721000339060678861),(2492,14433878724257712758892807992923565658313014370333),(1195,212356801818205316445224418444674880192517),(2028,66196252689785662309892160),(1810,507615869482311074479640379456),(257,263420966590018805636146606312170580838566776256659488),(1150,15895380352060709423592624243022212540731268259869),(864,45198863519135264737360175524878229536),(887,859440459219171117233062769251570167415813257094376859437782784008221)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 56226329668822541 119806600151761922 64954162770421194 305898650008495450) (.w4 55810190437057466 113753058496423282 350789295707198850 301540950134563314)) (.seq (.w4 111819304213482462 110277157557051154 53416428010570038 10911499826308794) (.w4 81419645773713359 310118584075881850 122233981229533630 7811547028195030))) (.seq (.seq (.w4 218921073904386050 109001822552916462 301534022354538446 96484247825092270) (.w4 110271891701573382 336435592414825614 279859457259410638 57634696626897850)) (.seq (.w4 133216745329330642 254806938825985882 26962110633805362 10909137480393202) (.w4 217936126147592359 336433299012124838 279859908230976718 55805199500117646)))) (.seq (.seq (.seq (.w4 109711806729758066 88314524202764086 138278647761542906 98590185140102670) (.w4 305755545698897962 305896541192391822 326160737920781363 159670591344283446)) (.seq (.w4 211317340929330226 117023837909222214 118293464681359110 336442301309585210) (.w4 279859907977350210 279014765809830790 342770372818837426 337279094035383870))) (.seq (.seq (.w4 118960349588957078 218782028535633310 19640097444663070 258892805320671234) (.w4 20206096801014262 194713945681011186 19217116224883766 348822011806416898)) (.seq (.w4 38491890220994106 20196287213276770 100567662135807278 65094741345635574) (.seq (.w4 55804130209630006 336436331305181682 111826227490269078 105905984597723846) (.w4 285494509983696478 254850867561041610 23016237985502745 211116990202518)))))) (.seq (.seq (.seq (.seq (.w4 136026937885524254 128144822512456454 166706984738032730 127025571284846118) (.w4 124633433393793862 70985088313230 169385515315957130 85928012921244950)) (.seq (.w4 88455261684173762 279015483106331086 33569337949888274 320814469936914930) (.w4 110419441019725146 305898650008489818 57640721370162546 302239067054083758))) (.seq (.seq (.w4 133351589947050814 288696997565106574 279861793755172582 125187969504715150) (.w4 60308640256959710 305758105581692127 54968256424780278 349947502566025110)) (.seq (.w4 128010879709685618 342776420293611002 332116169497314866 80756112004816657) (.seq (.w4 179794836559170497 133218446137171706 193728641626115930 336436331305181682) (.w4 121815256434642099 124345060954278334 86070309315880418 54968256641304242))))) (.seq (.seq (.seq (.w4 308815698370439062 122374349377179498 350367951058706178 115058808869428486) (.w4 92678099362850610 133358105612854494 60310237963422782 55812681571435450)) (.seq (.w4 118405547460076914 332073692329747938 336442301076801050 33576184181106582) (.w4 265226254492935391 128152231518575987 108299595489156466 26952880498083702))) (.seq (.seq (.w4 278171526290670162 110974329302617274 132085455304853810 279296812088755866) (.w4 334610785473470226 60316147977620758 187402258665507842 110271891892806130)) (.seq (.w4 110419441227735966 287426855735594846 170934220240390838 122098762813051643) (.seq (.w4 96202772887964690 88315473383327334 66921541252226810 133352835687976262) (.w4 86065198358400066 100559879720340586 342771369243386722 127439481599239514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356560155757446714 308012030497629086 352339804744647242 305902261860116270) (.w4 342776420307504190 258473469737405546 288444160403243594 294637232610420510)) (.seq (.w4 124773509484579526 127582134642873082 305753879279371834 356568217228878326) (.w4 336443426386414658 90149689631020238 295768539941111398 60033195393485350))) (.seq (.seq (.w4 320532402237539994 110411925006388774 118014103048227214 342767838804774418) (.w4 91453518469074246 72553678087201557 124772409958534250 110418826836779506)) (.seq (.w4 320814972433929422 342775488052269254 14990387311976291 28361990780428110) (.w4 127581335923525486 305755842111800842 86064343863200830 126737709768582490)))) (.seq (.seq (.seq (.w4 305894616855683998 98454580162176526 114776762600983154 305756082843355670) (.w4 110419441019718718 151085295254047118 91411805761242802 305894617013751314)) (.seq (.w4 315889017722480142 307724629356121278 288444242056650614 91981730478886442) (.w4 126738718996498098 110277157522574618 110419441019724702 187402233183668622))) (.seq (.seq (.w4 204707419640399394 637491275171026 128567615048194018 255934637051317842) (.w4 212920900714602 5989403025412598 128145402425314386 86064339246192882)) (.seq (.w4 27374075306124814 128003518345317670 118010065584064054 305894616889501590) (.seq (.w4 263390576796801267 352727250447434318 59466152561545410 110973487520222410) (.w4 86064425238209010 342768826616849754 127158028097751574 55105583718139426)))))) (.seq (.seq (.seq (.seq (.w4 305898650021334298 3737989603168411 255368179237324110 263390576921873006) (.w4 88316512819283550 279015483278952090 119983272486313854 128003419360925938)) (.seq (.w4 133217367950036510 138278033414884414 55249731618015630 55944833385693774) (.w4 55139630144228634 225391089755822237 119137906930948262 128145630065924330))) (.seq (.seq (.w4 107878589906095698 87330345410564594 57212540000208990 228073808251520614) (.w4 110418350048085674 20762140424474462 100702889241936650 90568493052397086)) (.seq (.w4 118019265337691218 305755558872159438 110172729454436854 110130548804619437) (.seq (.w4 305757409774079554 110418826836779510 118010091286898190 110973191222405014) (.w4 224409861639408699 127019240489550130 110277157341170746 55943785180374362))))) (.seq (.seq (.seq (.w4 305753029155163418 258468117905511630 285067818049670614 170928623901282506) (.w4 138418689323508214 20760465620404622 111825265489284378 57633683221842630)) (.seq (.w4 88314524231731666 342770372818837242 122377222817221295 161638837235944646) (.w4 119840645037228338 57353195916561946 279865010457610702 110271887597830922))) (.seq (.seq (.w4 342768779390684226 305752827011081562 187402847154669110 148272051797722654) (.w4 90567646925365634 86064339521053170 356562028130403874 342767834455413966)) (.seq (.w4 336433801344912466 283377043887000079 87611846173593154 305755580118011418) (.seq (.w4 86064425238209014 118010091286898010 27376269895608214 126983228497528350) (.w4 92684438707046842 86070309266196146 25536014 0))))))))
def a25 : List (Nat × Nat) := [(1011,1550033836144069494582444337962488891965693981),(2424,631425892231509956046762369150),(1884,20097364839476208537582893210599306677092593377285),(1331,923347886317731904),(1214,9408979002110808383627),(392,923347886317731937),(838,923347886317731952),(916,20097387140224231799465820179848856966090736246789),(912,2453294331133178936527362673505510124494757905),(391,1144027018717135004),(194,5172522064799920327350038790144029)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 55944837421409625 55104445772139802 238621715221218059 324615829419265030) (.w4 117024967768084922 59463420846089934 138418689302006762 56368969730689422)) (.seq (.w4 117446248013433274 342767838773845862 55946761854584350 305893766643518746) (.seq (.w4 26708325281895630 97463423232838241 352064591836415670 26673213650048446) (.w4 106893509237083706 305752827062455438 91833884821490974 117876277343750678)))) (.seq (.seq (.w4 336434647712335394 356562028130405666 305893766420174030 281971584715885815) (.w4 282005544839743886 116743724579103105 91833983815846702 27377038630390202)) (.seq (.w4 55243065561646622 86071855713817806 342033001211569678 66227809494960554) (.seq (.w4 60034509721241534 81559343799929230 74663756649629355 20055549686876235) (.w4 280001040640970126 99434074306712814 300125079863891198 256220120250784074))))) (.seq (.seq (.seq (.w4 57071068111898342 305755090495538782 138277951816273610 127299027544378462) (.w4 89159790961821202 57212836388080282 138417946225485518 54258190909770942)) (.seq (.w4 187395795040538154 305902721631593998 230459400362829519 164173361895377326) (.seq (.w4 138419389604503298 336434785151289742 127300887355263506 127580189022684690) (.w4 349566527365392278 246508765402831177 66079418379082866 94930324314588758)))) (.seq (.seq (.w4 64530906572852938 105626222066764046 100986180987325306 133915952948518658) (.seq (.w4 54258186677593806 125471364367975954 113092362395656694 342768779390822294) (.w4 336434935240395858 201470994494756046 66084069835476210 150386529758676574))) (.seq (.w4 5565644212080258 34270701737542590 4011020565807118 11475630779727978) (.seq (.w4 110271891892669642 342770377092572506 54961895551470674 187402847096742390) (.w4 181061456737113115 55804091436830034 336442301350350330 349562455770736534)))))) (.seq (.seq (.seq (.seq (.w4 127448565651016893 265080715358440922 125477686567309930 108026903911145974) (.w4 187400450509178666 349524372289817566 85641515898086926 188661684841289094)) (.seq (.w4 165863036628838270 125891386339559318 64538805221132866 356561689074672118) (.seq (.w4 336438684717884942 10344345129101007 26390398633577706 123921761674662826) (.w4 20340293184327018 29774214488462066 26814140206874950 135463592920680066)))) (.seq (.seq (.w4 124767157253246082 86488574846115010 81560318849126306 40747387795474974) (.w4 125471364307551750 320814470097740274 86071855534246878 111826201792153246)) (.seq (.w4 59041646334517010 88314524223081350 138278647821180666 226379949178988046) (.seq (.w4 21327104753076190 128709305761992090 161500178635099718 203014512016295022) (.w4 70375186956566 255931232099303534 26814153091776838 181481629171648130))))) (.seq (.seq (.seq (.w4 138982506862283894 166288397092195530 157982127874184090 127862789238098614) (.w4 54959705075813942 86909292564514354 57352796449999750 279865010471373262)) (.seq (.w4 133217368124499662 356561877853998142 342768779390684226 106935574071805598) (.seq (.w4 354872272073198469 133218437547237114 341362426685755226 187395795038834138) (.w4 305902721631593998 143202797548244827 317019428221682242 11479827060820278)))) (.seq (.seq (.w4 114774795580018538 96903131720386970 94929186174077350 113085937124581122) (.seq (.w4 59604952819895362 27102384062925962 125478296450048498 55524824267433486) (.w4 356561688904666662 90708698125509110 192327228138165454 114776629403259322))) (.seq (.w4 59190836365168014 19634621288483230 776794311557638 111819029263354354) (.seq (.w4 90708126656177054 110411924845825106 119558315356655454 138278471427237350) (.w4 284795378 0 0 0)))))))
def a26 : List (Nat × Nat) := [(2003,77078356066363683739639947),(1331,112713365029020),(426,42041277729446790014323353664760193163),(530,9087153386073670065569637894266944),(672,80257333168845754872718915348034986123),(759,9371869337330769469504),(982,77078355976281793238007872),(2172,1563325061011013924035659938888759909337367252692114079803)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 38).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x28065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f690a120283fc47b58ef41b902c745478a8e15182a1053f8a7814ee29b05358a6714c4297052c8a31136025c045688ab1154214441587f20e361c4c35f86940b6616102bf053e0a780b440c8813a else (if page < 2 then 0x28865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a029404 else 0x2908520ca411481290051fca3f147d28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a229444)) else (if page < 5 then (if page < 4 then 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca431485 else 0x2a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5) else (if page < 6 then 0x2a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca831505 else 0x2b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa31545))) else (if page < 10 then (if page < 8 then 0x2b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac31585 else (if page < 9 then 0x2c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c5 else 0x2c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb031605)) else (if page < 12 then (if page < 11 then 0x2d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b231645 else 0x2d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b439686) else (if page < 13 then 0x2e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c6 else 0x2e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b841707)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba41747 else (if page < 16 then 0x2f8e5f18be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc41787 else 0x300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c8)) else (if page < 19 then (if page < 18 then 0x3090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808 else 0x3110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc251849) else (if page < 20 then 0x31926320c6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc451889 else 0x32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca))) else (if page < 24 then (if page < 22 then 0x32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a else (if page < 23 then 0x33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca8994f329c6534ca6194b else 0x3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a933506698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c)) else (if page < 26 then (if page < 25 then 0x3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd else 0x349a6930d259a4a34926920d239a463488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d) else (if page < 27 then 0x351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e else 0x359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf else (if page < 30 then 0x369e6d38da69b4c36966d28da49b48368e6d18da29b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f else 0x37206e3cdc71b8d37186e2cdc51b89370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50)) else (if page < 33 then (if page < 32 then 0x37a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b91 else 0x3820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd1) else (if page < 34 then 0x38a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c11 else 0x3928724ce491c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c51))) else (if page < 38 then (if page < 36 then 0x39a8734ce691cd139a0733ce671ccd3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c95 else (if page < 37 then 0x3a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd5 else 0x3aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d15)) else (if page < 40 then (if page < 39 then 0x3b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d56 else 0x3baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d96) else (if page < 41 then 0x3c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd6 else 0x3cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e17)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf309e603cbe7978f2e9e5c3cb67968f2c9e58 else (if page < 44 then 0x3db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e99 else 0x3e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed9)) else (if page < 47 then (if page < 46 then 0x3eb27d60fab9f563eaa7d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f19 else 0x3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a) else (if page < 48 then 0x3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d else 0x4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd))) else (if page < 52 then (if page < 50 then 0x40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c809501220234044808500f201d else (if page < 51 then 0x4140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208c41168229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68185030205f else 0x41c4838507020df41bc837506e20db41b4836506ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82ad05520a94150829d05320a54148828d05120a1)) else (if page < 54 then (if page < 53 then 0x42448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e3 else 0x42c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c84950922123) else (if page < 55 then 0x434686890d0a1a0433e86790cea19c433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a164 else 0x43cc87950f221e343c487850f021df43bc87750ee21db43b287610eba1d643aa874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e7 else (if page < 58 then 0x44d289a1133a26644ca8991131a26244c2898112fa25e44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a242448288fd11ea23c447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227 else 0x45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287450c8a15142228345048a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a)) else (if page < 61 then (if page < 60 then 0x45d88bad17522e945ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac915822af455c8ab515622ab else 0x465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bbd17722ed) else (if page < 62 then 0x46e88dcd1b9237146e08db91b6a36c46d28da11b3a36646ca8d911b1a36246c28d811afa35d46b88d6d1ad235946ae8d591aaa35446a68d491a8a350469e8d391a6a34b46948d251a42347468c8d151a2234346848d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e else 0x47708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239c47368e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fa8df11bda37946f08ddd1bb2375))) else (if page < 66 then (if page < 64 then 0x47f28fe11fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b9 else (if page < 65 then 0x487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023fe47fa8ff11fda3fa else 0x48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b)) else (if page < 68 then (if page < 67 then 0x497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495a92b1255a4aa495292a1253a4a6494a9291251a4a14940927d24f249d4938926d24d2499492e925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b else 0x49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf) else (if page < 69 then 0x4a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e949529225234a449485290251f4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff else 0x4b0095fd2bf257c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a540)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4b8c97152e225c34b8497012dfa5be4b7a96ed2dd25b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a52d425a74b4c96952d225a34b4496852d0259f4b3c96752cda59a4b3296612cba5964b2a96512c9a5924b2296412c7258d4b18962d2c525894b10961d2c325854b08960d2c12581 else (if page < 72 then 0x4c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dc4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c7 else 0x4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d3052609)) else (if page < 75 then (if page < 74 then 0x4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a66f4cdc99b5336266b4cd499a1333a6664cca9991331a6624cc2998132fa65e4cba997132da65a4cb2996132ba6564caa9951329a6524ca29941327a64e4c9a9931325a64a else 0x4d989b2d36526c94d909b1d36326c54d889b0d36126c14d809afd35f26bd4d789aed35d26b94d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c) else (if page < 76 then 0x4e189c2d38527094e109c1d38327054e089c0d38127014e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ed4dd89bad37526e94dd09b9d37326e54dc89b8d37126e14dc09b7d36f26dd4db89b6d36d26d94db09b5d36b26d54da89b4d36926d14da09b3d36726cd else 0x4e989d2d3a527494e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927314e609cbd397272d4e589cad39527294e509c9d39327254e489c8d39127214e409c7d38f271d4e389c6d38d27194e309c5d38b27154e289c4d38927114e209c3d387270d))) else (if page < 80 then (if page < 78 then 0x4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d else (if page < 79 then 0x4f9e9f353e627cb4f949f253e427c74f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa4f529ea13d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e713cda79a4f329e5d3cb27954f289e4d3c927914f209e3d3c7278d else 0x5030a05d40b28155028a04d40928115020a03d406a80b5014a02540428055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fdc9fb53f627eb4fd49fa53f427e74fcc9f953f1a7e24fc29f813efa7dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e8a7d0)) else (if page < 82 then (if page < 81 then 0x50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541da83a5072a0e141ba8365068a0cd418a830505ea0b9416282b5054a0a54142827504aa091411a8225042a08140fa81d5038a06d40d2819 else 0x5140a27d44f289d5138a26d44d28995130a25d44aa8945126a249448a890511ea239446a88c5116a229444a888510ea219442a8845106a209440a87f50fca1f543e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f) else (if page < 83 then 0x51caa391471a8e151c0a37d46f28dd51b8a36d46d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5198a32d46528c95190a319462a8c45186a309460a8c0517ea2f945ea8bc5174a2e545ba8b65168a2cd45928b15160a2bd45728ad5158a2ad45528a95150a29d45328a55148a28d45128a1 else 0x524ea499492a9245246a489490a920523ea47948ea91c5236a46948ca918522ea45948aa9145226a449488a910521ea439486a90c5216a429484a908520ea419482a9045206a409480a90051fea3f947ea8fc51f6a3e947ca8f851eea3d947aa8f351e4a3c547828ef51dca3b547628eb51d4a3a5473a8e6))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x52d2a5a14b3a96652caa5914b1a96252c2a5814afa95e52baa5714ada95a52b2a5614aba95652a8a54d4a9295152a0a53d4a7294d5298a52d4a529495290a5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928 else (if page < 86 then 0x535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d2a9a35344a6854d0299f533ca6754ce299b5334a6654cc2997532ca6554ca29935324a6454c8298f5318a62d4c529895310a61d4c329845306a6094c0a98052fea5f94bea97c52f4a5e54bc297752eca5d54ba297352e4a5c54b8296f52dca5b54b6296a else 0x53dea7b94f6a9ec53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794eea9dc53b6a7694eca9d853aea7594eaa9d453a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0)) else (if page < 89 then (if page < 88 then 0x546ca8d551a2a335464a8c55182a2f545ca8b55162a2b5454a8a55142a27544ca8955122a235444a8855102a1f543ca87550e2a1b5434a86550c2a165428a8455082a0f541ca831505aa0a5412a821503aa06540aa811501aa025402a8014ffa9fd53f8a7e94fca9f853eea7d94faa9f453e6a7c94f8a9f0 else 0x54f0a9dd53b2a7554e8a9cd5392a7154e0a9bd5372a6d54d8a9ad5352a6954d0a99d5332a6554c8a98d5312a6154bea97952eaa5c54b6a96952caa5854aea95952aaa5454a6a949528aa50549ea939526aa4c5496a929524aa48548ea919522aa445486a909520aa40547ea8f951eaa3c5476a8e951caa38) else (if page < 90 then 0x5574aae555c2ab7556caad555a2ab35564aac55582aaf555caab55562aab5552aaa15532aa55548aa8d5512aa15540aa7d54f2a9d5538aa6d54d2a995530aa5d54b2a955528aa4d5492a915520aa3d5472a8d5518aa2d5452a895510aa1d5432a855508aa0d5412a815500a9fd53f2a7d54f8a9ed53d2a79 else 0x55faabf157daafa55f2abe157baaf655eaabd1579aaf255e2abc1577aaee55daabb1575aaea55d2aba1573aae655caab91571aae255c2ab8156faade55baab7156daada55b2ab6156baad655aaab51569aad255a2ab415662acb5594ab255642ac7558cab155622ac35584ab055602abf557caaf555e2abb))) else (if page < 94 then (if page < 92 then 0x567eacf959e2b3b5674ace559c2b37566cacd559a2b335664acc55982b2f565cacb55962b2b5654aca55942b27564cac955922b235644ac855902b1f563cac7558e2b1a5632ac6158bab16562aac51589ab125622ac41587ab0e561aac31585ab0a5612ac21583ab06560aac11581ab025602ac0157faafe else (if page < 93 then 0x56feadf95beab7c56f6ade95bcab7856eeadd95baab7456e6adc95b8ab7056deadb95b6ab6c56d6ada95b4ab6856cead995b2ab6456c6ad895b0ab6056bead795aeab5c56b6ad695acab5856aead595aaab5456a6ad495a8ab50569ead395a6ab4c5696ad295a4ab48568ead195a2ab445686ad095a0ab40 else 0x5786af095e0abc0577eaef55de2bbb5774aee55dc2bb7576caed55da2bb35764aec55d82baf575aaeb15d5abaa5752ae9d5d32ba55748ae8d5d12ba15740ae795ceab9c5736ae695ccab98572eae595caab945726ae495c8ab90571eae395c6ab8c5716ae295c4ab88570eae195c2ab845706ae095c0ab80)) else (if page < 96 then (if page < 95 then 0x5808b00d6012c015800affd5ff2bfd57f8afed5fd2bf957f0afdd5fb2bf557e8afcd5f92bf157e0afbd5f72bed57d8afad5f52be957d0af9d5f32be557c8af8d5f12be157c0af7d5ef2bdd57b8af6d5ed2bd957b0af5d5eb2bd557a8af4d5e92bd157a0af3d5e72bcd5798af2d5e52bc95790af1d5e32bc5 else 0x5888b10d6212c415880b0fd61f2c3d5878b0ed61d2c395870b0dd61b2c355868b0cd6192c315860b0bd6172c2d5858b0ad6152c295850b09d6132c255848b08d6112c215840b07d60f2c1d5838b06d60d2c195830b05d60b2c155828b04d6092c115820b03d6072c0d5818b02d6052c095810b01d6032c05) else (if page < 97 then 0x5908b20d6412c815900b1fd63f2c7d58f8b1ed63d2c7958f0b1dd63b2c7558e8b1cd6392c7158e0b1bd6372c6d58d8b1ad6352c6958d0b19d6332c6558c8b18d6312c6158c0b17d62f2c5d58b8b16d62d2c5958b0b15d62b2c5558a8b14d6292c5158a0b13d6272c4d5898b12d6252c495890b11d6232c45 else 0x598eb319662acc45986b309660acc0597eb2f565e2cbb5974b2e565c2cb7596cb2d565a2cb35964b2c1657acad5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9d5938b26d64d2c995930b25d64b2c955928b24d6492c915920b23d6472c8d5918b22d6452c895910b21d6432c85)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x5a18b42d6852d095a10b41d6832d045a06b409680ad0059feb3f567e2cfb59f4b3e567c2cf759ecb3d567a2cf359e4b3c56782cee59d8b3ad6752ce959d0b39d6732ce559c8b38d6712ce159c0b37966eacdc59b6b36966cacd859aeb35966aacd459a6b349668acd0599eb339666accc5996b329664acc8 else (if page < 100 then 0x5a9ab5316a5ad4a5a92b5216a3ad455a88b50d6a12d415a80b4fd69f2d3d5a78b4ed69d2d395a70b4dd69b2d355a68b4cd6992d315a60b4bd6972d2d5a58b4ad6952d295a50b49d6932d255a48b48d6912d215a40b47d68f2d1d5a38b46d68d2d195a30b45d68b2d155a28b44d6892d115a20b43d6872d0d else 0x5b32b65d6cb2d955b26b6496c8ad905b1eb6396c6ad8c5b16b6296c42d875b0cb6156c12d815b00b5f96bead785aecb5d56ba2d725ae2b5c16b7ad6e5adab5b16b5ad6a5ad2b5a16b3ad665acab5916b1ad625ac2b5816afad5e5abab5716adad5a5ab2b5616abad565aaab5516a9ad525aa2b5416a7ad4e)) else (if page < 103 then (if page < 102 then 0x5bbab7716edadda5bb0b75d6eb2dd55ba8b74d6e92dd15b9eb7396e6adcc5b96b7296e4adc85b8eb7196e2adc45b84b7056e02dbf5b7cb6f56de2dba5b72b6e16dbadb65b6ab6d16d9adb25b62b6c16d7adae5b5ab6b16d5adaa5b52b6a16d3ada65b4ab6916d1ada25b42b6816cfad9e5b3ab6716cdad9a else 0x5c44b8857102e1f5c3cb87570e2e1b5c34b86570c2e175c2cb85570a2e135c24b8457082e0f5c1cb8357062e0b5c14b8257042e075c0cb8157022e035c04b8057002dff5bfcb7f56fe2dfb5bf4b7e16fbadf65beab7d16f9adf25be2b7c16f7adee5bdab7b16f5ade95bccb7956f22de35bc4b7856f02ddf) else (if page < 104 then 0x5cc4b9857302e5f5cbcb97572e2e5b5cb4b96572c2e575cacb95572a2e535ca4b9457282e4f5c9cb9357262e4b5c94b9257242e475c8cb9157222e435c84b9057202e3f5c7cb8f571e2e3b5c74b8e571c2e375c6cb8d571a2e335c64b8c57182e2f5c5cb8b57162e2b5c54b8a57142e275c4cb8957122e23 else 0x5d46ba89750aea05d3eba7974eae9c5d36ba6974cae985d2eba5974aae945d26ba49748ae905d1eba39746ae8c5d16ba29744ae885d0eba19742ae845d06ba09740ae805cfeb9f973eae7c5cf6b9e973cae785ceeb9d973aae745ce6b9c9738ae705cdeb9b9736ae6c5cd6b9a97342e675cccb9957322e63))) else (if page < 108 then (if page < 106 then 0x5dcebb99772aee45dc6bb89770aee05dbebb7976eaedc5db6bb6976caed85daebb5576a2ed35da4bb457682ecf5d9cbb357662ecb5d94bb1d7632ec55d88bb0d7612ec15d80bafd75f2ebd5d78baed75d2eb95d70badd75b2eb55d68bacd7592eb15d60babd7572ead5d56baa9754aea85d4eba99752aea4 else (if page < 107 then 0x5e5cbcb57962f2b5e54bca57942f275e4cbc957922f235e44bc8578faf1e5e3abc7178daf1a5e32bc6178baf165e2abc51789af125e22bc3d7872f0d5e18bc2d7852f095e10bc1d7832f055e08bc0d780aeff5dfcbbf577e2efb5df4bbe577b2ef55de8bbcd7792ef15de0bbbd7772eed5dd6bba9774aee8 else 0x5ef4bddd7bb2f745ee0bdbd7b6af6b5ed4bda57b42f675eccbd957b22f635ec4bd857b02f5e5ebabd717adaf5a5eb2bd617abaf565eaabd517a9af525ea2bd417a7af4e5e9abd317a52f495e90bd1d7a32f455e88bd0d7a12f415e80bcfd79f2f3d5e78bced79d2f395e70bcd979aaf345e64bcc57982f2f)) else (if page < 110 then (if page < 109 then 0x5fe4bfc57f82fef5fdcbfb17f3afe65fcabf917f1afe15fc0bf797eeafdc5fb6bf697ec2fd75faabf517e9afd15f9abf2d7e42fc65f7cbeed7dc2fb75f6abed17d8afb05f58bead7d52fa95f50be9d7d32fa55f42be817cfaf9e5f3abe717cdaf9a5f32be617cbaf965f2abe4d7c7af8d5f0cbe0d7be2f7b else 0x721ee39da9eb6926a48cc99be135db730ae501a3cb8d26bdcda25afc385074f6dbad974b50c6f24c769d40381f6090c0b581630296050c099812b022603ec07980db01a6032c06180bb016602ac04d80930116020c031805b0096010c01d80330056008c00d80130015ffcbff57fe2ffa5ff0bfd57fa2ff3) else (if page < 111 then 0x6b78cbb1b3fb8f261a0c28db17b9317434d4d1c743a7a6c2cda89bbbb85f6cf8dcc1b9e36b96cacc581a70b6346fcacb99cf0ba6961a4dc65965b1f469c0dc518ec368e7314d97d93836986e42e36599534c26f18d9d9a5537eb6b0ce56dba83a526b0ad84dbeb395061a6e9299e839c06f32de5dbcc3877 else 0x391168d6ce3199ab2a7647ed721c3434256852d54dbf8ba0d6910cfd5a89b54074a2ce11b5039b46826d155be638d56cd0e861ab0331f74b4c715afab6c16ce6e2adb94b3fd6724e87db233a35)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12437 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12437)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 41, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7145) : wantedMask i=outRhs i := by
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
        · by_cases he105_108 : i<6912
          · by_cases he105_106 : i<6784
            · have h := outPg105 ⟨i-6720,by omega⟩
              rw [show 6720+(i-6720)=i by omega] at h
              exact h
            · by_cases he106_107 : i<6848
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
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
