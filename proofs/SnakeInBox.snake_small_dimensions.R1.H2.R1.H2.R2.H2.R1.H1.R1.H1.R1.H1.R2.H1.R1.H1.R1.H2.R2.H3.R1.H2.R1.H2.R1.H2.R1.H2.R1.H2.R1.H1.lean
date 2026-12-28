import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4c812f04b812d04b0124048c122046c119043410c042c10a04241080418105041010303fc0e803980e403700d903580d5034c0d203440d0033c0ce03100b302c80b102c00af02b80ac02ac0a70254094024c0920244090023408b022808901bc06d01b0056006c01a00640180058014 else 0x86c2180858211083c20e083420b080c202080420007e01f707d81f407bc1ee07b41ec07ac1ea07901e2075c1d6069c1a606941a4068c198064018f063818d063018b05dc16f05b816c05ac164053c14d053014a0514144050c142050414004fc13e04f413b04e813904e013704d4134) else (if page < 3 then 0xb902dd0b5c2d60b542d20b442ce0b342cc0b2c2ca0b242c80b1c2c60b142c40b002be0ac82af0ab82a80a982a50a8c2a10a7c29e0a742970a582950a4c2910a3c27009bc26e09a426809902630988261098025e0924247090423f08f023b08e823908e023508d023108c022f088421c else (if page < 4 then 0x105840c102c40a10244080fec3fa0fe03f70fd83f40fc83f10fa43e70f083c00ed43b20ec43ad0eb03ab0ea839e0e7439b0e683990e5038a0e243880e1c3860ddc3750d883610d8035f0c503050c103030c083010c002fd0bf02fb0be82f80bdc2f60bd42f30bc82f10ba82e90ba02e6 else 0x140c4ee13b44ec13ac4ea13a44e813984e4138c4d413084bf12f84bd12f04b212b84ac12a84a7128849b12684971258494124c48e1230489122047e11f447c11ec47a11e447811d847511d047311c446d11b046911184451110443110843210c042f10b442c10ac420107c41e107041b))) else (if page < 7 then (if page < 6 then 0x16d05b316c85b116b45aa16a05a7167459c166c5981644590163858215f457c158c5621584560157c55e1574551154054e153454c1528546150053e14f053a14e0537148c5221484520147c51e1470519146051714585151450513143c50e143450c142c50a1424508141c5061414504 else 0x19c867019b866c19ac668199c6651990663198465f197865d196c65a1964658195c65619546531948651194064c192863b18cc63218c463018bc62e189c625188c6201870610183860d183060b18045ff17f85fc17ec5f817d85f517c85ed17a85e317205c517105c216fc5bb16d85b5) else (if page < 8 then 0x1e2c7891e1c7861e147841e0c7821e047801dfc77e1de07761d8c75d1d5074f1d3874b1d287461d107431d087401cf87381cd472c1c547141c4c7121c447101c3070a1c246f21bc06ef1bb86ed1ad46b11aac6a41a8c6a21a686991a506921a446891a206861a146841a0c67519d0673 else (if page < 9 then 0x2120846211483720d883520d082b20a4828209882520908232088821207c810201c806201480220047fe1ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f11fc07ef1fb87ed1fb07eb1fa87e61f947e41f207c71f187c51f107c31ef87bb1ee87971e587951e507931e4478f1e3478c else 0x24f493824bc92d24b092b24a891d247091b246891924609172458914244c90d23e88f923c08ed23a48e323888db23648d823588d5234c8d223408cf23348cc232c8be22f08bb22d88ac22ac8aa22a48a82268898225c890223c88e223487521d087321c887121c0860217c854214c849)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x28bca2e28b0a212870a1b2858a112840a0f2838a0d2830a09281ca0627c49ed27b09eb278c9e227809df27749dc276c9d9275c9d627549d427489d026b89ad26b09ab26a89a5267c99e267499c266c99a265c993264898925f897d25f097b25e897125b896c25a8964254c94e24fc93e else 0x433d0cd43190c343050b82a3ca8e2a34a8c2a2ca892a1ca862a14a842a0ca8029fca7e29f4a7929d8a7429cca7229c4a7029bca6e29b0a6b29a4a68299ca64298ca622984a602970a5b2964a532944a4f2930a4a2914a432908a412900a3f28f0a3a28e4a3828dca3628d4a3328c4a30) else (if page < 13 then 0x47151c347091b946e11b746d51b346bd1aa469d1a646951a346811994661196464d18b462117e45f517a45e517545b916c45ad16a458515e457115a456114f453514b44d113344c512f44b51274499124448d12144691174459114442910843f90fd43cd0f243c10ee439d0e643910e2 else (if page < 14 then 0x4a9d2a44a8d2a24a8529a4a652974a592954a4d28d4a252874a1528349e527649d127249992644989258494d251493d242490524048e523848dd221487d21d4849211483d20e4835208480520047f91fd47f11fa47d91f047b91ec47ad1e247851df47751db47611d347451cf47391c7 else 0x4e713934df53724dc536a4d953644d8d35c4d593544d493484d193444ced33a4ce53374cb932c4ca93284c893204c7d31e4c753184c593154c513124c3930b4c253074c152ff4bed2f84bd92f44bbd2e74b952e34b5d2d64b552d34b492cb4b192c54b0d2c14afd2b64ad12b34ac92b0))) else (if page < 17 then (if page < 16 then 0x510544050fd43e50f543c50ed43650cd42f50b942d50a14275095424508d422508141a5061417505941550514135049411504140f503940d503140b501d4065015404500d40250053ff4ff93fd4ff13fb4fe93f54fd13f34fc93f14fc13ef4fb93e94fa13e04f7d3de4ebd3ab4ea13a4 else 0x52e14b752d94b452cd4b252c54ae52ad4aa52a54a652914a3528549f525d494524d48f523948c522d48a5225488521d484520947c51ed47951cd47251c547051bd46d51ad4665195464518d462518545e516d45a5165458515d4565155454514d4525145450513d44c51214465115442) else (if page < 18 then 0x54955235485520547d51e547551c546d51a54655185459513543d50e543550a54215075419504540d50153f54fc53ed4f953dd4f653c94f053bd4eb53994e5538d4e253854de53714db53694d753494d1533d4cc532d4ca53214c753194c5530d4c253054c052fd4bd52f14bb52e94b9 else (if page < 19 then 0x5651593564958c562d58a56255885619584560957f55f957d55ed57955e157655d557355c957155c156f55b956d55b15675585560557d55d557155b55695595561550553554c5521547551954555115435509541550153f54f953a54d953554d153254c553054b952d54a5528549d526 else 0x57e55f757d95f557d15f057bd5eb57a95e957a15e757915e357895e157815df57755dc576d5da57655d757595d557515d357495d1573d5ce57355cc572d5ca57215c757195c457095bf56ed5b956dd5b656d15b256c55b056bd5ad56b15aa56a15a756915a1567d59e567559c566d598))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x597d65e597165b5969659596165759596555951651591d643590563f58f963c58ed63a58e563858dd63558d163258c162f58b962d58b162b58a962958a16265889621588161f587961c586d61a5865617585961558516135845610583960b582960958216075819604580560057f95fa else 0x5b096c15afd6bc5aed6ba5ae56b85ad56b45acd6b25ac56ac5aa56a85a9d6a65a956a45a8d6a25a856a05a7969d5a7169b5a5d6945a4d6925a3d68d5a3168b5a296895a216875a196855a116835a0968159fd67c59d567459cd67259c567059bd66d59a16675995664598d6625985660) else (if page < 23 then 0x5c8d7215c7971d5c7171b5c697195c5d7165c557145c4d7125c4570f5c3970d5c2d70a5c257075c197055c097015c016fe5bf16fb5bdd6f65bd56f35bc96f15bc16ef5bb96ec5ba96e95ba16e75b916e35b896e15b816df5b796dd5b6d6d85b5d6d25b456d05b2d6ca5b256c85b1d6c5 else (if page < 24 then 0x5eb17ab5ea97a65e957a45e8d7a25e617955e517925e4178a5e217835e0177d5df177b5de57785dc97715dc176f5db976b5da57685d857605d7d75e5d7175b5d697595d617555d517515d4174e5d3574c5d297485d1d7455d0d7425cfd73b5ce57365cd57305ca97295ca17275c95724 else 0x605981560518136049811603d80e602d809601d803600980160017ff5ff97fd5ff17fb5fe97f95fd97f45fcd7eb5fa97e95fa17e75f917e35f857df5f6d7da5f657d85f5d7d65f3d7c95f217c75f157c45f0d7c25f057c05efd7be5ef57bc5eed7ba5ee57b55ed17b35ec97b05eb97ad))) else (if page < 27 then (if page < 26 then 0x61c987161c186f61b586c61ad86a61a586761998656191862617985d617185b61658566155854614584f613984d613184b61298476119845610d841610183e60f183b60e983960e183760d983560d183360c583060bd82e60b582c60a9829609d822608181f607981c606d8196061817 else 0x63a18e763998e5638d8e263858de636d8d763598d463458d063358cb63258c863118c162fd8be62f58bc62ed8b962dd8b662d58b362c98b162c18af62b18ab62a98a9629d8a4628d8a2628589e626d8996261897624d891623d88e622d88a621d8866215884620988161f987c61e5876) else (if page < 28 then 0x653194b65299466515942650593f64f993d64e993964e193764d993564d193264c593064bd92e64b192b64a992964a192664919236489920647d91e647591c646d91a64659176451910643d90e6435908641d906641590364018ff63f58fa63d98f563d18f363c98f163b98ec63a98e9 else (if page < 29 then 0x66b19ab66a99a8669d9a5669199f667199b66619966651993663d98e663198a6625988661d9866615984660d982660197f65f997c65ed97a65e597865dd97665d597465cd97265c597065bd96e65ad96a65a5968659d96665959646589961658195f657995c656d958654d952654194e else 0x6829a08681da066815a036809a0168019fe67f59fb67e99f967e19f667d59f467c99ee67b59ec67a99e967a19e667959e4678d9e267859e0677d9de67719db67619d767599d467419cf672d9ca67259c867159c367099c167019bd66f19ba66e59b866dd9b666d59b466cd9b266c59ae)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x69b5a6b69a9a6969a1a676999a65698da616981a5e6969a58695da566955a54694da516941a4e6935a4c6925a486919a456911a436901a3e68f5a3c68e1a3268c5a3068bda2d68b1a2b68a9a2968a1a276889a20687da1d686da1a6865a18685da156851a136849a116841a0f6831a0b else 0x6b75adc6b61ad56b51ad36b49ad16b41acf6b39acd6b2daca6b25ac56b05abf6af1abb6ae9ab96ae1ab76acdab26abdaae6ab5aac6aa5aa76a99aa46a89aa06a79a9d6a71a9b6a69a966a55a946a4da916a41a8f6a39a8a6a25a886a1da856a05a8069fda7e69f5a7a69dda7469c5a70) else (if page < 33 then 0x6d21b476d19b456d11b436d09b416cfdb3a6ce5b376cd1b336cc9b316cc1b2f6cb9b2d6cadb2a6ca5b286c9db266c91b1e6c75b1c6c69b196c5db156c4db126c41b0c6c29b096c21b076c15b026c01aff6bedafa6be5af86bddaf66bd1af36bc9af16bbdaed6bb1ae76b99ae16b81ade else (if page < 34 then 0x6e81b9f6e79b9d6e71b9a6e65b986e5db966e55b946e4db906e3db8e6e35b8c6e29b896e1db866e15b826e05b806df9b7d6df1b7b6de9b796de1b776dd5b746dc9b716dc1b6d6db1b6b6da1b676d95b646d8db626d85b5f6d79b5d6d71b5b6d69b596d55b546d45b506d39b4d6d31b49 else 0x6fbdbee6fb5bec6fadbea6fa5be86f9dbe66f95be26f85be06f7dbde6f75bdc6f6dbd96f61bd76f59bd56f51bd36f49bd16f41bce6f2dbc96f21bc76f19bc56f05bc06efdbbe6ef5bbc6eedbba6ee5bb86eddbb46ecdbb26ec5bb06eb9bab6ea9ba96ea1ba76e99ba56e91ba36e89ba1))) else (if page < 37 then (if page < 36 then 0x7111c437109c417101c3d70f1c3b70e9c3870ddc3670d5c3470cdc3270c5c3070b5c2b709dc24708dc21707dc1e7071c1b7065c18705dc167051c137049c117041c0e7035c0c702dc0a7025c08701dc06700dc027001bff6ff9bfd6ff1bfb6fe9bf96fe1bf76fd9bf56fcdbf26fc5bf0 else 0x7251c927245c8f7239c8d7231c89721dc867215c84720dc827205c8071fdc7e71f5c7c71edc7971e1c7571d1c7371c9c7071bdc6e71b5c6c71adc6a71a1c677199c657191c637185c60717dc5e7175c5c716dc5a7165c567151c537149c50713dc4e7135c4c712dc4a7125c48711dc46) else (if page < 38 then 0x73a9ce973a1ce77399ce57391ce37389ce17381cdf7379cdd7371cdb7365cd8735dcd67355cd37349cd1733dcce7335ccb7329cc97321cc77319cc57311cc27305cc072fdcbe72f5cbb72e9cb972d5cb472cdcaf72b9cad72b1caa72a1ca77299c9e7275c9c7269c997261c977259c95 else (if page < 39 then 0x7509d4074fdd3d74f1d3b74e9d3974e1d3774d9d3574cdd3274c5d3074bdd2e74b5d2c74add2a74a5d277499d20747dd1e7475d1b7469d18745dd167455d14744dd127441d0e7435d0a7415d027401cff73f9cfd73f1cfb73e9cf973e1cf673d5cf473cdcf273c5cef73b9ced73b1ceb else 0x1df2773dd987629d88761dd867615d84760dd827605d7f75f9d7d75f1d7b75e9d7975e1d7775d9d7575cdd7275c5d6f75b9d6d75b1d6b75a9d6975a1d677595d637585d60757dd5e7575d5b7569d597561d567555d54754dd517541d4f7535d4c752dd4a7525d48751dd467515d43))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2559 then i else 0)
theorem seedExpand : seedValue = (fun i =>
  let r := refAt (if i<2559 then i else 0)
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))
  ) := by
  funext i
  rfl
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 63, refAt (2496+i.val)<7667 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2559) : refAt i<7667 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2613, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2559) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  dsimp only
  by_cases hroot : refAt i < 5054
  · rw [if_pos hroot]
    exact hr _ hroot
  · rw [if_neg hroot]
    exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2613, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases hseed : i < 2559
  · rw [if_pos hseed]
    exact seedOk f hr hi _ hseed
  · rw [if_neg hseed]
    exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105626682949179829 350939830200109930 229166805493810518 350939800250820190) (.w4 356136933721048406 11199343378269382 14993835305174358 29208137697401294)) (.seq (.w4 247347602674100166 24700741340824494 15386504747352450 102246689542307854) (.w4 55106193748201678 103090547585261626 58619833278080966 193876835979434558))) (.seq (.seq (.w4 357687558849503654 23584402032230786 48068786593795002 357406062499137082) (.w4 360080031817341298 356322845860243338 68194195859904285 244675317002343714)) (.seq (.w4 173182111763603434 232435592124502254 136172176753500582 357410902824912442) (.w4 103804444167703470 34839596044589378 633466877575602 70950724109306)))) (.seq (.seq (.seq (.w4 35676968347173866 35536226560187250 282576401841463102 190349533978892061) (.w4 173184693046675582 56090956574560494 358715383158479218 256496424114397089)) (.seq (.w4 327436691006757034 233563111347525966 282530845238306770 46232653637026302) (.w4 351845868831850 281405692478555126 263814133678148514 345587897108735918))) (.seq (.seq (.w4 330670144363760518 187928354873874870 186975562443457102 222579492719499906) (.w4 136027655468818854 48068786595630878 231586704948921914 242993983358308222)) (.seq (.w4 238768023264077759 225536113761655930 357968947705617846 66218777194071822) (.seq (.w4 193871815162660206 227509565450554306 139548214390367414 56090823431890862) (.w4 345588451159517098 231594405838785414 304210859944027894 146163348777667486)))))) (.seq (.seq (.seq (.seq (.w4 256925143425683394 358533461226882426 198380465721770298 23580322007815682) (.w4 242427184950611834 222446434497141054 136166636304410510 227223812754971062)) (.seq (.w4 357263826069818246 358785916071257846 358960183426492342 105212145481226398) (.w4 357265337894643446 11054066109491194 152500014624872714 359524834240308406))) (.seq (.seq (.w4 4293195634252146 3449015505060382 633870629928966 352026411991938) (.w4 293370410571203450 2473289336819582 103802983694663694 105909832843464466)) (.seq (.w4 222129888121527682 343617370407773354 358676427819000322 136308412948093106) (.seq (.w4 105906671743470522 34833746025061762 31314101939536830 31454843682104774) (.w4 231587679681323278 359067464291258810 358676891784259558 23010761925268090))))) (.seq (.seq (.seq (.w4 297738267690598410 356146923879212942 360087766827338682 231594083595888527) (.w4 184301257134941942 39476867636593566 281405911705396422 247347147582416674)) (.seq (.w4 234405388796504042 221738782917728686 103804770693618414 231587692564654074) (.w4 48072755143583478 44262637281585034 325882153598255346 356319087644049566))) (.seq (.seq (.w4 81419568413351109 238903898858259822 322784636032457642 312790161145790482) (.w4 139544361571262270 350935870240790706 66224592767460311 193876677065644214)) (.seq (.w4 242993124251605914 227794497920768322 231587692683002582 222438811051039034) (.seq (.w4 9923459691259814 32585205284579062 351218126905737218 23574287401297902) (.w4 233416322256146206 48062864070740910 327573283014148378 249185195866399902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176417648079348566 492845382173986 136164604496248842 222439858904046006) (.w4 327612398029318054 271701024957081405 259316053079429006 49189773009822326)) (.seq (.w4 327575092032771462 359661452625124090 222445450949630270 136166730502711206) (.w4 350939830200113590 356147202966226262 287607951852087207 297731116541345862))) (.seq (.seq (.w4 350935994709119418 325456723910239191 232716740622359574 24841474821915446) (.w4 48065050003440286 71328669827354 58766999512515442 49048520258684674)) (.seq (.w4 65937529843418478 233563107070609155 331234318186389870 259318535570525126) (.w4 332499117378970230 222445450949630270 36522741882626030 105904979315196750)))) (.seq (.seq (.seq (.w4 265791875990487934 135746180491714830 105626682829508382 48072562107029818) (.w4 356147202966227822 77998942103463 298191713292590574 58200588630296305)) (.seq (.w4 63268521186889610 49189541081581002 242992372632327558 105211363783149118) (.w4 322791447577958730 303084973889755506 103804611790969010 231587692564653990))) (.seq (.seq (.w4 227223812521659298 102950939790092202 360083987492045082 231594410133333927) (.w4 212278293891973402 234124274442114898 350935861654657302 234259428742833915)) (.seq (.w4 350935861649547346 214310782993998807 214279966557280541 49049499414627830) (.seq (.w4 65937529964529006 249185573852486278 139544409044359482 61579061591843799) (.w4 231731174768450366 151786113810113494 137440196905737710 299422212901899110)))))) (.seq (.seq (.seq (.seq (.w4 12174044262505330 15270444871132114 211370414375902 35818770971033618) (.w4 102113635880207346 48072755259447734 357128499914148718 350939903033805742)) (.seq (.w4 360083815693353686 283939285095847763 286581902422643426 201332169239103490) (.w4 159671699418850086 227227742445178646 54578084322289398 231584192258712229))) (.seq (.seq (.w4 98166645760166818 235670028883137982 112100851995836754 61576042136147126) (.w4 113930456710453526 115056429448105138 54542921589916098 118434189300272370)) (.seq (.w4 121389771047636282 122656451394211802 125189790610951598 128145372358184442) (.seq (.w4 130960203732422218 110131119862910618 236935626934914746 63967647450729510) (.w4 49332580726409054 128846963918310414 141234731876682754 277046137708154802))))) (.seq (.seq (.seq (.w4 201755996618694034 129552605681094302 83671377016463794 92819266299562254) (.w4 53693819347601962 56232041904670062 313218223445058242 228776292992883530)) (.seq (.w4 102811958743469846 241438444876534782 135752210504813546 357128500000785750) (.w4 25554829956287406 9932779955751874 105071244773887774 227790035373331170))) (.seq (.seq (.w4 170475789631170554 201332199304005634 317299576133067558 135886917865640514) (.w4 357269048630382366 357128499914147158 356147203291939758 242994119807182582)) (.seq (.w4 312337816268642626 317295822423658342 143203132517717594 249180398444287346) (.seq (.w4 357132086535330106 66221246861091530 193867391387108858 194148857775458918) (.w4 195838454093679534 273125942 0 0))))))))
def a0 : List (Nat × Nat) := [(2558,1135017065649545246),(2531,2535533960689305193185702098231301),(2362,34714444298523398124194612108090245543409217568773),(448,71284597912472470307843454471087718432),(2118,130213951061705667100511315100001741785290192623616005),(2537,1135017066924843105),(2555,623963794584186184536364113951),(2494,296760123325824012733590639819590354665496),(1522,18078957742647263445179),(2293,1477481364200806093701545791199785409036329877350757236760),(1492,5111662449335091191934235632689199),(1208,2535573579607446339567065212641294),(2217,15347317268008961542535001680699262801606804242457),(1747,5111672360109034400327331813744687),(1430,129363954952749588182868107),(2254,23021338346297003426074598745402285764592668229646),(2083,688804955606493208603848632625342539055162)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61578163810410637 238906175062217858 227503865992125006 96617954646235578) (.w4 48908298040182842 139406398714217846 353467392570235726 227790035240426394)) (.seq (.w4 102815802739065558 357121679829571898 356147203291941806 168399393998350070) (.w4 48908761926277066 250448504540435918 105067628428597638 34833939429007230))) (.seq (.seq (.w4 35676964035952886 350935994709509106 33150801720182102 170051210609498498) (.w4 271700823221275482 236938852567289742 49189773009819226 168400992702895494)) (.seq (.w4 302803790797413114 357269048610331010 360087839844018086 238732376261994378) (.w4 212310741252902810 49194398845175426 105911860032898774 25550805818745510)))) (.seq (.seq (.seq (.w4 139548162571311866 245805095295064454 103800664592689074 105202284345366354) (.w4 357269048630382366 356136517123122934 210096784557283818 249178255199245913)) (.seq (.w4 61579306472743195 339819854927698734 357544734078609130 298159385126574738) (.w4 48065075861983006 265785978939310362 81263230785922 242993983423710066))) (.seq (.seq (.w4 221742824482316967 302803791035698054 634227124806890 297738267940038562) (.w4 350935994709514066 356136517123123114 357124501625706986 231874897161525075)) (.seq (.w4 147568506396845814 67345720880861806 185704612727686646 249186548674005530) (.seq (.w4 233142543976569274 32867587536653226 35676964035953630 104786127576040434) (.w4 48072755259444154 227364537244123418 357127786988509934 356147203291939758)))))) (.seq (.seq (.seq (.seq (.w4 303509534539884278 56226119146342670 102811851458290370 250698176623483198) (.w4 492587664874322 283657552553247706 354735911279991442 42720916850026370)) (.seq (.w4 359659155027332034 136166636080530350 357265337660545462 356147202966226262) (.w4 227364576014043998 280666749017986898 312094934713959790 350935865829431742))) (.seq (.seq (.w4 234267043620233895 65945445421752686 48913379154798514 355865565106608570) (.w4 29767342748934822 31035848145829890 33152764758532406 210053864825488830)) (.seq (.w4 9929116464909150 231587692514322426 227223898654313378 164558776391378858) (.w4 275641648998714266 190918007483336850 309278239414092318 103794410925916162)))) (.seq (.seq (.seq (.w4 159675268588700650 232011803436846870 48908289490756094 227222386542449882) (.w4 291826464433579946 350935994914373950 238450316887661170 249183121360101326)) (.seq (.w4 249879412954563102 77195966373107834 343619926037826462 65938629578398146) (.w4 56085471979963758 238627350358858042 231594405513863270 360113515282376438))) (.seq (.seq (.w4 141936989258716465 238202457631303674 331655172688020822 238066895783008574) (.w4 356146924013955066 48069121838222266 232007762034993147 79171541599598)) (.seq (.w4 354447426922159022 159675457531881274 350935994709511954 9923459882231722) (.seq (.w4 271382889449727994 31454843691270582 238488760043115078 196409513965457502) (.w4 234828103637736370 105912547064874030 73536297311150 328140039350845826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136167671196229434 357269048630382370 102956742094038774 190917668108566810) (.w4 238627363242705622 338096646526928214 214280099592476998 65937997978601994)) (.seq (.w4 249323227529945370 8240687306843406 35536226555199886 238202457628417854) (.w4 306461707238574958 102815686864209470 136166635991803818 328136577630542262))) (.seq (.seq (.w4 360078330910671574 40189397536450442 271561850742181710 48631903970337746) (.w4 48908289583160238 105912547263452558 322923883156150218 25550805846661570)) (.seq (.w4 231587692564650622 238209101911631606 360083987492045082 328166105381673582) (.w4 172053072075495161 103381213870105750 116182320765147858 118856414650502394)))) (.seq (.seq (.seq (.w4 142500402891263302 122937930666020222 125612020256017842 128426855925353990) (.w4 131100949810974290 133352826936561314 122797558261681886 141936241729673626)) (.seq (.w4 136167774266268006 231587696894480030 51728429558467458 134658196322592502) (.w4 193874224639313789 139548287199943018 124451212060855214 238448598933245682))) (.seq (.seq (.w4 23293933658119774 105347067569048474 282958104342631018 249317944670359586) (.w4 133918753303629554 113508256945999034 37932706867518390 39759240269070822)) (.seq (.w4 70384047948766 232857267852345354 35537291732257710 102113635836436366) (.seq (.w4 105626682740772638 186832428247878794 109567491304524890 180076921429363746) (.w4 107319702987541498 139407549711063354 135041736983514870 135604978940448514)))))) (.seq (.seq (.seq (.seq (.w4 103660283386202990 232006507841395006 238064731090790274 48072562107028786) (.w4 101511053082699770 92400885035371494 65374549944506022 184586748917784230)) (.seq (.w4 106334776769322638 227223898654313378 139550172789542778 92678215259719506) (.w4 48909380405496422 51725165270214642 48069121683298926 350939830294092094))) (.seq (.seq (.w4 30611625643646607 184615542341963870 249887272689540197 312375370399422082) (.w4 103653463066483126 360087723997987522 139547883619297162 51732007100024658)) (.seq (.w4 91698872704244030 139408816839266290 67493506284324822 105912229400085878) (.seq (.w4 350939830200110862 190917668196784878 267901159087113558 201894844311212258) (.w4 320956976996754458 257624256795185038 51025674152120294 159672596902381438))))) (.seq (.seq (.seq (.w4 227223812638969622 242572050071621498 53552626641346706 359796881569679974) (.w4 238059040079809474 328136392841958706 356137698521196458 48070251314092502)) (.seq (.w4 273102605897604751 275217954826683826 238067475481036222 238202453336462642) (.w4 350932043545511254 350938799443978155 47781045427807211 219485630195499814))) (.seq (.seq (.w4 285913084627323034 223423827409313174 103090538974616842 24706544052535714) (.w4 219770029840082062 229620262517545750 272961670985357534 231587679733353302)) (.seq (.w4 323492721512753034 78479887902634 44403766350775274 46233267801751986) (.seq (.w4 299420099545727086 281405692446049334 229578696919820022 231593336265188494) (.w4 263815234 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2118,4888640139334773855513922103287947),(2536,918844286891327546),(2217,70729687619854023496179770),(951,8633999560636680462442),(1311,18278791713874604906189590058143834126),(2538,16913072225),(2298,112163608985696),(155,41875570423167939792380178085452406814),(2012,87068490636683007100849820404474716192)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 281405692446056305 199783682171053814 56514328737546970 294352515085573058) (.w4 159666996446435430 265785957535521206 247205864332918786 35536226560183126)) (.seq (.w4 82686420799135550 357271986504017546 222156477181497919 33431370685678898) (.w4 230886685294920366 323495985615146786 265785957346125738 350937515033952258))) (.seq (.seq (.w4 10349219982251567 139404813929748014 265785957579826154 356144857925232374) (.w4 223421546846656047 231583853039524630 262129130976290550 136170355631129526)) (.seq (.w4 356146923999792930 10349219982247255 103797168373171542 228917666063126966) (.w4 283244788928943662 44403835348648558 281412719045312522 356146923999792930)))) (.seq (.seq (.seq (.w4 323492721323347838 70825104877482 16121887744398146 348507303551247502) (.w4 107174687818450634 88322135118123562 194154140542636006 318707646719272842)) (.seq (.w4 350935994709517354 357271986302163118 107174765063479823 306739836464996810) (.w4 31032618588375986 318710803681321230 199783648836262110 231587692596101822))) (.seq (.seq (.w4 323492721551155810 23574197265573802 104642790717630346 103516664094720642) (.w4 185563871060369514 143624443009635982 256917794898122126 153198835866083970)) (.seq (.w4 234680313754092178 329404232606747526 330108152236286922 229620215409346862) (.seq (.w4 135746180444789594 139403680034787102 106337882241830782 105915863063141290) (.w4 42865433640897430 155311950132642414 223422255358740942 276622744039789966)))))) (.seq (.seq (.seq (.seq (.w4 31173433171058958 15692236394659862 243972849156948410 135746180168745014) (.w4 357272982931577270 82686420704365518 102248961671208567 343330917712726186)) (.seq (.w4 88315168443139442 49190477470175218 193876221960062318 136173460815549838) (.w4 59501027694156214 103800772083123001 269451209422867262 102669812458653958))) (.seq (.seq (.w4 29343777080944570 212061874094510 223994474055147790 13588754941548962) (.w4 104786127576040126 105912564553818722 103090929724490350 356145575487670574)) (.seq (.w4 229164189859783658 306745729123025190 24146316087502730 266492252043386487) (.seq (.w4 245238138128107442 223428053693436470 153061061737382570 42721432054473314) (.w4 194148857775458130 105207188908869690 350935870105652162 234509658748947346))))) (.seq (.seq (.seq (.w4 223142502809801790 107172441388163358 144613337838589226 248620377518319498) (.w4 48909105521689790 82686506469627278 223812205342431426 287458976550034994)) (.seq (.w4 25685358484593206 223005377202163726 4715610006429302 45811398969721754) (.w4 494082303394218 193865892357144598 2040760155701318 16121888016632750))) (.seq (.seq (.w4 135886917936817294 323495985726298550 182432209551042474 271983968740769882) (.w4 266491173754181898 159677304347626278 222302467195866902 357271986469149090)) (.seq (.w4 356136950996868866 222692515952400822 284649037275795882 348117345254318030) (.seq (.w4 48908289454836174 3588945569449206 42713838453855630 33433294806780846) (.w4 24144788032921602 222301698594511038 136308412948087938 309697101917657526))))))) (.seq (.seq (.seq (.seq (.seq (.w4 357271986404402934 40647310664207298 244821547754658497 19357398542522894) (.w4 266767920011608530 82684011161396170 246367980818604446 356143281746936962)) (.seq (.w4 249186432922488702 21887911734879210 49896487320134158 180500199078692394) (.w4 153201498771627142 106337882241830778 55663345300741034 106331912197015087))) (.seq (.seq (.w4 12703253839420330 236097786229489666 320110606345898110 223426739520471770) (.w4 55524209867295550 96617984625285642 48907778376796218 231587696945337734)) (.seq (.w4 82691415852001162 56513044597775274 336544496877246678 223428324077935898) (.w4 269452463700642790 243977419170450350 136163835665645874 356146923999792930)))) (.seq (.seq (.seq (.w4 25694359636642674 100419288377403098 55524106904341478 194148857769559598) (.w4 323492721301331358 356143049746098090 25694359506098442 222157293117056730)) (.seq (.w4 345449453134744382 55664290207833578 222858549406931266 309700430368020702) (.w4 103093442415240950 323495985722755374 10351198857045930 306738595150895486))) (.seq (.seq (.w4 322324701978624622 223287041127285194 231587696890945774 33426486283708150) (.w4 641627353449662 24145277816603690 306744191628810422 231587696891338610)) (.seq (.w4 21895582545422070 337419273106663047 243969898752318234 10344263590025418) (.seq (.w4 350935994709119418 222726264632677323 88320601699850478 222156477046261102) (.w4 203718848296586182 33425164221875438 265783831271115694 139403680034791230)))))) (.seq (.seq (.seq (.seq (.w4 341369681081606754 227502646207382190 229201576351172166 350935973439543478) (.w4 184155009996457091 295629202535679078 297419474822562254 16262135885009722)) (.seq (.w4 210899780174517051 244678976287480382 13159850679931706 492587652022778) (.w4 44544761578061826 42714847942092102 136308412979415894 16262135627061686))) (.seq (.seq (.w4 346572866208340290 37517250362681226 105352254622767286 222014335073189890) (.w4 88315035261280526 194153281549174134 136308412979415894 24147382328692602)) (.seq (.w4 195839421274459074 350935994914379958 25692591314862631 85641242300848298) (.seq (.w4 195843776354388910 346572947967640706 341365772567380254 347134454819526878) (.w4 136164188174355314 356146923999792930 240978433710302186 234687233193219726))))) (.seq (.seq (.seq (.w4 16396516724252622 266767928786881414 24145277779518410 307448561866311982) (.w4 231587696891337490 21895389228633982 249186591811636162 169070291649373162)) (.seq (.w4 100419417200069262 105348789863130714 30614623781722826 271412454627811026) (.w4 12455742313398286 297730176107086718 288301524644600730 318700779248229994))) (.seq (.seq (.w4 307447827421665650 136308412979547086 323488314914707894 105905627950688170) (.w4 222549798488973170 306744191524348782 283270047886286706 283234489528817885)) (.seq (.w4 186935238180799086 238762993953609986 227509565397604998 357272982834848534) (.seq (.w4 249178860895145854 276452256524207674 107178561943175898 192749622021529014) (.w4 283236830334223914 306774320565651918 0 0))))))))
def a2 : List (Nat × Nat) := [(1419,3529495830107868860445124022378501),(1949,356568746098399906328362590225),(394,1188499817858764473475028746336),(1391,41873278325173283333996925127277912069),(1230,389138333241915162400780534087028072318867222898794501),(155,9298059828743069892733),(2012,4772931215322334075805356200697722347899535377),(2179,550052931021683019707629331556091764157905219109245986369878404842494821911752357546815488008)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 288442974946796045 317857328995046958 16123425438761018 135746180448461966) (.w4 309697097622690230 249176391096280822 196373342915470314 224413851789238202)) (.seq (.w4 234680343989787438 35257908386660354 231588409991176010 102819445032947582) (.w4 351358300749667242 168538328792504622 23574291946086626 138844371200088770))) (.seq (.seq (.w4 242991513719084546 105913999028066758 101267613155402274 56092614435474214) (.w4 229475109802804930 102112652327066458 21895582515012194 136308400299778286)) (.seq (.w4 269979070794242486 288448554093446778 2050393764861486 86344306985992650) (.w4 307448102312286598 231587696890945774 357271986460764042 197921476449871606)))) (.seq (.seq (.seq (.w4 192038083333522798 203162031450556022 266064223981863454 227643671490403578) (.w4 100419288377399482 249185449352825830 231587696891333582 102819445032953738)) (.seq (.w4 357271986379360662 16255933827162339 269585852435567239 198230532707648878) (.w4 166851093737840122 35539426298102598 231586653349551490 230881561479810938))) (.seq (.seq (.w4 229191496067655414 250725186299531959 293930659049839050 105905456268379330) (.w4 105069555717735466 194713525934691314 101966863852308946 58477936138192242)) (.seq (.w4 222866052760274554 222581481155924614 86344160926311910 222301908964548898) (.seq (.w4 356139412101997090 357271986460757882 307476895647475446 238910268187678157) (.w4 147431759890553594 35539383348429046 159675268573765450 304488698113757054)))))) (.seq (.seq (.seq (.seq (.w4 249186432849746706 256920655455364583 139262225200779114 103801059803468034) (.w4 2041275821401234 135746180421058562 139411350846377758 350937107206316642)) (.seq (.w4 249183864373584018 358152626496145710 229053532939952357 45812747845574942) (.w4 2046618488604014 297875637993407678 249183164490783158 196406454777908162))) (.seq (.seq (.w4 232153902447922054 341362010302259614 306744874291104046 309697101917658026) (.w4 21895389272941546 256782721459135010 172479360500695606 12033512902951754)) (.seq (.w4 2462908194160734 173600183930781754 268043907668050646 350935994709515026) (.w4 284897223044573066 88319987386091650 222161008347912086 239755350383986394)))) (.seq (.seq (.seq (.w4 227503865992122174 4862244436646602 356277215940379502 105208829540892690) (.w4 281412719045313530 350935994709250490 25550638117751662 249178968193050506)) (.seq (.w4 244644626384102378 259740095200694470 196406292525293466 281267038031249410) (.w4 104786127576048754 25554563925872510 105913101310044042 21894062008769526))) (.seq (.seq (.w4 323494843170232494 180609309700596238 224134081856213650 88315035333235842) (.w4 49189420829313302 139406407303890286 296928331550755222 322932709243426985)) (.seq (.w4 225541486838489334 227503866041665242 251852967616649406 136167666923414370) (.seq (.w4 350938799484770742 357268898111228778 229197951522898646 187786681042149902) (.w4 255475313849604490 52179980781951370 105211127578829009 140105760988927366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 242984860681444474 222861044985431614 227924858765909486 25550805775620278) (.w4 307444185366468978 309703711638231478 102819445077255146 156577947578368622)) (.seq (.w4 119277385969639462 120404600038952282 119419467706469746 118012118570569098) (.w4 116745511238831526 115197437520448962 114212322345291246 113086473977138710))) (.seq (.seq (.w4 111960608428985922 111397710084247142 110131111272976018 109427458190020278) (.w4 108723805107457746 143628510417981026 122797558269677546 81419409629715590)) (.seq (.w4 126041289450000322 139545237773029242 107880780335877922 309696118263319538) (.w4 130263255189491474 315470649075935146 143067789533580062 136311505350760810)))) (.seq (.seq (.seq (.w4 106331431245257142 105212140983360426 35395484775161218 240278053387444030) (.w4 107174661936063238 133774957754392510 299424270147722506 46232383047671630)) (.seq (.w4 29204001678885298 351863048438302 35395480566700930 176000232892990458) (.w4 103090878376124222 249178967990927634 294361328482853866 307441101521493418))) (.seq (.seq (.w4 136167679808311058 24700148940216758 100144641239394186 203163401567144090) (.w4 237503370198323782 231587688301140238 56087026871642026 356136933787379446)) (.seq (.w4 100175832289838714 29071235631749957 192749621866602554 88315829892613674) (.seq (.w4 105207197498541690 297738598563254066 46655368928756354 44122153969844298) (.w4 774058351329930 15692687365832722 13586461187572154 24703404297225410)))))) (.seq (.seq (.seq (.seq (.w4 135746180256301726 309697097388592930 106327501113461610 290704185273686954) (.w4 243975503718973494 21895548128134714 267619297444734710 88321417645073162)) (.seq (.w4 48908289449985806 105204465877718474 309697097538543086 243975503703382954) (.w4 350939795902891578 289567771127616971 74388565308538882 233700305324148078))) (.seq (.seq (.w4 283241069465110138 217797918538406530 231591077115665146 249185174338611114) (.w4 350939795902891578 48908057722134387 105207472511720226 247768350710497822)) (.seq (.w4 240739473444382398 135746180369946966 231592408470589214 206784365010298614) (.seq (.w4 267618194775150442 86345565316651770 228206621376938531 107174661936054818) (.w4 283236830354546622 294356432070183874 103090878414529122 356136542849925394))))) (.seq (.seq (.seq (.w4 323492721323352610 351358300737480618 337179193172755046 130288449275241353) (.w4 81418142476211957 232154653940319878 101267613244919414 56092614435474214)) (.seq (.w4 229479396183574830 106334776966191962 350939830289769058 1900250394067566) (.w4 294397023954993458 163609832122419665 141936241884206838 337174472819549942))) (.seq (.seq (.w4 206816425769506649 58338186529015466 194153281549174134 203302609897203054) (.w4 105068096347505954 265790750463691694 1908827443765054 10773317951363510)) (.seq (.w4 307441337732892218 309703398229346710 294363325332924150 196294280083743722) (.seq (.w4 206816425769506649 58338186529015466 193868546692285814 105063745768330638) (.w4 219770674327787154 71320081859886 2638834349703190 0))))))))
def a3 : List (Nat × Nat) := [(2104,41875570423163708588950061473669177360),(369,89394741041358859893728652204253995022),(2184,9298059828742264430624),(136,321265438856299824141024687551266633646219),(925,38690312263648547325804592),(2091,76171218867180758660784145),(2395,39216992799050788203570939425635672160),(1394,41875469011119921091220621738732019729),(18,741779353706263722656154537434488653734418412061726460408929940775922765458361397590356472969300054945529076667236696613584887676933)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15551971354542505 196261659635941806 102812877888228182 231583595341482866) (.w4 56084217885170454 86351831471036846 350938378611661410 323494100240499390)) (.seq (.w4 240139329932306346 290276934739236494 203297082275469974 194147947197302126) (.w4 105208833835597834 265790750594499570 102818186446053182 56091334651093062))) (.seq (.seq (.w4 44262400886941430 42854979830094806 196261663983997834 345869436633291034) (.w4 357271986460754622 10766712160453230 243976590330110126 135752176219783222)) (.seq (.w4 231587692596498874 318285764116063990 135746180471003746 356146923999792930) (.w4 337137238856411050 105208331540171690 231591648386424094 243979145866191458)))) (.seq (.seq (.seq (.w4 49330566348447243 275641657410656518 227509565436663862 244114617737576995) (.w4 231587679733351762 270571053343871951 350938378621225890 270613908810959254)) (.seq (.w4 161078537320862705 85081736700564894 48907774094543178 58900419195110782) (.w4 267616618552168334 178391825484946954 104789615274559894 357271986460757882))) (.seq (.seq (.w4 9643664036275958 294363325596237878 102107532674115175 229060821691571167) (.w4 301115211646705146 58338384285604654 51165737272149358 102248995969500538)) (.seq (.w4 260013469663043854 56092335390130190 229479490803665302 10775401105398618) (.seq (.w4 135746180168089654 139411350846377762 350939830289769058 307444189396142954) (.w4 351534103465730223 100423244042934442 285909919190682598 309696088205762786)))))) (.seq (.seq (.seq (.seq (.w4 229200382238729974 323494100115851670 169632897693067178 281413286164765134) (.w4 136305333596263474 315435591496309174 172477960435466586 278316670362517510)) (.seq (.w4 326162335489786862 136166752260661054 357272823906635554 105212140983354014) (.w4 320358886737773766 244682077245735298 350935994709380886 169634414008271550))) (.seq (.seq (.w4 58337181605239190 5566013797244510 29208202130561918 43002997126529566) (.w4 23574283340024750 103093348020722102 323491900965986850 227925824848209834)) (.seq (.w4 229200038752616910 67881210046914734 140394056550258950 194710660979953906) (.seq (.w4 102252805425007470 285347841145634818 52286053618622470 49329982215358302) (.w4 270006664612873854 222864755677666042 296188836749715046 294359241009465750))))) (.seq (.seq (.seq (.w4 21887817199192946 309697097622686626 21930573645030378 46803214278010093) (.w4 170368624704818114 347129330923672406 136167662628445974 227364575897128738)) (.seq (.w4 187789146292823798 309697737412904386 259142284190882110 310824638058662426) (.w4 139545474031620842 242427928143399810 98871025557768054 80720970750039546))) (.seq (.seq (.w4 105908175053820651 170369780141986566 332633111996205358 89159249849948598) (.w4 80720970607561466 288441484538085434 104786458433619310 23574197378681750)) (.seq (.w4 323492721512753034 304319786752092074 105063767200958850 167696725606602946) (.seq (.w4 332633347956218642 70431027568310 291961412362900986 135746180391181034) (.w4 323494568157845942 350929595293181866 332679106536606614 135748113178892897))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356146923999792930 162488239059347370 156155104633887242 223429831659825054) (.w4 244119277499908162 223280036061447506 272961443240417702 310826583757627210)) (.seq (.w4 135746180291300290 139545473967004086 227372315513791074 23576714344596078) (.w4 356885237408409482 135750359417821385 274413627637436194 51864120384628253))) (.seq (.seq (.w4 156194137415027586 203302111778904269 236087886366442070 88314833594945878) (.w4 194153281549174134 276628602463128494 260013413856380198 47929561065521166)) (.seq (.w4 10344534167066842 159677570684226418 350935994709643026 357271986302290850) (.w4 167699585812071022 184164784559596782 156712737424214886 106049981836496782)))) (.seq (.seq (.seq (.w4 146021692135775366 67485182674536530 197807903581341530 51864996461740050) (.w4 223287084353527810 356843069278978102 231587696891333462 309697101715803042)) (.seq (.w4 227364576014181354 23576714344596078 356885237408409482 243836991023945929) (.w4 356840196208919234 350935994677798126 20342757498791818 309278123254156206))) (.seq (.seq (.w4 158123277869195302 51867818271643138 160380012501735694 357272982820424534) (.w4 102819444956275298 60878140168770683 256925388328209382 48910943831001550)) (.seq (.w4 105910885178219934 159675771133430702 357272982820425490 106337882241830778) (.seq (.w4 82685909596969898 309273111287865011 51867818359070650 249182661747869242) (.w4 139127387983157994 245101489447839490 311244930628649574 231451976008276658)))))) (.seq (.seq (.seq (.seq (.w4 107174661936060038 276481941947621310 350935866022103970 106338040889150358) (.w4 184439001863363498 60875154092825322 218184483668953494 49470719745003866)) (.seq (.w4 81425169042835734 249178968307737186 218251183440730858 348684465641820357) (.w4 284649050099753314 196407306377171290 1906147506460730 184439002040435154))) (.seq (.seq (.w4 227370863643528098 356136933787379446 276521378559364046 188379986552494193) (.w4 197953249703560558 57633764849027334 196407121638526842 49471797746927002)) (.seq (.w4 242427928061613598 94652680446838375 193022957914229350 139402962743924154) (.seq (.w4 143627654732028222 86062741690586478 72270459264639434 164598692686535562) (.w4 135891689566313282 293368014013533978 196407907648602654 55944691655448894))))) (.seq (.seq (.seq (.w4 105066614629534042 281263872627514658 105909102632046366 9647959266762638) (.w4 356136972671719862 249179981902978738 21892077853156330 104077333356643895)) (.seq (.w4 68894181298345370 61715830398452534 49050285403742894 298294599222626806) (.w4 256922180117142762 206818414285755898 88877431226310046 286472667303840038))) (.seq (.seq (.w4 262408253414512158 79321605407550 304494230005156802 276479090102442770) (.w4 159669925618981610 104786127576043282 323494568190218106 350929595293181866)) (.seq (.w4 332643922164517782 211181426942582451 56085472022697478 184441372632488182) (.seq (.w4 16827263106878322 225674025271894254 135744423811816034 309703746116063010) (.w4 5629955217726 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2497,76771918316912019100786719),(1791,5731618216008142728506865743975298001275322415),(155,1135017068938264701),(1210,10912560361390481109704634682171551),(1191,76171182081793296755040273),(1949,4868273528045535244106756893442065),(1109,8722015554424755080184267436974110),(2363,76169706035991836923224081),(1441,4888617849461636325129197523656734),(1550,5111763978251850360667729271578781),(1964,76171218867164264710758417),(1310,2810220603309644887933730387321209744018333713)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 184482531298448505 103092068069874093 350935994709643026 55980047713474419) (.w4 235807867277088865 245103525229566642 120826799618726122 122234226063773050)) (.seq (.w4 118997319647956382 117589987709488586 116323397557751286 114916074212494878) (.w4 114071679345954378 112664351705992814 186551571746197142 110975574858600126))) (.seq (.seq (.w4 109708963231895254 109146021867754874 108723603240847906 261569227210824114) (.w4 192881241347922194 55950210502821202 307588887053929890 129552322236189610)) (.seq (.w4 3871266882395242 39759240258191758 35537308879224850 281408978229202930) (.w4 230464674775243910 228773118894737674 357265311941856086 131664075867098622)))) (.seq (.seq (.seq (.w4 180076921454923646 107319702987541498 103660227668812386 211177321011026238) (.w4 245349069739070586 236792252524340890 104640678604773610 198238100664813174)) (.seq (.w4 296611315539838402 231587696890940246 23584239012225634 311246729110457194) (.w4 245383119054898482 323354865756473490 56085471989670402 104782176294738202))) (.seq (.seq (.w4 23584239012225634 245657932534686351 346012983018324794 212026908453047198) (.w4 102106759398367746 309697097623735202 86345586601564478 58336593345578322)) (.seq (.w4 105207188908869290 192926621693321486 94367546428692913 240457195151362054) (.seq (.w4 245100269748556358 94651847381951462 359796881535863398 260012554851781466) (.w4 311249401778339854 293370663880294706 135746180355792566 231587696891203350)))))) (.seq (.seq (.seq (.seq (.w4 350935865863638906 184439113783771806 357271986192719538 99014863113397486) (.w4 302940680198489938 177125617411496170 214704661386560094 356143281778790174)) (.seq (.w4 29213738623117226 110446911566185598 163612911744125381 48907778376796598) (.w4 182860426462565766 336575200420891090 350936170774338710 224412580516504207))) (.seq (.seq (.w4 311244191796331051 77341951363884970 72270128570108326 280423832991113870) (.w4 84379367829348994 164598692637383338 226096658404154174 103801068207803458)) (.seq (.w4 43989383917411618 70431038964666 284227941324358850 299279027276423630) (.seq (.w4 86350890960093458 332636191458923642 135886187651728030 356143281778659098) (.w4 323494568190218106 350929595293181866 145171554760303855 8655460989213214))))) (.seq (.seq (.seq (.w4 351850326334522 18085366619248078 16399123615646582 304488788296925202) (.w4 288310582794853138 24146278501523050 347136555155792662 231587696891336898)) (.seq (.w4 227364575811413898 323492721534117622 276514648339326890 102111874937461157) (.w4 240420444438209122 284649050208932266 48915187404055038 44690077727002970))) (.seq (.seq (.w4 105202292783259038 272259903226052626 136166636281602050 357265312008834850) (.w4 350935866022104958 82690672721988558 159149783544300206 276665586320998694)) (.seq (.w4 223422191084840097 250020159107826978 321100832495442134 136167662578376510) (.seq (.w4 9651227668975394 346717421075012370 294916289697218562 104783215721521394) (.w4 231583831521042894 151049880177682166 245241891927564846 104789769797176386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 19608337433428242 240318059796430866 348677915734909262 48915809979670426) (.w4 153195945377469838 266776651840164186 276619827846387150 249183121471768878)) (.seq (.w4 231587696891333582 309697101715810186 21891618291655658 337954332760024822) (.w4 136308400139870698 305516612636711350 245342545410593009 161779823801598486))) (.seq (.seq (.w4 102529457361717198 105349318102419194 84797044716675546 3450003413469526) (.w4 175008572163948746 19638894727593990 64247619093463554 636525163907194)) (.seq (.w4 234964468992647438 301397691735286002 103794398048232358 296612629955549626) (.w4 102949767164273102 135749745138147818 136308412979678998 139411350728284598)))) (.seq (.seq (.seq (.w4 227372315513786238 276524131728163438 310404912272184781 82689465833822970) (.w4 309697101818043114 167726537036732734 234228759354218305 224835359847682470)) (.seq (.w4 309279514947950474 198230459899123206 209495278557922874 31457949218442158) (.w4 10774352812639050 296604770184790030 167699031936016058 159669796850174358))) (.seq (.seq (.w4 356143281778790162 103664063249457762 332643763249158462 25833447831346866) (.w4 237497769565160754 90996851718954502 63122256127133962 135748847622883154)) (.seq (.w4 21887877369239990 9643659978417390 249180840813733770 274620470158238698) (.seq (.w4 309695327967714042 242427928258484542 240702949957241238 101261411284881606) (.w4 88884827292109798 81280669313998930 266777381994694014 218219469507338698)))))) (.seq (.seq (.seq (.seq (.w4 242426768370895150 309697101683563434 21891618291655658 9649569853416686) (.w4 136308400299774622 274620470152337846 281835073307872170 159669912577841558)) (.seq (.w4 197921566839475986 259317203984780030 180609296709261630 184726494066313134) (.w4 58337954739199482 48907782650922514 139402829680940514 56227261772140414))) (.seq (.seq (.w4 285069294441175802 65937181946747414 48914517270275218 76293938675770) (.w4 349382243161809882 139405355116993174 102952610417287778 56227261787480526)) (.seq (.w4 9649569811733242 350935994709643026 259872543364646831 29625638837888254) (.seq (.w4 492591957869586 2462976913244182 292248565019639886 310398641640773878) (.w4 334610450308864762 9647959259420530 135751458931413662 309703711756324642))))) (.seq (.seq (.seq (.w4 227364576014181354 291934887776813678 102114391661808382 227370863845247906) (.w4 170405312339453686 156289197998413993 105905915866054666 9085928451809550)) (.seq (.w4 242430049804163490 350935994681727914 357268898111235050 356146365646963374) (.w4 247772954865606323 77201292158114366 102677346071546782 44685572211023422))) (.seq (.seq (.w4 279293565002515574 136308412948094978 24143418061035958 105912006212912466) (.w4 272961503496832194 21895582515013482 276485588573431542 140531374137910510)) (.seq (.w4 214563786672246678 67486329418093398 104785096702887770 139545474202150794) (.seq (.w4 309702187039001474 272648307069356886 39627479249519542 100277189480195055) (.w4 5118599570982 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1686,318541684438049772510808999248490484465758),(138,38884077218865031104898150266624376971),(1310,61964827741094929613701148),(1130,343044673413728768452233726567275800297502),(446,2942744668795742250016461531882555825150268972617876766752),(1550,623994626251446577229947330717),(2205,319901982833925726430101352067902726086670),(1842,39216688520812842309004034096386637963),(1988,42373889006626429966239440472640684171),(2363,1135017066924843025),(1210,5111763975228797919336464108453948),(1964,9298244490621443244157),(1444,76169706035991836923002910),(1072,41875428508207086993515858741685379228),(2299,7484833104217504681280178055766045),(1191,23295492577816402053568255611608468722944746545278)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 309702186926936733 266597106171186006 222154888039041966 247769445821125278) (.w4 233563738511443038 103094816669374710 42861868831020690 230890683956136898)) (.seq (.w4 222295531025934070 47927950247929770 356146365695858870 48908289632409235) (.w4 233563051189017386 139827443031020002 231587692567400342 239327330955765494))) (.seq (.seq (.w4 65485876596769834 71994692280326386 105771350277687074 136167954682421102) (.w4 47931824497695158 199678104129837714 43426339185171241 199643241879636954)) (.seq (.w4 88740937322006266 74241591429368186 136028797643065098 227365671027936162) (.w4 321093724514356162 37366917720643766 136172318224876662 277607910635015970)))) (.seq (.seq (.seq (.w4 24145565285154818 223994422434139926 191474845496679483 225534400015701802) (.w4 233554517234092990 103800759145923678 175017647628688442 40180555144043474)) (.seq (.w4 222866765683294722 239325243557610354 236377697951353794 301397691765825538) (.w4 47927318961127682 223984449561893046 350935994709643038 103663032285996938))) (.seq (.seq (.w4 357272265552233070 11339978749419187 158129131662550354 192746770136370018) (.w4 48912747616344298 187820232173880950 51867955838911134 230890683979859514)) (.seq (.w4 309697097622686550 102819444764907838 222304735097063830 253087660209677550) (.seq (.w4 46803179991007234 23574287444021802 222859322730944682 199216395252994394) (.w4 218222763810168010 106334776917828450 139411350728284598 103663869963079550)))))) (.seq (.seq (.seq (.seq (.w4 323493554528387694 212031929291577518 336292656012628219 265783831278321674) (.w4 236343691313880894 286481167196427906 102247797773240190 193871523104621942)) (.seq (.w4 105208829756904846 227370863611156918 239324857107162870 105064793615966354) (.w4 274233693226504086 31314101937832894 16543781510684942 21751408911524490))) (.seq (.seq (.w4 61720185639608686 256921067591109410 231589170033528886 227370863643397026) (.w4 65942602368621202 67489550619314638 105908170655991158 42855710017395818)) (.seq (.w4 102815519224825170 23574287674449586 152918073915673474 323485785161930634) (.w4 244644750937106346 233554547255083526 257197766570082954 147422521207620414)))) (.seq (.seq (.seq (.w4 231587692731506890 104359989595808354 48908289626275998 37513238746174862) (.w4 152918073633473730 102818886605801878 24850429617708722 103659630873608862)) (.seq (.w4 357271986499158638 66644520125767883 102252878666996838 102956411349180618) (.w4 91692868170615702 219483323758740854 222577800310228010 332639837709078778))) (.seq (.seq (.w4 357271986429823850 23574287674444738 21887842880137098 232432455903454966) (.w4 70384038511726 103794776010064714 104786127576047818 24850429741958482)) (.seq (.w4 103659630873608862 152918073915671150 77345168279577838 222154660185709118) (.seq (.w4 282952722650438846 222719650376256426 225541435306615150 58344702008164618) (.w4 5566687965807982 239325243761429422 24850429617702082 136308412950184606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 21887843009501622 323493554528389994 212024168308611246 332637720417076562) (.w4 48908288597010314 76921578194017618 279899095280064830 169799786156071889)) (.seq (.w4 266072899760101834 243554249052595550 222154913739512222 350935994709643038) (.w4 310828339308365138 350933258903161378 314515449431658362 13159103516975869))) (.seq (.seq (.w4 29626149684838418 188905318088643002 83955828302878118 49048515866331906) (.w4 74241282181760378 236339374906609530 103094812430501778 314486870602225058)) (.seq (.w4 184719836977764618 233555530574798330 284926212923131246 242991298863505170) (.w4 47930127981413950 86348919616641206 227371563800272562 356139411906694018)))) (.seq (.seq (.seq (.w4 323494568190218106 280807142908962730 332675305478231598 238348830217673761) (.w4 249184448458984230 136167662628441038 348263786478636834 237919359254337974)) (.seq (.w4 356143479442580718 21892253915358966 45957495767672746 324196413188412466) (.w4 24709580583143106 231587696913222486 248201270516851298 243979304803051434))) (.seq (.seq (.w4 332668906189036158 249323627006467241 239753937355084014 65937774868763454) (.w4 30188403881083250 211117015500150 238485599106039810 2040760155311042)) (.seq (.w4 317858806485945262 10354043306058894 290704185273686634 348262197279530410) (.seq (.w4 136309130238961546 227509415079251742 21894830810531398 249182562043668214) (.w4 268607793808087982 82269864479227962 198230257780068202 60877203663160954)))))) (.seq (.seq (.seq (.seq (.w4 227510304017549718 159669796847688130 323494568275939090 348265817940895478) (.w4 238064743897311114 271138379101733486 238631039632875702 323495985726298550)) (.seq (.w4 348290767396480938 322364416151460781 356143474935005850 306181486392318862) (.w4 357271986460763818 170398582220458838 261003446738551613 158128160999939006))) (.seq (.seq (.w4 224411807362259578 58196444106129886 198234484167089070 86344160707155590) (.w4 306181486329269098 231586653317301698 309697097622686626 238068364558672874)) (.seq (.w4 350939555322331758 329826445216748267 82690672721995510 275637560238711967) (.seq (.w4 105904962317779138 238339724920823998 237926098046887070 304492494864846718) (.w4 242427928147335954 268042155184301738 238068171385667858 21892253915353834))))) (.seq (.seq (.seq (.w4 168681229831350186 79901451296666 48909466438802038 286475927131594554) (.w4 266774989615471858 218221389455627726 242422847260002710 243835878573022122)) (.seq (.w4 348261853613588754 309693511224466030 231587692770824062 21930766917510902) (.w4 88038533936912513 162203191687187238 256218677265241530 91974411886600882))) (.seq (.seq (.w4 80293294840547934 49048524418385274 53693003272357374 51588619620912066) (.w4 223564036453631698 136171635538467242 227083062382762422 106338040889157366)) (.seq (.w4 315289807229491358 271981748486996058 225672667808596878 61009707644559106) (.seq (.w4 216956572872018802 51583521457774862 160371122001880870 135886917876914370) (.w4 357272823906635550 29854558 0 0))))))))
def a6 : List (Nat × Nat) := [(2389,344185113764187673376296648735),(1559,299471580823310561914518944882759047798812),(2234,9408897936217668542639),(98,436950475733931208693382624440207469174809),(2343,631422266118133902662952149104),(155,16913072272),(616,5111763968881752781814885891137566),(227,23021338332685210187262213919222600864646721658910)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 356136933719999085 31041701141776802 277611698725136166 55524154036651730) (.w4 345446167678886934 231587684133833666 104359972536919798 221735158083289758)) (.seq (.w4 107033507973628526 282364218580601638 298440894429332922 82967874306909942) (.w4 196682333570171502 315607049695733338 350931991975894606 21891446259263402))) (.seq (.seq (.w4 216921286495373730 91694706598807994 48907778626494570 153202241690867078) (.w4 102397391290834334 221735158078445878 82972353755025274 107179759139258990)) (.seq (.w4 231593362129102110 310827073142204150 315611847210372034 86768915866125198) (.w4 356136933787379446 223572076838291875 346573316083390850 357272982834190530)))) (.seq (.seq (.seq (.w4 81278500206977803 195415499468900738 325738555511477686 195594178822606622) (.w4 174870871229145081 159677377373999342 104789769797177114 229895441017146262)) (.seq (.w4 84905227450253326 85641362356770270 195419970568127858 174872082575459830) (.w4 29344468882492262 31314097601839470 51589375788917610 24710190259570386))) (.seq (.seq (.w4 136166636196665774 227083062382762422 356136933787379446 105905627931938682) (.w4 177264133615617218 195560493504862734 184156341648952166 279293565006447862)) (.seq (.w4 231587696891339942 23580459324614570 37508003122972978 346573068067210962) (.seq (.w4 32027410319222566 350929595413105058 105203001452043839 195591558722426254) (.w4 94510448323401109 49048524460198546 84375184515598814 105765320087639382)))))) (.seq (.seq (.seq (.seq (.w4 188528562486576222 272397716013127094 139407412241049514 139544451940419890) (.w4 42855710114388626 51582164257408338 272971120028490106 356138862160323338)) (.seq (.w4 45501707420631662 46100162603451550 272689155102940034 6827110554731742) (.w4 229051024818765826 37513844539989566 42865326289397370 23584239016156750))) (.seq (.seq (.w4 86774293366899598 42995305074828043 16256642615153362 315610825083912894) (.w4 350935994604652962 21887804360697738 54256743734479267 227503874405376378)) (.seq (.w4 231867548300805562 102397425800649130 21891446487062838 310824170056098571) (.seq (.w4 63545619631116546 187815670772729330 160377310848157114 350935857476475758) (.w4 139545474075921358 21894310980688810 51586287667022239 177859532887623378))))) (.seq (.seq (.seq (.w4 245097078496631473 48914792273093294 19638804715871646 321092599108012994) (.w4 136308413121502778 139547986636773814 356136950947322794 100421624862415170)) (.seq (.w4 350939830008881930 202037355669390223 49049628240971538 10070502427007250) (.w4 246649391187168114 357272982698267582 221735158078445878 315606349752110974))) (.seq (.seq (.w4 74808521830400622 256917781966423894 141940682691125890 61433487974670170) (.w4 227083062381710242 139401150289880822 312332649443430270 240451491450524218)) (.seq (.w4 245103821595284878 196407306370224386 266064223981863454 227643671490403578) (.seq (.w4 136308413068543282 350935857475426742 139545474075921358 203190416757693354) (.w4 227508349877295525 86624901401484130 86661756628968202 317153426879614941))))))) (.seq (.seq (.seq (.seq (.seq (.w4 77055585259037610 350935981750421930 43983620083852203 80111889351806) (.w4 268746199339967370 321240552067374362 61433487795094866 245805099583472078)) (.seq (.w4 265930495996795090 350935994709643038 86765329771210634 44685485364578718) (.w4 634338792113194 136172318477853606 47921851587563298 172755277721019923))) (.seq (.seq (.w4 233699253030420850 25131221726204062 55100232346830254 231585888718231350) (.w4 198373744097306506 187815670761196374 51587219623839302 350929595414155726)) (.seq (.w4 158962995542134807 262133830834263930 167555227914020590 103090517520617494) (.w4 47922689075258898 16255916703811142 247071913009420622 136166636212000962)))) (.seq (.seq (.seq (.w4 357272982820425506 86775371092400438 59290090010380702 205021060662761154) (.w4 230459653738665937 53270778054641010 87052392244775774 51200191376197050)) (.seq (.w4 70383966295725 35677973512130766 281412719337079786 47921610876197302) (.w4 172473802731065551 204320302327988594 198370990980666757 204287686524339882))) (.seq (.seq (.w4 151366400871438798 102106609232058882 16262135702165942 10069638916938182) (.w4 357264757958190610 87052392248453002 320111838990239162 317197823902161206)) (.seq (.w4 31181005344678157 15129737412411394 195843308402053338 188525014765995050) (.seq (.w4 317155089168537014 82827136818551222 47928199545815726 51582946110413242) (.w4 227089706499376850 86767305450259054 71007845270398858 262828756345751450)))))) (.seq (.seq (.seq (.seq (.w4 59885637569287954 203015474132748542 209072760985290270 226385928825799370) (.w4 232153559025123614 61433487853688514 227083062382765962 86626572256871022)) (.seq (.w4 205023758128582522 234407733731989013 102113158988497846 21894448477309234) (.w4 246649391371059886 86630983180815218 350939795961481634 56789077822972727))) (.seq (.seq (.w4 102110801095755258 227504677726128990 29344150878848815 492587812331786) (.w4 71728142418346 33426457319638234 136308412979415894 16262135627058082)) (.seq (.w4 47927091448448042 12601156140898742 15419836710720294 31455784278097930) (.seq (.w4 64676029360840974 317155162154015182 320108085229197750 227931889344122902) (.w4 103091672870355406 86767305338856978 317197824213460906 145177872685929309))))) (.seq (.seq (.seq (.w4 160797921423068114 40468244884032358 309553460711588382 33425164221874190) (.w4 265783831271113718 136308412948094782 227502886533667254 356137677046356834)) (.seq (.w4 13159395530409883 44544542493836310 42724073401024514 136167662574830518) (.w4 42752244266503970 84375184735541849 335735156232493746 31032631214801270))) (.seq (.seq (.w4 234399590655656830 195838188801039234 27516268573688874 135744423812858570) (.w4 82831079392743198 24137147418480662 229472971044363106 10069621788443986)) (.seq (.w4 86767305338856978 204995020531115946 194994403753894711 48908834935870862) (.seq (.w4 139402120795850098 172474176536217975 352314296959814 297731116570050574) (.w4 105907560912721682 227083135280160238 193562930 0))))))))
def a7 : List (Nat × Nat) := [(1389,4471646539204132231025274758695019635966476318),(616,76169706117063227285659678),(2242,9298244492823418585118),(1263,42374254129619422062062559895274897437),(227,76171218979787795533652124),(615,76171218867180759466090526),(2282,347125402934845475175408165476289430954014),(2274,76169853808119304959270942),(2436,343030548621788231103703234267580717056029),(1029,76170591677882253341335582),(363,23295492545144475708282116288361697196909345374238),(1075,28913528472775993704598425918211694621),(1451,2231226007347170408143418174849029),(1456,5172638431163686953592318943543325),(459,4746640982236517399056981670609035),(303,103673768033096993721924859711843130437220394697118784451802021917),(2253,5172638431163686940073823480037405),(605,992904989161965062204713033867),(1476,17431757069825405622072048546802450894547112384913168306957150697298105058946092282014392385150320654)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 21894448535900181 16262135834280622 342907197512554874 86767305314343342) (.w4 138840652887959466 42262773798478646 145176042889907158 175016436340163650)) (.seq (.w4 182189585899396942 17945290465808190 19071164514899614 309553460728103830) (.w4 351863048306702 35818766708966326 136172108018418674 47921851587563298))) (.seq (.seq (.w4 100285367016260847 192602467821226334 492583368992070 42722913748452210) (.w4 233139211015759478 105906104778557814 207799668233929966 225822978870153066)) (.seq (.w4 47931579568816414 246649507333734862 102108314315331962 231587696891334418) (.w4 86775371283507114 320111839010163102 205030204598846062 208507242751531593)))) (.seq (.seq (.seq (.w4 71861464138090 261003403973563926 227503874399339226 102112063846685334) (.w4 227083062381713846 317197823902156218 335736839792698717 266072899717240254)) (.seq (.w4 102113047428668666 231587696891334418 268780374130754222 151369403087656381) (.w4 198937553166735910 226242455398454790 227924858710464854 51587219627641686))) (.seq (.seq (.w4 317162394705921362 144891772040971986 86767305421554286 151409221839824810) (.w4 350513876743952953 336157544878379674 232153477312611910 227083053601071518)) (.seq (.w4 10064192901808814 204986026838140434 320108085266549042 350939830069299614) (.seq (.w4 198373957817575306 226237194222765638 102105831959894358 21886253756262282) (.w4 236197159917004534 56506877001011866 302803790958369070 342907197608890434)))))) (.seq (.seq (.seq (.seq (.w4 102106922603062070 350935857476478858 144891771930741154 317193370021077898) (.w4 231449858403016149 350935183129254266 11300440214808458 13023953602019662)) (.seq (.w4 167555184836674126 48913434960661346 47926846603597334 16262122772301242) (.w4 223711345434106058 144891772040976766 102107695729812362 104786127575912890))) (.seq (.seq (.w4 227083062382765962 358355478972662382 245800559890733214 356146924031777154) (.w4 358423866431711146 201193385966377185 237645078197766550 226943450045159814)) (.seq (.w4 102397391527027282 51591192427174198 358433908022116974 231698723036797769) (.seq (.w4 309136836198471702 183032228528595722 350929595129472938 42995305074829259) (.w4 24699925548831442 23574991834913206 42855710017362943 321939639673232770))))) (.seq (.seq (.seq (.w4 350936621861903194 102809403206346666 315649870468286882 319270184268665069) (.w4 261007784719089666 237074539028480730 96341556317722162 48908104759314482)) (.seq (.w4 317442959366489458 229761025713838402 102819638233734534 350930638778860986) (.w4 152319893424112978 331654031244204894 309136818936947102 358397645766862822))) (.seq (.seq (.w4 102397391241283130 86775371092400438 153202241800546251 231308829065027618) (.w4 82828270487021302 167238067073386902 152495315882544090 245102309795894626)) (.seq (.w4 211125576733498 297738525388505986 19070954059531490 194147367431635306) (.seq (.w4 48912932324581382 58338925395772798 242991513836127882 315611344778888766) (.w4 86349194451158354 358395068755155322 231586185031783506 21891609701721994))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49049846229870326 143910157356442290 91412016146093370 163045872835955174) (.w4 239749375943838646 30619708988660306 492789543800666 15552452388527650)) (.seq (.w4 297735531979145570 231868244259831826 235673185889099370 301248871056484142) (.w4 83106266622526126 265930495989717834 356143281778790174 21891609464350634))) (.seq (.seq (.w4 293059829659936502 28223271901137842 214701848450375578 29204177775166690) (.w4 281264353662016010 136166666330121330 227784344525803298 21895582421420338)) (.seq (.w4 24850936533162922 301259303406348170 202173634912485827 49049628240971854) (.w4 356139412123492286 221734440818907446 334294492265120366 254667755890091782)))) (.seq (.seq (.seq (.w4 352906057634611650 301249262024730358 356138862153632662 9077725070534447) (.w4 356146924112779646 48911965142616482 82974037436600170 104786312339332010)) (.seq (.w4 227083062382765962 356664464448881262 138839183723005710 304346328325101050) (.w4 249181802907768270 82828270568675486 231593581080255559 294503864235828982))) (.seq (.seq (.w4 53553309676409342 350935857476478858 194121169127278314 48908873695564258) (.w4 231731582543667378 105483230783282246 304915132341361310 277607854858109798)) (.seq (.w4 271412261331993450 12455742342627330 642404864953190 273955526308600730) (.seq (.w4 9085829637021442 136167666797191542 357272823906635554 301251735613541214) (.w4 227794493341640494 310829163711924642 139545474196246466 259171106402117099)))))) (.seq (.seq (.seq (.seq (.w4 249178207856300502 76636399705885354 316590970833148470 103099476678222510) (.w4 55522444675974510 318848521795736974 196409707184199126 100419129529933214)) (.seq (.w4 231587692596105658 82828270568679306 21891446492960962 350935870236597162) (.w4 71307419229599 227649929256705070 223710379162666290 25550805555812546))) (.seq (.seq (.w4 357272982931577270 301251241692302174 78839508215598 102675769527438258) (.w4 273955526308602126 302797442791841294 15840485994076550 231587684160186158)) (.seq (.w4 102397425884669686 223535510412395118 244788447540224878 65942434899755614) (.seq (.w4 285347231223449322 357269632861939446 65900813200333054 224554636472027902) (.w4 21329084845329186 85225240276701462 349667347157553002 350935857475423138))))) (.seq (.seq (.seq (.w4 357269632607390670 15872410545357422 135886917900638509 240986061566319030) (.w4 182895528155089246 356137848600469406 246362874215864630 161041472747415466)) (.seq (.w4 85081852763116966 271837059406563658 229052600922734810 78840890067890) (.w4 13300639971875270 642404956179302 327850506810628754 270717357352099434))) (.seq (.seq (.w4 301389608567773754 136167666797192046 357272823906635554 139401944672701278) (.w4 356138862411065134 290412410685006703 35817701524439694 104363799043834866)) (.seq (.w4 160933925970543155 168815220987199874 42995472574382910 316457212856172546) (.seq (.w4 136307442212347378 227784404537252278 44798676797167950 259591210191618070) (.w4 31033395816497970 29344150878847795 44121217631985930 851))))))))
def a8 : List (Nat × Nat) := [(300,113643749955258445145505848),(1909,345768758293110113189446866477451502141469),(1791,236859625248980937405755742574617645252624),(616,1135017068938108958),(2426,77077913389534763688640699),(682,42540468476324370111104459846374744176),(2140,9298059828743069737072),(2507,505139988739585451537432322079),(605,735059099157709560177757207833808982646830),(2267,9298059828743069736989),(140,483221233661375791169482111648713354199063),(2088,430845148455738904952084750367),(204,5731465761365895823402389502533395969032323103),(212,3243045684444283843928268194673886055372579644289644306471)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 7959521467630833 284789465440262686 104779938410076378 106330314241415478) (.w4 8384783539307858 136167679903596638 25544311711144374 356136710564157770)) (.seq (.w4 350929874531588990 148407967305079955 68192318988164306 261286304884922934) (.w4 257341686493289274 53556530682464314 48909487922153298 3308278285279502))) (.seq (.seq (.w4 82830942042521838 25544522336639170 356136710564157770 251400193322981698) (.w4 257202911821763502 29206226563829534 39478065964712962 47928070499666894)) (.seq (.w4 235102616630104767 15416018553471334 253968495488500062 3729811884416130) (.w4 104779934202527758 3771679241866094 100278348978525549 289151979542219438)))) (.seq (.seq (.seq (.w4 234545378927642578 81137732840005402 71571255609722370 356143419162167186) (.w4 357268919586068790 71609150386936130 285065996765566533 71571247192152318)) (.seq (.w4 245235187284515034 247771576074699434 36100370638636126 257338499617063742) (.w4 139401944751345442 357268919642820478 223709180575819566 293938471474891714))) (.seq (.seq (.w4 25544350417361230 356138862427707774 257382875534137782 192604421905520313) (.w4 103098184077482506 3737027483339190 104498317441303926 168820542370160906)) (.seq (.w4 29204130530526434 73579232690538 329967006740710694 257348700396657054) (.seq (.w4 269589601857897514 227924858733926614 229615739863767370 47931884712696002) (.w4 136308413133556686 357272982702332342 102960182253263158 5565312602311074)))))) (.seq (.seq (.seq (.seq (.w4 35262736191921982 136308412874163058 164422754547472822 225955534568621558) (.w4 290412093087224046 244531405676550378 317021146140449662 227087005092093314)) (.seq (.w4 301250485969814230 221742815925963066 70950724108910 86775530007762558) (.w4 5559810797315830 272717252800093766 225959056269972649 211477999985446))) (.seq (.seq (.w4 159667563251965510 104786127576043286 83114680309061942 21891446492962182) (.w4 23579711905006398 151792525909239542 248613187975709398 319160087277283118)) (.seq (.w4 318849844529799177 47790580215521974 83116355388376370 313211948534930822) (.w4 72555854564665078 271417265008742446 9359899832949014 318849101665337350)))) (.seq (.seq (.seq (.w4 278313303249066494 105912547087024514 19070868347234094 136164239579480066) (.w4 227083062265712418 227794493341633386 83114680309057954 221742816005135750)) (.seq (.w4 329934627801602890 237073727423192346 357815915976250 281412719045315502) (.w4 356143281778790174 357272823938613870 71307419227707 237079340976512046))) (.seq (.seq (.w4 318846425880136486 200202309379891910 91552568784003762 242984770487126482) (.w4 227511837516695102 83112253923465662 231591652658317026 21891609464350634)) (.seq (.w4 25553047609747190 352937084482561930 136171369075905401 42328098888159010) (.seq (.w4 249178255285886033 82830160399866963 255093949906885142 175432519828310962) (.w4 107172467157963558 20196441869976754 22452283252343346 290414953293487566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356277215933432242 43002859687837714 299420090988563374 281412719307465782) (.w4 357269181685632798 25553047609737838 104367617375803722 36100138590994794)) (.seq (.w4 71710959141934 86775530007762558 152355822681433846 216951071119318778) (.w4 159671458888098230 356146923999792918 196402302568834986 249181802705389862))) (.seq (.seq (.w4 152387773997189430 31184273630241037 139269667509076618 234963764477887018) (.w4 303648383407429914 271417024642224362 103804817616601434 13589661074264282)) (.seq (.w4 241295735996357530 70499758441322 135886917669426814 357269181685632798) (.w4 350929595292912478 356136994100284266 202637568570890570 8233991351376933)))) (.seq (.seq (.seq (.w4 271557173649936170 102953632534568430 77925951275734 35536226555200490) (.w4 66079229392625191 225679694558466378 350935857476475758 201360829409073310)) (.seq (.w4 201327612148260797 290414953293484270 21891609584664810 356136993915610870) (.w4 341470476378642762 247073497980668034 221736171696629494 86352144239002222))) (.seq (.seq (.w4 212453088402056950 104507281310552302 350935994709250490 301258800895174538) (.w4 82972353831577514 96060874861937262 255091063558707562 341507252977606038)) (.seq (.w4 201328110398934834 136311024425175350 247630821577920382 35817710118306038) (.seq (.w4 106187510853468522 241302711136625954 102387607258071918 86770844438568322) (.w4 301259303541221258 194113124653541290 317716660440728942 86344165171729734)))))) (.seq (.seq (.seq (.seq (.w4 105202215512250810 21895582540569986 30933246000177522 86349069927391689) (.w4 82973848503781090 102397425759493034 139551929225648438 334468591832703259)) (.seq (.w4 136164853776845786 21895582540569014 324621223013354414 357272982704555314) (.w4 191615870705276302 350930643279743382 194996704885572206 303229615564596514))) (.seq (.seq (.w4 271559724755131198 105202296936275746 85084614427082754 58338925226690890) (.w4 191623786487549802 227503865992123986 237642320809363862 202592557331456282)) (.seq (.w4 356146924112777082 102811383111296938 310828262082716018 86349216096522498) (.seq (.w4 229902330252560690 352906263887158106 301249262024730358 240591632137889583) (.w4 87751170555183110 141233284529194202 195704142752453710 297740363703458686))))) (.seq (.seq (.seq (.w4 31040611588969254 168814619440906666 37508003210006302 227790580617780718) (.w4 265925376396165846 49049714099169194 313072035425493822 231871955160599402)) (.seq (.w4 356138862459166882 9368703613118198 68194505041979130 297740363703456310) (.w4 14989489875129126 136308412979548602 102950140932069814 56231578334200534))) (.seq (.seq (.w4 313072035416316666 350936003384511338 71714496271194918 49335681815349490) (.w4 234118605218190690 9365938802729018 147284987987689578 29204130529608798)) (.seq (.w4 244542099813368170 94789251947627178 49048507242973434 227511837516695102) (.seq (.w4 265930560497714914 21891609701715746 47924359913343850 16263406949829570) (.w4 25552824387836238 350935994914376098 186977038914004782 291610682))))))))
def a9 : List (Nat × Nat) := [(1199,702363576804430837176661738506751909789701),(733,716013917492789902376698368195907199295502),(26,4014569718435050224322352922482634579306086431),(2140,1135017068938363005),(2257,71334925315444177997373585),(1569,195015693407414248999477630139064264478424337462487335171653337148),(2507,1135017068938109040),(2255,9298077857436438339631),(2224,320305991810399453423578653120824624936131054879735836)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 225676851359720129 105063681129520634 58337628365456178 48913834259842546) (.w4 31041418961821966 136308413010214914 47924252278987062 227924858711245866)) (.seq (.w4 139548287096789322 242984989696795454 86775431475305326 301259496925898634) (.w4 164031623859441563 49194884042397358 105203284918346154 348967688425907490))) (.seq (.seq (.w4 231587696793427974 227502818126538634 313113142806382142 105210161267415645) (.w4 289569652362119058 58341923114386798 303227777249248906 103090496038705422)) (.seq (.w4 39340622909341802 71259983512674 140527114643382978 247071603674782458) (.w4 21891609701715746 47924359913343850 16263406949829570 25552824387836238)))) (.seq (.seq (.seq (.w4 350935994914376098 240700579353929518 273525883679089006 237362014014740770) (.w4 105208829594895154 288449477743150446 136168671797117810 102956402994384674)) (.seq (.w4 37509772654218090 227790580617780718 356138862154293410 62005633577851318) (.w4 140529017105615154 208472557793911614 163194002016904166 102397391247580666))) (.seq (.seq (.w4 82825904157038902 163223491213722222 276063930091772417 54822773062832638) (.w4 86907037668280786 58627370935453046 173037946958190066 74670251902530)) (.seq (.w4 48908873779844494 104507281122988574 61997391289193150 105906104891805594) (.seq (.w4 227924858733927918 357269181582481738 86775371092400438 356146983958290802) (.w4 17530164797154111 268457044872206638 350935994709516090 3307586550045058)))))) (.seq (.seq (.seq (.seq (.w4 85216572833963471 102254566544966778 176703817533955534 102393590274133790) (.w4 61998108795148598 246363608348821810 24843351626950570 58337323163527050)) (.seq (.w4 180218582428455839 102819444956007262 169347883697243666 12742242481151450) (.w4 49190421666922498 105207197633545582 37513844278499422 350929685588937666))) (.seq (.seq (.w4 102811383186787234 356146983958285262 21887207085248378 229764852743997846) (.w4 220857697287349054 105202296936275746 85084614427082754 106052730530236746)) (.seq (.w4 270014567427671674 232148203107849810 350935857308311966 356146983958285162) (.w4 86343117031149434 317440416852286298 214986719543402866 175438897955936558)))) (.seq (.seq (.seq (.w4 234682461398833858 43988576417949418 4292882120639614 73579514627442) (.w4 288447407494727294 232147979757886970 163194813864681886 176699105665680030)) (.seq (.w4 246362865376233878 106328635184454018 86773855044314926 231587696891335098) (.w4 21891609701721994 100422366669154038 231168877380835922 33425319139939346))) (.seq (.seq (.w4 32588698143361966 227090806091744114 83108134769335022 357272823938613870) (.w4 141660632819139778 231163199675802530 321374056813236902 245806353579051970)) (.seq (.w4 21895548069685154 357272823938615714 7393688788900050 36804217090408466) (.seq (.w4 232290456716252274 261991920838844306 13722852187767834 47928182280621854) (.w4 65938281683386759 104643418791649711 143627484021461590 67210717202026474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 224696658006836898 325460190135785982 46101322207141998 311388747470145234) (.w4 37513844278501646 272965330246241218 242567999911565750 357270229551089086)) (.seq (.w4 39477073834216398 223571307823038466 350939795709561730 105062169530376303) (.w4 336862611121571182 102672187567315538 9085649195180970 265792545758055282))) (.seq (.seq (.w4 136308412979415894 227368342463125942 357270229551089086 321374473418769070) (.w4 356138862227036370 321277415963698934 155586927789021693 336862074046317934)) (.seq (.w4 76774024336581538 227086992264464082 21886258065643838 47924359965515142) (.w4 223561919011816546 350939795709561730 37509772881631678 336900170607565458)))) (.seq (.seq (.seq (.w4 317996589111644773 225964154596956398 104789769797177786 29203611134535562) (.w4 244533600393798863 325460190188476926 102529161088797610 633870763893966)) (.seq (.w4 235673722796836986 239334379233149186 231874815426888746 13721907298902126) (.w4 24146286909785426 136308413100660946 227090840567486902 86766240197446530))) (.seq (.seq (.w4 301926905546221302 320953351921665538 82971636464162334 237644902281190314) (.w4 51728429679450306 139541887898552738 249182780884493230 48909487941296234)) (.seq (.w4 231584484397621518 242567999911562146 103101078656977814 272963590926960338) (.seq (.w4 350938734848969122 187787179018355310 231305195622566654 277609821963094962) (.w4 61440097727348930 272963590926961522 104786127575781138 242567999911562078)))))) (.seq (.seq (.seq (.seq (.w4 104367557197235646 49753230053540510 193135203549914030 67204871650090578) (.w4 291960677700412758 223281002612857254 104357567068839366 103660090435111842)) (.seq (.w4 86772064274028862 49795694193476206 270710051451246133 306176937808696498) (.w4 102112587928511802 357272982702332342 242564224635308894 21895389021013438))) (.seq (.seq (.w4 351183403251863422 216950070510158774 231445945707470106 337982055555994026) (.w4 102393590274133790 350931575109523766 356136951169352302 245627529363398086)) (.seq (.w4 279016840549696022 136026929518419866 350935866065361334 284677422515297006) (.w4 236796568747711661 168260972640541114 48906494160734794 31319822955905034)))) (.seq (.seq (.seq (.w4 297733289811182126 273955526308593682 301389608590450690 24144663390262206) (.w4 356143281778790174 51728429558470966 321374722853636514 101266791768229254)) (.seq (.w4 40890723828179382 120967541362072118 118293563482770766 117026938971164634) (.w4 115619589856234898 114352982524497326 113227134156475850 112101277197995514))) (.seq (.seq (.w4 111538370263060002 110271767157083722 109427389470543470 108442265706106518) (.w4 133211496787021502 133635491616590846 14007754615883018 122796738107610494)) (.seq (.w4 133770993633926278 141936241861925738 133919840084624370 159669796750958398) (.seq (.w4 227083212598742806 242567999796612882 136167774266262974 109849769467121310) (.w4 230749383670832042 241298222718845050 25833294130119530 3539))))))))
def a10 : List (Nat × Nat) := [(616,138551888298109),(2280,70729835193806613373919371),(97,10425782505209994152402545579245597),(2155,1337047786611382632230023364748),(2283,1135019269706449021),(353,9298059818845384605755),(1905,9298059818845384605725),(884,31583683610193662983080156507008961520029012318100057063308337349060188511553507599450117)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 334332772118762617 231590351262655646 223001077982635766 253084988427675562) (.w4 196402311394429850 74167741391778 46796003248774394 82831616443884830)) (.seq (.w4 223004179061610710 136308412899335622 357272982702332342 227364575892933470) (.w4 21887327512504054 214520636269596542 49192036471736402 225674424630322082))) (.seq (.seq (.w4 356139412180898254 350935865945171882 165685496330525422 265225202289672890) (.w4 103092110800525586 3450355611935650 167971530524393478 29204263677792790)) (.seq (.w4 37507848464302274 159675010640972738 350935994709643038 103653828373842850) (.w4 49752164869278114 273006411473947542 150951159054542017 231590587555448238)))) (.seq (.seq (.seq (.w4 227364537358420898 222999218392344310 327995920486606762 154883107028797310) (.w4 105201442353517958 297731649333434574 31041418979777786 227087004956819694)) (.seq (.w4 24843351461141230 103094468953581450 223001078186189238 42900652371158774) (.w4 40469877119849061 303642438944228158 105906104895081330 82828618272679254))) (.seq (.seq (.w4 136164239645022402 104789769797177122 86767824834865066 356137732598735790) (.w4 207098347540094543 53699462898975670 320959631216150794 231587696890940246)) (.seq (.w4 51727965701737310 97603502480271094 228210113313576702 104782176279140934) (.seq (.w4 65939771980457866 227085669140727882 21895388988381502 349240650951592011) (.w4 74666982356751466 187815670772732590 102668549931733870 636550941188570)))))) (.seq (.seq (.seq (.seq (.w4 288310544183141478 19077718691350250 24136898012315842 136308412979678998) (.w4 227368342699448758 82828270405360366 106337882207626534 86767825147200902)) (.seq (.w4 329924594758001582 334323314728966922 133912804928847882 231587696891338558) (.w4 47921782700579566 106337882265036682 184439642065798534 24143306402761122))) (.seq (.seq (.w4 282818465308974670 236087869026927310 103380384824499002 303642623689167534) (.w4 320957586899405682 184443305619688386 272970570027041454 321378313165802446)) (.seq (.w4 104786127575781818 227083062382765962 51728429558467458 321409907225725346) (.w4 320953497978741229 350935857221146354 80576986072651507 358531193320048270)))) (.seq (.seq (.seq (.w4 359940453961114094 51728429558208938 24850428780586742 142221022985945758) (.w4 51449815034175818 105914286583383906 103660090435111766 265925376515704254)) (.seq (.w4 86774469461616374 147711335481049710 288871157415616878 142924174526320554) (.w4 303367702820885066 80152767812936406 231585549330745102 227368342463129482))) (.seq (.seq (.w4 206680502858357486 357270229830010594 299850777411127714 2894766166091510) (.w4 58055874161869066 58765364056758506 66365068052078958 201752290076592930)) (.seq (.w4 98876652064542698 105344778185935538 5568693671369918 297740363703458686) (.seq (.w4 31033610710490362 136308404411761146 242567999911565750 206680502854814570) (.w4 336292986508741526 62005848278639270 21894487329807750 350939795709561730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 225956251930886651 234125494383214858 145316204852355438 29204233811599210) (.w4 239324642261664226 24850429616915498 299850743329915550 206680502854821878)) (.seq (.w4 104786127696889570 227083062382765962 86766240197446530 321377192153392886) (.w4 247074923781461747 256920655255376514 105907444840604290 103664063279861698))) (.seq (.seq (.w4 227370846463659898 21894487189563266 312336759821896098 225682357447233430) (.w4 102397425847574966 53553752018721078 321379142383240558 86766240183293682)) (.seq (.w4 320925925614748270 166712821406566706 350931575360657138 97603948999967342) (.w4 105346711123593682 232006464670863510 246785060632335662 352107868004010)))) (.seq (.seq (.seq (.w4 265787117021758450 81426122688110398 356143281784032194 139545474196248886) (.w4 238209102047021362 256954117433655918 235389644942023285 234825153097309118)) (.seq (.w4 53556977369157790 12738003314607478 498506297181474 35680163786457090) (.w4 281412719045313514 227083062381713846 248192435689687346 86772192844261290))) (.seq (.seq (.w4 190530330887389806 195558010991876725 82834880527537618 357269688422046322) (.w4 21887327516427706 107181726172292854 192182248156502646 231586232264493698)) (.seq (.w4 356136929617061622 357264762268485982 194149094095361367 240874416964830574) (.seq (.w4 234825153097309118 173466052014444702 226658117999854878 309984052655357958) (.w4 136164235118838146 139407412241045942 139550172785215794 350929595129464530)))))) (.seq (.seq (.seq (.seq (.w4 190499058918824270 238205730296372142 238628252301990798 47506887915309474) (.w4 261566199284307086 3308582996345670 12737139980697610 152489431577074126)) (.seq (.w4 167555605624854190 187815670905506658 64670600547341830 16260993359354178) (.w4 51581266819488078 231586653317301970 350935857239107466 238209102047021362))) (.seq (.seq (.w4 238628252190835310 196410011043465634 25161084710099882 48907877174419373) (.w4 137854382223074194 234821699973881090 71706594298101866 269588438047466242)) (.seq (.w4 25129250418262478 302377682766862970 6826659424568418 226667769058754562) (.seq (.w4 82830941953787626 21891949004135310 301396957051165830 227792998885300546) (.w4 237922537311378046 350931575393032630 276197323052590219 135750535521829058))))) (.seq (.seq (.seq (.w4 302269217767362326 25544109944279949 137860084977473866 230748296949597278) (.w4 136307528183126646 25544131494615950 86772270120769870 71573516124990)) (.seq (.w4 231587692801237906 84377348116424438 90004512362926834 82834721609550686) (.w4 86771931135941518 255374096503243374 52426206960752122 192606603717577506))) (.seq (.seq (.w4 248191228642269714 238202457774696362 86772270386322366 356145991776272746) (.w4 52470608501083934 84379041333846785 240874399699374850 261284354998211938)) (.seq (.w4 227081949737323138 9088471004545646 86772270386322366 356145991776272746) (.seq (.w4 234866393409589022 106758977941874013 164034647344749174 234821991890752910) (.w4 16263406963724130 238487282616179022 48857802 0))))))))
def a11 : List (Nat × Nat) := [(2557,61662596286193477987999774),(2389,42014784395044089797918751),(616,16913072253),(1825,1135036312136679471),(1353,1135017068938362910),(178,596757828770769624260385317004),(2338,1135017068938403996),(2147,3164362936316021378166446864179205),(2276,18963631245879400456221),(372,2102862823006301550911885060659397317084496837101273663547170342571051909892316196187416570216453)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 302236945278502353 307166648800978058 9078347747630014 256925238029394294) (.w4 227090806091750014 248193088432842486 237917392153946026 331092214048590242)) (.seq (.w4 32019340037528494 231586653317308926 238205129302805410 227372315293326222) (.w4 21892520127964918 105345199302935439 32018055777820482 265783831238607050))) (.seq (.seq (.w4 105907444840603454 82830942158526902 237923993629563790 242571770893109666) (.w4 291925713420229766 249322385760912750 23441156566092718 356139412101991318)) (.seq (.w4 242567999921658166 246785086565190514 256917262396622546 21895389162047794) (.w4 291997752145288078 200063023404487341 291966999917827302 226665256392793022)))) (.seq (.seq (.seq (.w4 32027573331756754 256923223738222014 350935857475426922 357269688441966462) (.w4 237952576384998002 141940790304777581 238200726759608186 248191228803614434)) (.seq (.w4 53240989385820578 331654349071784690 246784759988822610 238627341531555722) (.w4 237918616212415394 238209102047021362 246821018377323118 249182343954506185))) (.seq (.seq (.w4 249217837530290334 193874237524215425 265792700443728506 9365960232600278) (.w4 70950927934578 246794054260957986 86350053577791822 62001896928385662)) (.seq (.w4 357269688441969258 86775371092400754 146757226607188267 247769299615293710) (.seq (.w4 15137773296228834 33570342917443894 136308413147709442 227784404535417270) (.w4 249316956902464358 320959124391795626 82831272597068182 21891949004135310)))))) (.seq (.seq (.seq (.seq (.w4 226703777863902966 329929809009512929 138139795795813094 352314062872982) (.w4 297731116570050574 83671033315789742 317716660356580718 269589739424521722)) (.seq (.w4 249323416336144682 246783965579778986 86349482413857406 139403010025785058) (.w4 227082585530506126 231594405836161646 221879678364133110 231874978744178998))) (.seq (.seq (.w4 231594044951433742 265789672706615178 74522529783024578 356956358974048482) (.w4 222446507719074094 78480005604330 21930573574374378 100985914693326449)) (.seq (.w4 97467554867612067 156571952819144938 203024068521560530 237075209067891114) (.seq (.w4 105344658110227650 103090517449578774 23441362423455110 335880884590421054) (.w4 305613897708674434 19071014151717066 227088525281263618 105915862782248378))))) (.seq (.seq (.seq (.w4 60351907848591570 229761141804833277 238904229459073278 231866736721339014) (.w4 357262782268901042 226946022744201642 74522529787878306 70757723343074)) (.seq (.w4 350932159438980074 318144495070120007 9082694253877634 344324137500877174) (.w4 8655572499113018 80010346671177738 226946795884715394 231586653186105838))) (.seq (.seq (.w4 223572368766740214 340939544162116079 283804745307332250 244260779680668422) (.w4 197078074022238386 49048520139414854 205658671108786394 240599453189998614)) (.seq (.w4 16684537231777918 356143281969371978 242849474997461702 305337362103470194) (.seq (.w4 31032618333837490 297731107951149154 65660387670730486 16678885089281422) (.w4 203443540640602894 164741882493734818 96478522790321530 317575639331440874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181343468846387038 305330936617435338 135744492541255950 305614718206938902) (.w4 227364576013130502 76079322122230518 10492323999065866 340982257758574770)) (.seq (.w4 46519467265295621 774075612726014 73963011445562750 49054133644237578) (.w4 56516407644461650 10495347656697762 227366826315160350 350939658396961666))) (.seq (.seq (.w4 231168147510856670 351675180249849730 80439293781943773 49048515858073814) (.w4 65937529843287406 305622324477896438 241859244403531650 341081600391156659)) (.seq (.w4 181202348987319666 267058191118701658 106897722444682162 283807855054103238) (.w4 61297947526372102 106052428928490202 231587692566746774 47369033345869558)))) (.seq (.seq (.seq (.w4 220615593137444991 141236587460106834 265503705034723234 80293230425082578) (.w4 229755446582117798 321525016634795474 61292750449482570 243416217297819810)) (.seq (.w4 350937588336237274 351674853796292490 215546698332972109 245805121076004138) (.w4 330109247460016146 244260779759436442 177445498160619614 297877991568511817))) (.seq (.seq (.w4 356982123140161834 275504540752483250 350935994883971250 351639669424199890) (.w4 94794719419735703 302657465579538790 100566476870456994 249045695357199046)) (.seq (.w4 216498679070009226 225961182329636550 48492781533856566 51587219509549494) (.seq (.w4 189613803120040362 106900832122503774 93240610240440202 224273011210783454) (.w4 22032522985249755 244536164185742882 312653924845034458 171073759486085930)))))) (.seq (.seq (.seq (.seq (.w4 7115715126037426 70473975012274 37366969279905802 211486351622702) (.w4 248613187673195378 280850744302567442 10635642808770262 136167671196225298)) (.seq (.w4 313214542578126626 350935857239106030 356143814435996314 24707836833765534) (.w4 93352702570207618 53271959038921186 102388397625772346 340059674085628838))) (.seq (.seq (.w4 302663203854424982 103660098894103850 277753995548098578 245800740200841518) (.w4 313222148965207826 275495207772561902 223562215691327914 77626415430870794)) (.seq (.w4 66083369736804946 106049900368042654 285633340687981350 106334227151916830) (.seq (.w4 239325583137905110 297731103656057150 154327221441636086 61019916827297442) (.w4 151507039614605590 4434156455664470 781458563203170 176984403141133326))))) (.seq (.seq (.seq (.w4 215407296821264402 326449080403433942 135744423615856942 227083062265712414) (.w4 350935981954368954 106337903636447898 13590626476722658 106900832122511150)) (.seq (.w4 310010256263292810 105066966909262517 105348180067031990 99855904462406710) (.w4 351846160211302 35257951326116434 281412719320564722 106897189901504274))) (.seq (.seq (.w4 51587219703670666 350937042611929754 315434066585786702 237046743020537182) (.w4 210759124094624638 70379728210866 313352698596622990 135744518047072410)) (.seq (.w4 227927547401408290 15134011121272094 136163934745198598 24700144645249462) (.seq (.w4 155209133792362958 339392986552800973 231170883365181286 350937042886396718) (.w4 162060714719618479 339392750363549814 9647 0))))))))
def a12 : List (Nat × Nat) := [(1770,596757829213505002173474414731),(1042,856686849419560108616476745759),(1385,78766210984548997378419188142727192715),(2530,2064584),(2171,129206308110492),(2498,918844285615865886),(1957,918844285616521246),(2150,616566985978836303283750256785),(1538,155958809968384340797071385),(632,7527172387768394801182),(1973,7527172387767388168222),(2202,495223167363184709064223621149),(1436,21376736394229845080209529989716922921618986360861),(2241,6491099018485809639536016656556071),(1102,1526540678845366176892646733612394592765169898775378255901),(2411,104913621909679986674678368154066317037097348425206984893056942110)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 231172193119446445 331904540628163974 292428026146922854 60168160388516497) (.w4 222017753858512546 136173082924748926 100704727693728182 350937042886400694)) (.seq (.w4 84936566802781859 140810474971010022 87056493991106210 264800717791500882) (.w4 297738061531906050 240593809471115578 155022796759048966 211477761295170))) (.seq (.seq (.w4 135747477251892074 106897189901504286 23434366128170890 350937042611932110) (.w4 16262135627585962 210761730173278594 12739957658559810 313361464696703402)) (.seq (.w4 105201438122639362 281412719320564714 23442350592563638 313394347200159110) (.w4 191475176213252737 292389367011677330 235672021778237790 192603906555714230)))) (.seq (.seq (.seq (.w4 318981523811795374 225116757594276226 309974625403213426 136170531540894158) (.w4 305621014744996278 351639437233161658 265925359083523022 231169732348944086)) (.seq (.w4 72554622905259635 344455584814794750 35255047923243286 231592125138019018) (.w4 61432628827199798 313394604898196870 88320820702547933 315042360245946598))) (.seq (.seq (.w4 356139261643524254 315086761768197510 71989439485123113 227087005150808978) (.w4 344497082917660406 66640693322521701 106048053463425710 234121663189555754)) (.seq (.w4 302374801032029758 6826350180500578 24990084918738946 313359321708436050) (.seq (.w4 227368815113079722 265925359188904834 23435508477009622 223572368766736822) (.w4 51587219739451886 89062355473079958 80433018874438065 49189300591069454)))))) (.seq (.seq (.seq (.seq (.w4 102107060055639406 73959793253394166 104920920748526554 185851500633982842) (.w4 327426262941375518 37367029633587858 335166347858871290 249042487104570726)) (.seq (.w4 143911149468715974 56508590748540938 356143290468342082 71715565564176118) (.w4 152496260852025470 318418586955350394 321521936871138614 221738782917991242))) (.seq (.seq (.w4 105623809453791982 51587219511515574 356143290468345590 350931974691919011) (.w4 45959424104703882 16255964045190846 300837091076149026 292920011442690826)) (.seq (.w4 295480412075001202 105070647771733022 275643573010111398 81565249593217018) (.seq (.w4 227086880323995206 213294898806594306 244504077868408198 104216756590945206) (.w4 29207682591693354 25695240996323690 245807204123220302 242567828111038850))))) (.seq (.seq (.seq (.w4 213294898715233158 231872436089462150 231172055855991266 356146923999792930) (.w4 286868917974407378 243835199949973322 272538427747936058 350935994883971250)) (.seq (.w4 179765275607242962 56930777278389362 66219477250278774 351635756708988754) (.w4 80758843698649398 48908817899786925 201754789763425202 80723032247705222))) (.seq (.seq (.w4 23721205355715366 7116664317876610 297731112246247670 135744492241757254) (.w4 227089264198487830 223561781837113078 243416217407003114 272545527308035978)) (.seq (.w4 138135281800747815 106336409037904566 221883158293973854 31314102127893210) (.seq (.w4 245770710968639758 227784439039599786 283804212764151582 36387875932936682) (.w4 34833488293594222 31314101939536830 18620404763140366 240029059886812042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155872109448332562 345299666075193158 47368243004122974 229764844226288086) (.w4 19071185966931106 7107988370162978 634428983804894 492591946727430)) (.seq (.w4 31315038228382594 326870399747294078 231871955194550866 9225428917230374) (.w4 283807653131263814 136167671196225298 106900832122507042 351641941385488266))) (.seq (.seq (.w4 240563015804586846 286762496145301914 271417183486941726 15411689138356322) (.w4 492591946858846 248613733134041974 105632081605108006 227784404448125302)) (.seq (.w4 229763727233188034 337745497397333790 92396177683319373 221734994620258950) (.w4 252802250809220006 3738728265617230 76638797496787302 16262135915290094)))) (.seq (.seq (.seq (.w4 265932707767065418 39483808524871038 231874720866173954 227793402682212354) (.w4 136308413066969814 313222148849080758 350937244629672430 244540583909327106)) (.seq (.w4 292916910455596810 67344385027281910 288590653295233966 6832865864253442) (.w4 24845293024250102 102958799469087638 351640077169924406 51728429558470866))) (.seq (.seq (.w4 272581648103184770 234124154138072417 288302924658573330 243267078952657846) (.w4 272545222455011234 301389608557812098 136170342866819878 106900832122507042)) (.seq (.w4 342072920680015754 141943242773309174 222692623129710458 76219784664125570) (.seq (.w4 227934728501925826 249608666781262678 230881063010501922 326581352561977114) (.w4 265783831468647494 141936989258719038 106897189901504286 350938378419507066)))))) (.seq (.seq (.seq (.seq (.w4 356004137928039326 326619711027091610 231590583254063481 107041285181122294) (.w4 356146924103345674 200769266562016779 49048515967256898 65937529843287406)) (.seq (.w4 248764220457426398 341685150754872070 10205879597340937 143347907505097586) (.w4 238769384740951234 79448251439713030 193867382756411218 99996311519565198))) (.seq (.seq (.w4 309697097506688798 356143642660775670 341647118617747602 149082716318277506) (.w4 137714842848789426 47363621835318622 222164225219166954 136173946113562562)) (.seq (.w4 221601885132099362 222583293797802838 326725225353877443 143061149621094610) (.seq (.w4 76219780586345870 139407549711452954 138989138392321918 149081642696904550) (.w4 232290435023569842 26248987082564958 136170299897879546 227935072108089122))))) (.seq (.seq (.seq (.w4 17522541290759671 72416651384259298 79030982493669370 326722244669145378) (.w4 143061149621094610 76219780586345870 138982502759598874 136174272641701826)) (.seq (.w4 139545474196249014 356143037045086982 226800620854745027 337004632548773890) (.w4 104648250629103614 252000847437826994 139266734955766954 4292598659878766))) (.seq (.seq (.w4 34832745295185186 341645709772391534 492591946727430 31315038228384646) (.w4 102252882953569150 286902456263188966 352202559177565254 293377750870988738)) (.seq (.w4 135886187600225346 139548287199940382 356143805964690018 351639437417717634) (.seq (.w4 215972131209586566 350938378621232654 99155219380086287 49329986550175214) (.w4 85559350 0 0 0))))))))
def a13 : List (Nat × Nat) := [(579,1062223283394476127137964343436),(2354,594272881453052524054983483439),(1832,345765768848656974213423327440146757181471),(1588,13691846812),(2498,60452711159317022130815005),(2427,4868357728522196424031487957221520),(2320,495228609743338050860802621469),(2435,8892253991415730921502),(652,3390211651463501560919966768519314100829118057401923485806)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95776823746037821 352343094795901262 226941684943231902 231587791385992422) (.w4 162664174852187894 270429383924978613 162632916163697094 135745639091870950)) (.seq (.w4 309697101715806646 162664175041455862 324894748964489985 139403533940762098) (.w4 350935870360328966 159385220631925235 205975041754334502 106751465893468734))) (.seq (.seq (.w4 170652311521531074 90004512237755010 48907778355955470 248762961924396422) (.w4 139550172895320838 233560804947597646 350930651793922218 224097373865838686)) (.seq (.w4 48908774804494934 85922717138094130 222164225028595070 341643420730462706) (.w4 222864755695486534 350938378617690294 318288698538531742 47363466142392194)))) (.seq (.seq (.seq (.w4 297877884393685938 75366649540317682 302803790959158766 162630274873366898) (.w4 351642581446632278 223572209969076378 352307881556778882 223990720171812366)) (.seq (.w4 356002299556731614 193163695351830683 67486780482069166 197807066062723182) (.w4 305330941010706446 241726607294143874 342775496791628114 309697101801655126))) (.seq (.seq (.w4 103664024625159070 242423568866679102 105915764225114603 10486448471217378) (.w4 230888227270888250 356143612380388706 283807854977688162 355116394906199942)) (.seq (.w4 231593508056139890 341615908242401014 188141547271690998 236519835660392797) (.seq (.w4 67492419812003698 105348046836008310 280286011748188634 228072077338022946) (.w4 7108654233884658 492591947907142 265783706713394114 135746180489879822)))))) (.seq (.seq (.seq (.seq (.w4 231587696891334422 356143037070385762 318284768531785606 350930510173766122) (.w4 641965871306906 281411572289307970 188095973260600834 355158428801636794)) (.seq (.w4 309703711635743230 221602039862073554 355194897054376790 47359257933455221) (.w4 344036022463045438 231309490433098026 318288668512033186 223572368994009578))) (.seq (.seq (.w4 17282289453178754 208364997879863513 67345317297199310 141936989288073002) (.w4 341647066993853806 342767735852959570 274515882073987870 242004946882599686)) (.seq (.w4 309699605763654122 356143037070386934 286301999518130050 282392959448189654) (.w4 33284418239536486 265783822952628378 141936989180600126 102393590274133778)))) (.seq (.seq (.seq (.w4 139270625220204702 48913954542913294 89441394809701750 193171688279712666) (.w4 216951513417714546 191338609333573150 51586884629635018 139545474085103118)) (.seq (.w4 356143805964690018 221735157846976390 103940563362351414 240030919638583334) (.w4 281555316413504354 191053543550290802 7107988471352010 92816384454232642))) (.seq (.seq (.w4 49189249009388038 275922372385512834 135745639091870002 248756772911386390) (.w4 82971516205475718 68612611733919898 97885794411022398 309700920102159738)) (.seq (.w4 94125018224862966 50459455550202245 92401460448268134 196408590491124426) (.seq (.w4 243408572132169022 221734444870344034 350938378419506126 221602044038421406) (.w4 146586591938513391 236798312645336058 136308413067106966 146624147235740086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 245661810931604141 227934728574409254 356143281778790174 353254865181558) (.w4 35254742992356338 336400654127537982 146580965521038090 231587696891331234)) (.seq (.w4 353254865181558 146623988257194994 228216130272170785 140249380685027770) (.w4 104640635441580970 6270899303947778 102669503191260458 216392033813595506))) (.seq (.seq (.w4 61298205091897922 135748735871297322 102394114421624598 226945962447014382) (.w4 141941700681867906 33291238681546618 35254743312047490 37936370242880618)) (.seq (.w4 136312845292339210 356139476637653430 140247867700906946 262689509256529386) (.w4 49048520319239670 65937529843418478 248762961843134106 226941684659587934)))) (.seq (.seq (.seq (.w4 141941700681867906 139551929420943226 259214137681975506 94508197786356357) (.w4 105767493203730482 328412125553826138 244961507761393794 228490501380180630)) (.seq (.w4 5428759301266790 136167662576936006 143486239713860510 139545474001607910) (.w4 265783762749167826 46233478285819906 35536226582469558 350935994709647166))) (.seq (.seq (.w4 227927594686024670 148735205152201174 216109386345681697 232713974853608826) (.w4 249606081217239394 35536226584167478 231587696863158078 223570951659654110)) (.seq (.w4 221592749604284294 341787575978141430 243416195704621174 73120024062830474) (.seq (.w4 308567254677527210 105211243411998010 350935994830233010 239471607784217350) (.w4 249464304167456899 352979775200970 136305217426489358 356139476637653430)))))) (.seq (.seq (.seq (.seq (.w4 78744856193958947 10206738567207194 326722244860514446 297738147500333514) (.w4 26252079223866402 239474936264203258 231587696891337094 243408610930927350)) (.seq (.w4 148095561035229066 60027410179890402 23724632782080438 309553516579849590) (.w4 357768808825122 247347151848538266 281412719045315502 350935994709643038))) (.seq (.seq (.w4 356004137928039326 138983304613960014 143345515177379498 193872665565922678) (.w4 139407549711455630 243416195659537310 207519055600002954 49330171195098622)) (.seq (.w4 71285958140302762 245657773562206758 102395974133423838 139550172890465722) (.seq (.w4 61297947526372102 235491436775540854 285627267551266810 100841591053684766) (.w4 350935994828787934 61297947526372102 96900838256713047 141514407227755206))))) (.seq (.seq (.seq (.w4 264237063376274802 106892555601642146 243413077595197306 140247232958497154) (.w4 61294301099137026 31454843694155194 31032618347593850 297731107951149154)) (.seq (.w4 350935994886984274 20623390598211462 23714801528799758 235529789826861962) (.w4 19071164721334378 31032631214801334 135892016050930558 355998739038146330))) (.seq (.seq (.w4 76212221142702414 102397391394639762 264280528308209358 15411242612890149) (.w4 502148491186290 33004575335843498 193870505197372790 105208821166970254)) (.seq (.w4 13588123590140514 356142813631023730 350930501376609118 264234945982955710) (.seq (.w4 79275006403225478 104077565270889898 18507609094657451 195139715248751126) (.w4 135884478202839714 106900832122507034 356143642559062162 74291362))))))))
def a14 : List (Nat × Nat) := [(1336,594281949282494680667906236560),(1574,900805697045266462),(2034,40047760246876693721249655615134326813),(635,72845160113122992961339421),(1841,347127064388680857043058623343176048582686),(1896,581892271175292556419201744925),(541,9408762825479598366865),(264,253691475946860231891930970298245029447541543936540688),(1056,190087290065635479253898768025194572607618923505344541),(668,12756505306774257933104198848988384197787998698642946337783837),(1172,4746623651076447127164890831863838),(1877,1434569243733248948404600883502733250090401550015502991389),(1074,1434569243733248948404600883502733251086548254592032030749),(1386,2743310201601617500208343410586072154362814528),(566,689264179657353479686899359004502894018181558872430100994265228584159871777456157)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 79765297307257049 54120099111438157 233985641498215810 79730100212536418) (.w4 143763814671647870 310818758065200834 165015665050718118 10210372206534926)) (.seq (.w4 309697101715807574 13588123532470150 216247430863850098 51582160035850122) (.w4 33288965686273782 336580809430469550 251991274221675738 264244734319068482))) (.seq (.seq (.w4 136170475770937730 105071399392710434 356138084942811026 76220059493403486) (.w4 232850189826427507 136166636304143250 345336057524064034 104646442444198029)) (.seq (.w4 60028780306040470 48907778567899574 33284581533095302 47365855292099502) (.w4 94090001333033738 231587696891334786 356004137828028282 61297775493847814)))) (.seq (.seq (.seq (.w4 350930501414889354 193309388214208630 97323076401563626 151933340766374502) (.w4 325316196880291830 193875307022713582 105206720751801742 139403744459296546)) (.seq (.w4 221880078769786750 356138084942811026 228213269857110878 41457955871983734) (.w4 350930020545266986 283097656460218259 236656041852474410 33716706699313902))) (.seq (.seq (.w4 297731112246248414 41448610069417874 634411800790134 231587696891338614) (.w4 243409744843841410 61297775493847202 350930501414889354 76216314277993226)) (.seq (.w4 175540376408758714 159388398907360538 138986209012811414 293510701343122802) (.seq (.w4 48907778567243250 140250832234020882 139407549711453102 105067306299890590) (.w4 102397391250331650 228207282951488954 140290857069512822 104639128080292421)))))) (.seq (.seq (.seq (.seq (.w4 34833557055677610 492591980545134 297738267825603450 10203672127541138) (.w4 231734374236754986 76213887789901670 352760385222282154 136308413079689378)) (.seq (.w4 356004137928038838 293378004025674590 143066431288872830 236511713874486502) (.w4 244956731678196294 135744496740798798 231587692596236054 139550172693473162))) (.seq (.seq (.w4 19070885302698186 350938013246226434 99298533780792683 222014889105099310) (.w4 231587692787864966 293371548973475574 20477864305725310 65946111354405538)) (.seq (.w4 200486154992556770 354871941322971714 228351924331029866 3453602796080050) (.w4 7107374176207998 351845868569014 31033567530254350 297738267690730362)))) (.seq (.seq (.seq (.w4 103092072392890662 231587688301137682 356143805926280158 227935071940454278) (.w4 266913184511760758 337033829898852506 343339245541333157 356146923999792926)) (.seq (.w4 332391021856493434 18789019502842741 332353943350870514 224269944598629222) (.w4 136026929412770714 356006345309100470 19070885302698186 297731103656051838))) (.seq (.seq (.w4 56653613317727990 136173997866029026 139545474196249014 23714891722695911) (.w4 183177316696001490 97326843321324830 48913666756118002 59609544197739618)) (.seq (.w4 105342583721625754 15410971888522274 13581182659002370 265783706713391986) (.seq (.w4 135886187807318286 248762961959259930 350930501651081098 148696133835364686) (.w4 89445496611741090 45959368088986986 136167662768037222 5421604005416738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99574627178154963 70757576808794 236510141613679698 84232896527798690) (.w4 159811818355365230 139411350957532702 227928621124755330 194148857775458658)) (.seq (.w4 159848518762825386 228349613632983857 327144293841309814 104640687191949650) (.w4 347277142156841714 340517602240568114 53553193530886786 105207197498541906))) (.seq (.seq (.w4 283808013914940002 293378004025681798 340556514834452350 332355944665389221) (.w4 350935994709517854 332391021713106826 242140483160053021 236515467533026670)) (.seq (.w4 15420897612334750 265783706696876046 6691943763878158 356146498599846178) (.w4 350930501651079778 148696133835364686 89445496611741090 33284581669250411)))) (.seq (.seq (.seq (.w4 267481868249926574 334191265950008042 136308413166852446 227935226838063542) (.w4 266913184511760758 337033829898852506 137852384890782117 187673803811259686)) (.seq (.w4 43141329653400302 352478540939069498 136166730502837638 229338693190225698) (.w4 350930651855264214 228638248564759298 155842342013576382 352060639484582))) (.seq (.seq (.w4 352486125905445754 63550262578580362 225111105350993746 243271343810218886) (.w4 241723579117544966 51588435026191722 136167666901125974 309697101685529014)) (.seq (.w4 356143037070386934 266946560696067974 23718684229180213 326725328455673426) (.seq (.w4 310826854365856690 350935994714885058 243416350360276858 148732417712138122) (.w4 23718684229180213 106477326752622162 231586747607753798 356143642760652534)))))) (.seq (.seq (.seq (.seq (.w4 245059876620933282 106752239172256242 283804212957485122 265783161353347218) (.w4 235808855261259510 100001413952899182 218537473241851786 84656492096197377)) (.seq (.w4 310821717431485810 285634070772258902 231585433389963538 293378158860767098) (.w4 100001413952900990 70500072365410 31173360116368242 240417214622802190))) (.seq (.seq (.w4 144755398116450230 356006186511438538 264659898633100038 97467399091890058) (.w4 350931356305393010 72943872682302214 31032618333833402 234399238191251554)) (.seq (.w4 31454843694158946 265783161435660558 235812720731825910 100001413952899182) (.seq (.w4 78645148508039050 78605033467618897 15416357978052674 13583484761610798) (.w4 297738267991933822 350931978926752418 356144291195856774 148731399811963214))))) (.seq (.seq (.seq (.w4 105202288310423693 26255704477080010 231452899260046330 231587696891334786) (.w4 229479430794454774 285214434148850094 356146923877245278 285242627488391519)) (.seq (.w4 200763760247513897 197956449540052366 49189257634974458 293510052808951150) (.w4 148696683589476374 229479533768808782 350931656914312546 356143037070380922))) (.seq (.seq (.w4 248298844562726786 136867888198517238 31878095548261966 70375197442738) (.w4 175580288180486530 26257907698572722 330951636352572410 342772979948001482)) (.seq (.w4 243416251503151222 89446059259926950 350935994709643038 356002299682032606) (.seq (.w4 171456175920712542 6826792757431194 103090212429440070 200347200131892598) (.w4 133917756842247754 342354426659276918 281161579605200670 0))))))))
def a15 : List (Nat × Nat) := [(2521,42540468473848187690375814848961691738),(756,42013751314339860998217757),(2361,5172593866834389324726331694071838),(1552,16566324708809522028689),(2026,732329861734769656730170687665640788279406),(635,900815593455222814),(1997,12806838602291078599759740396247711992027211111531556555456571)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 223569091895566133 242571770893117322 336012482374180663 309697101715806982) (.w4 227364576013130654 155560364639716798 242142055219665674 37648483105839458)) (.seq (.w4 105913698294892010 288447407341633538 65937529827165554 10206657129946778) (.w4 33294386861771634 106897189901503406 102397391424922210 350930505840400702))) (.seq (.seq (.w4 33996677365471582 104922943945909498 306324285386984350 254955445736115046) (.w4 60031829744880538 49189773025150378 492592130883786 265783706713394114)) (.seq (.w4 233280077187064078 135744423779309918 231587696891334422 248762961873538938) (.w4 103656285093963658 350930505840400702 221593905180121822 306184660376557778)))) (.seq (.seq (.seq (.w4 350935750057986902 271246579824269466 66923822097962774 179802472987825894) (.w4 273101098432266434 89166001669998806 102669735129450358 287885135988589938)) (.seq (.w4 264663897267708054 227368814862345550 356002239304108930 139407549711191826) (.w4 248764220457422718 254073114684889298 39055097643991846 249605252095747190))) (.seq (.seq (.w4 105061288839158094 23011509243544630 76044756916406 136589905136648202) (.w4 103100803766747422 143204768858833898 260302572761850462 141936989045073402)) (.seq (.w4 106897189901504282 309697101715810186 23435976856246482 229863676495858606) (.seq (.w4 229199416075289054 356146924072803162 318947263941253330 29354411398726018) (.w4 77477462881015622 16260001152178362 222583220770374334 275777739180808562)))))) (.seq (.seq (.seq (.seq (.w4 103100803766747422 88597047183344482 263816594663343478 231587692567536702) (.w4 23439614698399478 271415366754012975 258753338319542846 152493847001637286)) (.seq (.w4 24707016278744566 350938378505232482 236200926837545886 258751346505093474) (.w4 332780953170807642 229198453979292618 248762961870000570 19070889597796422))) (.seq (.seq (.w4 171491762768510978 23443660325454782 297731112246247626 136167774355656682) (.w4 49189584045414838 265785978930140550 221591500012326702 291685014020202755)) (.seq (.w4 15411156565827842 70950741540878 33711861974369138 7107958605679582) (.seq (.w4 143350217922379786 231587692599384230 193867391356438362 136734581081577682) (.w4 297349890958632694 20900399668072745 105070690717473342 77479107762657506))))) (.seq (.seq (.seq (.w4 62427218794580894 10634255371149570 104786651723664314 31032618333832006) (.w4 106891151210253158 352060638570378 139407257804145530 60027045112647454)) (.seq (.w4 223567416615700230 221595348223724482 99857986469734134 63270707374139018) (.w4 222019304243792342 356139476526501662 265785978930139002 63307395095138094))) (.seq (.seq (.w4 158404855752628821 81841390044387554 200483161400345982 310821403844087802) (.w4 63264123168950938 7108271966325606 31317323122286738 107035032732245378)) (.seq (.w4 139545473968970166 223569091933971042 136768416757131146 105209843251479393) (.seq (.w4 30515560317658174 331088212239784117 86209303260767626 136171210334742410) (.w4 63307395104444194 275785238156875957 247488803959275906 347129330921969834))))))) (.seq (.seq (.seq (.seq (.seq (.w4 231586747605126002 23439614698399478 248623152175022947 63307395104448610) (.w4 63268491306411457 106897190056175250 7115354229516170 297731112246248738)) (.seq (.w4 285883626749100898 350938378388572982 285954260460968862 47504672825091285) (.w4 222154540099508406 103100803766753650 352314062874258 265783706713391118))) (.seq (.seq (.w4 350933099803123982 317824606919268562 268568409948886574 223287475065914650) (.w4 223004647101112254 16121888014140094 102109220571126142 309699910621532602)) (.seq (.w4 136768417062131922 284923541289639033 56516544859412662 2332216841410882) (.w4 281546430031396874 350938378505232190 199815247027313566 6967422923119261)))) (.seq (.seq (.seq (.w4 70375413973850 275775170711329210 222865352852972686 49190013678986422) (.w4 105912049062450566 350935994709644846 199815259788748682 284924537737912393)) (.seq (.w4 251147772626019838 350938378571553222 30085904790264734 284923541289639033) (.w4 243275191906932918 310684806836979270 309699910522574382 356143037070386934))) (.seq (.seq (.w4 30086810903055266 222299580935772425 338131589205787410 329262133825176282) (.w4 46233250624246606 351863054860354 281413200081650682 251325116220905910)) (.seq (.w4 13025349608088441 12033512706606358 247486875420662018 2040764659997706) (.seq (.w4 243978484370053726 350938378505232478 49189773193846090 356139446502888838) (.w4 286199317501676462 303088023120446422 33285869842533254 186266849881693194)))))) (.seq (.seq (.seq (.seq (.w4 263819201735497902 231587692568583838 66227698060568458 105204504689050998) (.w4 227507478045826379 104497587522177918 243978484440170554 309699910621528522)) (.seq (.w4 104789928726963958 227509574048191331 66225039349979326 193871815162660206) (.w4 309696053847985090 356143037070386934 96870246194416546 66219249662502622))) (.seq (.seq (.w4 303053681832561630 289260901037712646 304351413588527962 350938378388579590) (.w4 233273841127070622 289295985662402591 350086003555502342 137993298686315442)) (.seq (.w4 33708039380077530 30611513998770378 56515226401973598 351863072168258) (.seq (.w4 105624939074355214 105912547254016190 301671766244000642 297738267977654910) (.w4 135886187598126054 106897189901504286 223569091933971042 30051626530973578))))) (.seq (.seq (.seq (.w4 250021528055548786 46235385380405294 358438649790530 35539383374119682) (.w4 159675268588445514 309703711756324626 281869557830457554 338692219673842505)) (.seq (.w4 103802773504599354 48908298068106250 105910876485649782 231586747807244106) (.w4 104785882867769954 350938168049604762 243267894713719150 356140387077921222))) (.seq (.seq (.w4 103797018157024027 27945597985300714 251293780026005958 106897189870568278) (.w4 350935750057994122 66222315338436398 193871815162660206 16124142698962250)) (.seq (.w4 174623249491761590 222296312674982069 46237571655083402 281405692446048458) (.seq (.w4 227649710297127350 256459741987144410 194154157722501582 243265601271831882) (.w4 105206600660097346 162636386 0 0))))))))
def a16 : List (Nat × Nat) := [(1574,109961632284702),(2031,1085491219013370016),(971,60452711163827221982306334),(213,5172509677541030030709026319482909),(2487,91057249779937815549985107934381817996),(2369,5932270478114448376060426822164275791652978704),(2055,1792973865099740593343919599189103318487681106552641095862695082852368),(2002,23203568821705568916488309453057095323821457776657),(1785,495228609927873096175547826205),(1240,104502245690638214378871455629219100442147329416107087255413456925)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 223569091769738997 222546482540128138 193868370822505642 244675338614801782) (.w4 23859576368336722 7108271849678174 181763400400176094 25691534492115250)) (.seq (.w4 233272401981669394 222160926547969354 31315055477857178 339538672078488446) (.w4 102110375986011522 106897189901504286 223569091933971042 251290958225549194))) (.seq (.seq (.w4 33289717222048598 285918440668863262 66224695860857734 193871815162660206) (.w4 105208825508072386 223569091895564726 229198668657134498 30054444149973406)) (.seq (.w4 136731798060342018 102252379401201546 301680124497300358 229197990062137162) (.w4 106897189802546018 350935750057994122 183738714909544238 197953782281084842)))) (.seq (.seq (.seq (.w4 48908529991747954 243265244903185530 229197801074661698 347129330788802494) (.w4 309697097525035862 356143037070386934 251326142597630882 275781033431866489)) (.seq (.w4 231593018518080430 104786651762074210 356138845177840074 105204504689287807) (.w4 256502158050395502 310681151874209994 16123343948290242 223990720164996578))) (.seq (.seq (.w4 309699910621928422 356143037070386934 64074915414608802 139262483101452514) (.w4 304350812484736370 82971013773468234 309697101715806366 251332838476949238)) (.seq (.w4 97321792161912385 245382655216658278 285634062180491610 356143805737408950) (.seq (.w4 350938013246226434 234962871221388119 200485205804786086 332353943186119242) (.w4 251287702644524742 102395974185720246 64071659949852090 139262483101452514)))))) (.seq (.seq (.seq (.seq (.w4 304350812484736370 82970588681146626 309697101715806366 153238809093285622) (.w4 153200064196322189 6406770598806358 351845874998994 31315038202560638)) (.seq (.w4 326450339060842502 309981905174992594 136308404389479102 136728044138076370) (.w4 105909115390074626 634738196684590 221601885132104870 356562668262430419))) (.seq (.seq (.w4 280985193731787698 194154883572237678 196408650492351878 205272247636533834) (.w4 231587692676057398 248762961873538938 51583414402619602 87863953180403446)) (.seq (.w4 86203586451936606 106897641058535730 335487246600316810 97323192321250881) (.seq (.w4 244817063858346654 241019556879338254 248760578163548086 48632105917294474) (.w4 31032618543946198 190180171867431182 200483719746094578 104640141678028498))))) (.seq (.seq (.seq (.w4 283104025650603238 3448203784428374 292522876087107618 326442088368120350) (.w4 280989411642903482 309703711667587926 136728044138076370 105909115390074626)) (.seq (.w4 634544944783150 221601885132104870 47505917336983250 86203586646842282) (.w4 320255673373755698 229051024889682838 634738375728946 136172090898451394))) (.seq (.seq (.w4 106900832122507042 136733232571426698 342068729870587603 139552088334733090) (.w4 342108359568198574 86204759187330889 227934354862967090 249608374731997646)) (.seq (.w4 105201283320054838 136312845506774002 350939379116480950 44262074567206794) (.seq (.w4 138981458767974858 253686622086955626 166005466065869498 247071569309665506) (.w4 61011211164256758 308851238021695186 216952677493315022 221734444879910602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135746180254206926 309697101801656086 51583414277315486 356146923992327686) (.w4 99574627178154563 347276901669214906 219633912322850 34693811740412546)) (.seq (.w4 194151808375653742 105208820981634438 350938378505228066 139550172895320990) (.w4 633724670384338 166036536015136054 252276601741710965 34102374390898614))) (.seq (.seq (.w4 14707941775580222 226378112197397406 4997243870715830 774066923438194) (.w4 297735557566235506 146300826164335214 29767093368595546 335166347857953210)) (.seq (.w4 136166743402027478 16262767062358454 280985627550357946 223565673132136146) (.w4 92436108235056886 86204759076181833 105913912932768622 356146924103081778)))) (.seq (.seq (.seq (.w4 136733232571420542 25692710272866002 247071625141623110 231590304108451838) (.w4 105202846939555722 320213446374923650 136314443210103110 46243133439023542)) (.seq (.w4 350937515034214410 283382034754872207 105633258234118874 281405701036252994) (.w4 61437734719825654 51589740773579362 47507021059565302 185950238851662554))) (.seq (.seq (.w4 27239951831205586 260298354975905070 356143281784031498 350938378419507066) (.w4 47224755785793978 227643671494075430 231590845204077154 339220295867246326)) (.seq (.w4 237502996536304678 49190735271887622 15561265815950726 14003768947841906) (.seq (.w4 23855015013712074 281546429966912430 231586653349551490 320290162011875062) (.w4 233277440278993593 301959821128439562 61016665702335870 216108493183452882)))))) (.seq (.seq (.seq (.seq (.w4 221734444989093182 248762961873541558 350930501414889354 20764069005133211) (.w4 225118862136775874 25686045693643654 227503874582321150 139548287288810134)) (.seq (.w4 102397391424922210 235497488499017146 299989453436818238 104498313196411202) (.w4 279438481628404054 219951748027566 13300785756176386 145592951063118810))) (.seq (.seq (.w4 16256664032978230 66219249630650078 193871815162660206 105208361420135286) (.w4 50465099292020514 333450780275706818 239471431403248102 102395974185720250)) (.seq (.w4 235499180716131770 152490930686071450 299988860801189446 309699910589684054) (.seq (.w4 348369624174888378 137579611782841050 48631904225136678 3448796772237774) (.w4 39900489011232890 633720310268938 492591946727430 31315038228382594))))) (.seq (.seq (.seq (.w4 102113532786967422 50461976961948086 278068915379964866 240179199063565261) (.w4 103800767656431782 25687119293384402 231731582685222910 102395974185720246)) (.seq (.w4 187930407868237242 240319880892712286 208509729521210010 86203586423490350) (.w4 159673928508967218 309703711756324634 350930501414882210 187991640142184910))) (.seq (.seq (.w4 173325348722122789 245523491303138958 248764220457425774 69319420335859594) (.w4 71007352178804682 278741288054892258 193026041789352282 208506838998130370)) (.seq (.w4 61439951857456366 23855637861042578 634210171816858 322501374052993938) (.seq (.w4 43143592923045114 16260915857786182 82122156348876502 53834350687226326) (.w4 82157009964042074 0 0 0))))))))
def a17 : List (Nat × Nat) := [(2207,306288195753184044365931389292837372952593),(971,7379481343240627683358),(2383,5172593866834389252668186960855086),(1460,495228609854072555747997368349),(2430,9408924957815432421482),(1996,5172522064799440662446380539133999),(2029,4014537076586565178955767739966937575538761733),(656,5172509677541030030655700005535773),(110,345766931943435692293917852317832094105647),(1355,4868310681058121284296838818299962),(193,628911927853260463146554220549),(1179,2832514539703819088748651925197119195376468015),(1807,5664735047192568214158068093603418495785533487),(2275,2832466895020860087475827500569684067186114589),(358,345766932531637962592215411859315252002845),(1975,2832466892528496720904133292226144389982044189),(583,11301284756311926887170292122797796471447262046645730332638876803733744495288302554777521907969643228207235899514098035064837)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105207188939543949 293368834481397306 92403934401993626 106897189901504286) (.w4 248762961873538938 102393285536192722 205557811371247034 327429965292145219)) (.seq (.w4 40181817836642110 232719665460741114 243549447189111642 25412957530588486) (.w4 241018061987191354 82825886953576230 238766854897476922 65937452562842950))) (.seq (.seq (.w4 225119162529683846 198376479992780958 342492101964930990 92403401943615046) (.w4 139548287168091858 356143037070385762 136728044138076314 311806586776037110)) (.seq (.w4 87083848601110954 289713383273603333 29063483235441102 227924858471517090) (.w4 347277661885866027 72698044738372994 174733084505610470 48344192916985102)))) (.seq (.seq (.seq (.w4 87053388810231850 17947244569238454 29485661315995294 309552807878919274) (.w4 351845868830726 35678033580327066 265793185710146538 106897189901508414)) (.seq (.w4 10628826666050146 223571952061448478 221591929513912054 86208100462527103) (.w4 12603703057942834 12634387210110034 189646980580580161 22732087224245606))) (.seq (.seq (.w4 43282694007489910 136308400066068634 248756773022538166 22349646254909322) (.w4 245523680290481805 200486339772613998 77477806258331686 22315978217161586)) (.seq (.w4 248052861927359270 155022796758917894 39623991957193166 12877941920826374) (.seq (.w4 293373915168964954 105912547059770218 136308412875997822 309697101685529014) (.w4 103091784421153694 221597448221294894 350935749896906246 293373682187741066)))))) (.seq (.seq (.seq (.seq (.w4 22456204524981186 139552088445888006 10628826561714386 81945088922293970) (.w4 81418275791504754 102389054863777626 311808481962532659 227652866848392510)) (.seq (.w4 231590845196867866 149926999639795446 48345855062123166 331093782767278366) (.w4 136452612346681150 29485661347187634 220553027322986 35398688814465034))) (.seq (.seq (.w4 136312845506774002 356139476637653430 47224609635271358 170932777350137086) (.w4 188528562486842178 237642939304059466 248762961870527126 105911580911019914)) (.seq (.w4 46092783728397150 231587692766625798 41201314203379446 207245467148950677) (.seq (.w4 240311789035262118 12597454980454686 155022796758917894 36241112323129806) (.w4 211477761295170 248613187941111830 136164273783507906 350938378505228066))))) (.seq (.seq (.seq (.w4 35433787613846430 227509573874163441 309697101801790526 254429063220766454) (.w4 86207464865998249 27239951964768562 53835072233217086 193870256089535854)) (.seq (.w4 203717989142829418 35257951321129322 231587697026604418 309697101715810186) (.w4 15597386384345950 240175299229456249 236798862328793350 48911390438263246))) (.seq (.seq (.w4 82826642749328262 56512696762696410 239472088699443522 136166636198368558) (.w4 309697097622690230 51583521647172506 152459707258185462 233694601831186794)) (.seq (.w4 198376359880102554 56512696520869190 247071908775270722 309703711756323670) (.seq (.w4 221422154820552122 149962028211444174 167550675305568806 56514809805604206) (.w4 228212741746006338 350938378505227094 234022127257846222 207245888055741137))))))) (.seq (.seq (.seq (.seq (.seq (.w4 192599899431050018 102397232567884290 350693505104415026 350235944997820917) (.w4 88319137076679322 56514809805604206 29203916071049538 25692556641763690)) (.seq (.w4 309699910589684218 350930501414882210 356138845027762638 149957286425958907) (.w4 226242846240481198 233977523987224918 82826642852221086 105912547224787226))) (.seq (.seq (.w4 309693528206148026 102397391401458590 103100919848568250 205547301468307758) (.w4 56655558941317274 350930501631936938 356143732703693106 312935683323766079)) (.seq (.w4 46232653808993430 56512696816568110 232146497779597326 35537291732261754) (.w4 231592125123339458 350930501607958410 229901677514523974 97604421685190590)))) (.seq (.seq (.seq (.w4 244820216428828418 350938378309272166 356138845027765086 320002626802590759) (.w4 147149009135141693 198374603215405778 319975920614180422 188528562486584358)) (.seq (.w4 243556696975286858 229904924496299334 246367894782943166 10625987467084414) (.w4 231586653278899058 356143037070385762 136728044138076314 35114150638757622))) (.seq (.seq (.w4 23292936942453582 245236553104949866 168256720681244870 194153204396918126) (.w4 205276065973734338 159673447337364242 139545474085097238 223569091933971042)) (.seq (.w4 168293682943960970 39899226391121981 633419641586698 29626149684445198) (.seq (.w4 232716392710210366 236089990906806647 23295234765560634 13169505909148570) (.w4 232715718593022734 168258481309549926 350935994709514458 221591929390442378)))))) (.seq (.seq (.seq (.seq (.w4 105911579762461626 166533915655218682 232572897973309234 181911181633593654) (.w4 211125581061374 29203924362133506 24703589009008226 232710921119007182)) (.seq (.w4 200631886730595266 72592229465655310 84656492090037041 97462216117783026) (.w4 99574627255913182 40040718692755338 332216418304459886 28682420912986310))) (.seq (.seq (.w4 90004512327668529 85926161593862498 28643117656775798 345722351190345742) (.w4 232719622609117330 16262135904273766 168253529388816586 106897189901503418)) (.seq (.w4 51587881125351294 136736921948455614 221602044157040850 81949538493471102) (.seq (.w4 81285264783772374 61434961027471178 168258472781613458 136733292824438518) (.w4 42158575574292178 147854573623382078 169807392545380822 267481868046244298))))) (.seq (.seq (.seq (.w4 106894282208517114 47640423851829130 37648379826346470 231589221477975138) (.w4 21188311853672182 225119454684453386 223712651090267014 71109653238490)) (.seq (.w4 106897189818930350 356143037070385762 223421546922444218 258606631739756799) (.w4 308854171613861634 245242394480020418 24282390126723610 47509551991685122))) (.seq (.seq (.w4 61440639101108686 153058824039238034 168258485801386714 309696105369243426) (.w4 221602044038421406 350933099822779230 200450503688657278 83815099404848046)) (.seq (.w4 53692986088293742 225115416276995962 68752430049038591 144191447446127998) (.seq (.w4 332362056421806050 139411191789061662 14955723720958098 152494284882642202) (.w4 153059176221579830 223853160842725710 321835611182670778 0))))))))
def a18 : List (Nat × Nat) := [(294,345766764451116432188269756104917867823133),(618,42374274372413433963629779042803261536),(89,2256102849369090241815764741646231602811505028914246713383),(1996,72845898122499734251880587),(251,190084092651648947868132793855983412861353445476769816),(1460,7379481343240626749469),(93,6510933286539914116100311279149061),(1462,77077913254424023403733134),(515,626468995135651153167890129036),(1821,5172631017428385900951406867185845),(1206,5152316407477043877783437117349920),(1195,7379481343240626765854),(595,14795437304123965939871),(1087,120898817677116294422446220),(2286,2127901047103701970657860428879359789012608136285691976146482509571650654165403452809616031973381)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 309696105453263285 356146666294411966 223286981181637070 51585424211646170) (.w4 229620034934613750 97603949110859474 209771707023034834 82826642657577386)) (.seq (.w4 356146923975809218 103096483147356370 150385489406169774 12599220088144534) (.w4 195984110246239998 101826521333960958 16262281683602138 216952754825135478))) (.seq (.seq (.w4 336576935377308590 104364538003528950 248762961870524190 102389720713337042) (.w4 105624269054215610 34552026228529638 186266068022526978 229620030839134646)) (.seq (.w4 236091790531534071 216108467282057470 260863761728996934 11047895191847274) (.w4 231586653098153134 51587112326211466 223423909041481462 84797044898693435)))) (.seq (.seq (.seq (.w4 207659656615364938 11611188629673766 16256629781495810 82826642830858442) (.w4 227643671256570050 168254813584038094 102388097075452286 356143281778790190)) (.seq (.w4 350935750057987962 492655424805018 355020628747030714 288163222489206946) (.w4 350938378505233238 221602044038421406 247353451327097786 31040585723486478))) (.seq (.seq (.w4 105060537205719898 64814237088940226 312375267160427418 149818181168864366) (.w4 83815752289684310 194148857816877926 103094370109294426 143345927319791134)) (.seq (.w4 51863824031882470 231587791465548674 56652755426282246 342352893572097574) (.seq (.w4 223565759039350666 236758671086258334 286476958129131874 322369269545507350) (.w4 309696985770563766 23439730662513566 231593610935075374 20904573489882870)))))) (.seq (.seq (.seq (.seq (.w4 225540125381427898 234967990852323018 3307406168490110 70383777284102) (.w4 6825989383061702 159667395911295378 104782322235019030 293373872314196478)) (.seq (.w4 139408425891727194 68901478218668470 193164940883855334 193867391363387450) (.w4 51871215854487114 139543588590521218 71188694568347138 258612284005358265))) (.seq (.seq (.w4 13025508607465718 322359227912618662 86208465469374530 71153634730911110) (.w4 215542579700112286 343332248997398362 193867391363387450 51871215854487114)) (.seq (.w4 139543588590521218 71188694568347138 264517971526752525 146166359322200038) (.w4 56652755426281342 342354426659277134 223570951457941386 51868703075145882)))) (.seq (.seq (.seq (.w4 326970928875114286 286901923763788650 294080252632308510 105626682740249018) (.w4 17385235214573314 2191504915891498 231593499551531014 260267775758903030)) (.seq (.w4 163750303315596046 231590935263519406 248762961873538938 92686345794693002) (.w4 248477762050165378 236792278221528058 136172494411602582 46522310605213474))) (.seq (.seq (.w4 350935994890125330 330247295231820078 136308412952025234 352872463931830) (.w4 100602829580206970 67350127571178325 207102053895965610 154326436521642246)) (.seq (.w4 83249293390186222 77196004922689814 306320875223976862 181340449264962406) (.seq (.w4 351910325190858 40181972441300998 642404987110414 280851732162874306) (.w4 135886187598119578 139545474085097246 356143037070385762 51868703075142562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105626042990530350 177936748994429230 275635326671454218 49189068649341198) (.w4 249460430256931862 37366969475342142 242420343032710138 337991306966801258)) (.seq (.w4 244256660626153706 10635058762553686 248756772911386402 227364575887828874) (.w4 223570951455318526 307338048175803222 106900832191060141 154466880955983754))) (.seq (.seq (.w4 47218288750957430 24990742048738182 136026929571240118 23440383454284766) (.w4 330099798302720558 193867391362210230 280844890307632798 247496628255303414)) (.seq (.w4 221317004237537990 351919167046790 7108662648700942 302374513065132238) (.w4 231584252462310566 105212141059909366 149253616168763599 314199524469311966)))) (.seq (.seq (.seq (.w4 356146528872898206 234225078667780706 178110513564030938 193875818201154934) (.w4 43137292206539898 175147806406413250 243547673152258126 88882477748132634)) (.seq (.w4 355020547348437882 136313463832510670 103664028687997366 309702186875558206) (.w4 42397390958431062 222722463378375818 105067748594487650 67486329658478934))) (.seq (.seq (.w4 193867305446998030 105208825461940454 103657418733325142 136171210454403474) (.w4 19080033681346338 260997674342089854 222577787716043462 42618984316215230)) (.seq (.w4 88317870068799673 166282753434131006 102668008667551238 297740097477215098) (.seq (.w4 31878065724785850 47506867336839362 222577100425337610 86212545879546122) (.w4 10344512490381246 307300527110694538 231587696891333462 309697097622686686)))))) (.seq (.seq (.seq (.seq (.w4 51868703184984274 307338048175804206 66790592061840485 181484145948041110) (.w4 77198779469734574 154320148557269918 194150103523598658 310824637921037158)) (.seq (.w4 174172522417954022 60027336961367150 53834148780247634 31315592250459994) (.w4 642404885135854 330109741374180290 135744423539318574 139407549711453974))) (.seq (.seq (.w4 223569091895562110 227364575779039114 102389080758355394 10629853217757934) (.w4 102673728575477914 7109255546209646 35539404823275382 105913548022030146)) (.seq (.w4 231587684006036890 10636390079996514 104638943241864603 104502904482896454) (.seq (.w4 279019361609653026 49189773025151534 35826278672176630 232719665460740942) (.w4 228207291261592966 356143805647757058 227364575887821730 223570951613121986))))) (.seq (.seq (.seq (.w4 242563619160263510 225646723108119070 312374927972836126 194148866322793978) (.w4 356143805926282742 242571770729666878 82825886946991455 264519341588292922)) (.seq (.w4 231592743449076310 103664028688000758 82833732539095790 14010739676355166) (.w4 265783831238607502 105912903818878782 356143281746939842 227364575811407738))) (.seq (.seq (.w4 51026480314427126 264517610530604618 227370863608665590 318532194210883318) (.w4 260303470460733746 103098282743497358 83818552661837522 139411350957529526)) (.seq (.w4 103659922807918462 105347525923802926 232858968469734302 317864707748862418) (.seq (.w4 16827250499716470 139120736171529606 342354426787728230 248764220457425334) (.w4 129603794 0 0 0))))))))
def a19 : List (Nat × Nat) := [(971,900815593657303070),(714,2341928589623289656345469827908633471150206237009286512669),(631,557138911699656007355801747486),(163,345765935022438858443269958820558740611101),(1879,70729724513342171049500768),(595,900807347117735965),(988,12806838593311155541954549619614934477188601137621051960950801)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 347132178401404809 139161027279260602 258753077294734137 234541045189122010) (.w4 105910996870694262 266071619818816030 206539799889510402 24988594598123642)) (.seq (.w4 347133260811666762 136167662628444382 248762961959259938 51868703310289106) (.w4 202707762312718070 245237034331603642 48914792038474414 49193677149243262))) (.seq (.seq (.w4 215545500045482186 231593984916654238 356143037070385762 51868703075142562) (.w4 278556635779507958 250023337212054450 331093061199535130 223570951426607370)) (.seq (.w4 233273840890743714 34555213193878522 223421525313126402 216497167361841590) (.w4 245238262680851130 312375370399814942 49189244742993402 29210753516639630)))) (.seq (.seq (.seq (.w4 206542535575800750 47646758739844090 136308412912834766 223569091895564726) (.w4 51868703075149706 64292441569044214 356146661863396925 200385708758606434)) (.seq (.w4 53694566681482397 360461834453926 35543029874235870 81425225109020042) (.w4 223569091895561154 252000744409868170 350935994709643038 333027193420972742))) (.seq (.seq (.w4 296325987968418930 232994998932543946 233273149540345182 103090560446699726) (.w4 347132139843028770 231587696891333462 51868703075145882 136729027762005750)) (.seq (.w4 189369928431016146 287456416625393782 343330969214590514 3308320970703690) (.seq (.w4 70392366960698 2040777335310206 193866403721315702 77623302623140042) (.w4 135746180477953574 356143281778659094 103659922888134526 184447188038916414)))))) (.seq (.seq (.seq (.seq (.w4 347135820612308782 49330999203957070 314198966129203426 81426122757183690) (.w4 139407549716827074 248764220457422718 331130994350950802 275818708886822377)) (.seq (.w4 47498964639751417 331093357552279394 135747885469205190 221602044157041078) (.w4 223005372981908602 67595757676865162 343335483152860538 139411350949529758))) (.seq (.seq (.w4 51868703075143550 192606061730047734 139829556030937610 51023096979595862) (.w4 48907778390165966 145880331768238222 336574092127570862 261004769805271042)) (.seq (.w4 331092373841058850 342350758708190202 285915038947285786 215542609481498930) (.seq (.w4 136167662628440918 309696105369243426 350930510121212058 223001181093827706) (.w4 356143036916770442 342354044542949359 215546299134582110 83814803193534658))))) (.seq (.seq (.seq (.w4 136768416943509294 105348849898689713 194157151345902958 205271706581927294) (.w4 231305294281378102 291685014096387886 139407549683007790 248764220457422718)) (.seq (.w4 221594373350299858 215297345586010534 231591480920187741 139545474201102070) (.w4 45956340416219442 221456315806318954 346434018676901214 144050692987097254))) (.seq (.seq (.w4 16262135901261762 230886741137361202 10344512564567998 215267448279468914) (.w4 309699910621528766 356143037070386934 136733473096538266 232710921218856935)) (.seq (.w4 342063558732218386 214382776436858686 252524783067924790 99573785527523582) (.seq (.w4 95637048565106030 139550172573535162 105911503585477990 309699786268020734) (.w4 347804277634574070 225820779819244662 5001612088771238 31314114781708402))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105203894900429734 36522604477618326 48633450144006522 214420622303238614) (.w4 144048051526115474 102108271184652042 309697101801656094 227509153202248606)) (.seq (.w4 67871061034343266 263393377205291310 197954984912951522 48908302343932194) (.w4 270148596138444154 13305411478817558 215265515581545218 223569091933971042))) (.seq (.seq (.w4 231027349658871690 163754696110214958 48913473507501162 102675477615677794) (.w4 7113885334839246 234398297686084126 31321150211031598 636486251252570)) (.seq (.w4 332782877508438978 326449175154861002 135886187600216730 248762961873541558) (.w4 215264927290824914 221598225614186230 332813148364020510 242423366879091777)))) (.seq (.seq (.seq (.w4 232569715428729459 16819614047871250 246652045736090030 231590583210026226) (.w4 350935750057994122 136733520135919590 67352896835524762 207099992311667246)) (.seq (.w4 186415318229523254 187815670772736686 352060622703462 297730175972213294) (.w4 246643163758797990 144048051567796238 332776916030784958 135744423615856942))) (.seq (.seq (.w4 309697101801656086 104789928703499166 227365585213921434 231277034590640102) (.w4 322362449056439966 356146923805941550 270120263437320486 246650112800925058)) (.seq (.w4 260266465883662218 231587868639041062 356143805767815034 193836795354093886) (.seq (.w4 273104306704419470 156714339584647550 199504342782256034 99860912657467698) (.w4 103663315798395282 106900832122509286 356143037070380926 215297345587452058)))))) (.seq (.seq (.seq (.seq (.w4 10633791578514825 70577262101834 252247083453191342 145462036164576430) (.w4 231302558397432986 227512468683954126 246643502790804578 25690276172201986)) (.seq (.w4 136311260743801158 248764220457425334 10628904075466962 233279149419338150) (.w4 351671971789085106 232716483093669253 634382014160050 35537308909895690))) (.seq (.seq (.w4 105913548022030126 350935750057994122 231020911503674274 231449918715004234) (.w4 33330331471255526 344174947576388449 283381991812169746 231590991210422506)) (.seq (.w4 105634194800060298 10667927861002542 326441366831572317 47646707303911198) (.seq (.w4 99010834382428646 221176490117895734 10632726490580414 356146924111594418) (.w4 231027349769490302 351671971789085106 47509508972155957 231305182420870194))))) (.seq (.seq (.seq (.w4 103090517576713198 136304972872885194 231027410017655222 25691539061937358) (.w4 215265051719571834 10353685726990126 256600707115588002 95780362789784318)) (.seq (.w4 248762961819409806 356143638460963138 234398946357189759 65938483507697306) (.w4 23860929411876206 106899328807537582 86204909452468834 29208301132650818))) (.seq (.seq (.w4 231587697089511426 16256629668521718 187402834416703918 97604146626921178) (.w4 245102228112870098 346425986883852978 149536727450458386 348958604551721774)) (.seq (.w4 308855476989658438 35398006148636318 285915734735919874 136311260628320986) (.seq (.w4 248764220457425334 215265051728353434 136737201087515026 280815200272455890) (.w4 350932159198333810 280878244698292879 0 0))))))))
def a20 : List (Nat × Nat) := [(1959,1139543212581200077),(971,109961834364958),(2263,8486515696535917035665),(1523,626470506293033767742160904332),(2204,631425893486019164047154733196),(2290,4564049776689853651713675562827805),(1417,9445881512850645123247),(1529,140201155592222),(2402,386279307115220683745751588893),(1571,5128766862974607908893),(2498,109961632555038),(2031,109962840997918),(163,42207755740043805962245646460561874973),(1995,4219165)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47508130318720249 275784903320603506 322359979511710350 106900832122503834) (.w4 23473695147763594 349526987852159493 188246713930025886 45818017482998906)) (.seq (.w4 777288244069518 317863350539190278 47498964598980686 221310213914696458) (.w4 301674017008191966 136167662628438310 356139476526501666 227367131402543714))) (.seq (.seq (.w4 285908922935617270 221598225804764938 197912409880860882 254813604357409534) (.w4 10351251513870642 227362127779797762 351638333485031358 221595348191352806)) (.seq (.w4 223569091933971042 44262890555680650 326731500504940786 8550083955333558) (.w4 75508581251228685 228071901187214106 293374056998578058 279682879266033534)))) (.seq (.seq (.seq (.w4 49051247663318850 25131067182357134 205271465957204122 309697101801785654) (.w4 356143642660775670 62140765006829730 2889750844348930 8664115270324058)) (.seq (.w4 492592167060326 31455784375093358 6830898801747814 232717930557800450) (.w4 243412154320751566 136308413078119122 227783906440849290 8516922395138970))) (.seq (.seq (.w4 231590359964395322 350935689902361538 221879287482518458 293374886044312050) (.w4 227508693408747390 305798246565618274 161082299704090529 85081736709342798)) (.seq (.w4 65937538417100154 327710456515075082 248762961959260202 243275458335017914) (.seq (.w4 104958184055842698 218777931096202249 154743490577107678 287037309498631726) (.w4 298575541471478630 70577082270818 214422894542528390 313640435841043102)))))) (.seq (.seq (.seq (.seq (.w4 248762961843128418 233416347906156426 139544451940417798 248619724799944506) (.w4 223571990717996870 222550726197057690 48908289630741674 46240453375493574)) (.seq (.w4 34552155087110390 31314093306872762 26676697135256462 222160926676296778) (.w4 356140374085802322 281689306412032610 227790692600840454 221597998291157234))) (.seq (.seq (.w4 344565932383348470 26676825923724534 136311634291008698 233416348141951414) (.w4 8521569712409538 350935689848235562 316703865225814738 194153492009912998)) (.seq (.w4 48907778340492794 289013389553633118 102956295519145850 243275458335021210) (.w4 332925043947579274 228635022929363702 305759136466274982 343758267004556174)))) (.seq (.seq (.seq (.w4 309703711756324642 105912083289020626 313679386879270726 155873728445359665) (.w4 351918889443310 297731116570050574 135746180163904582 356146923999792918)) (.seq (.w4 9221528956115154 282218606566643866 244249986469789710 135746180426963730) (.w4 75470554374805942 281689315004453198 155912662432940102 67204871805801841))) (.seq (.seq (.w4 6827170520926307 5146889232654606 277893461689699226 288725261656459090) (.w4 139548287218162414 356143037070385762 221599771891138822 155912662518667582)) (.seq (.w4 242848276475090985 356146923996520058 344878660684120211 241723609206957126) (.seq (.w4 312375336054886570 51723331266086738 227366169119103726 309697101801661138) (.w4 102960341354879902 281689314914667450 313679386879262790 323212809934021645))))))) (.seq (.seq (.seq (.seq (.seq (.w4 161781962888912854 30610667860991522 351850174808502 31455784306671630) (.w4 297737580555733122 248613033292798142 136311251850172746 102960341246220726)) (.seq (.w4 293367576014425018 223565758974856130 2472477661534782 276312786051209370) (.w4 167980154535085338 233528641021346498 188243187701584970 239756501318437646))) (.seq (.seq (.w4 34836971609328562 493536867975178 208789443700138254 318284622451645074) (.w4 136173430692192882 105626626987467362 281689314914671082 243271691717515838)) (.seq (.w4 231593108727339198 356146923990483014 328562170121462799 8658424330000566) (.w4 36099176512161066 138133864150008790 299146656157336442 206537626705405278)))) (.seq (.seq (.seq (.w4 25835304219122582 136170321366948010 102956295575906186 105905241525128122) (.w4 313643454978793286 324797648468646042 104504429335878433 323210713769509578)) (.seq (.w4 138281761614273182 3456351459806078 12315000558518518 31173368703418374) (.w4 79454776787834 227793402627694566 136308413069205890 102956295575906186))) (.seq (.seq (.w4 281689314914671082 221600747054113142 138319677645068726 8655460979642869) (.w4 300404179632071650 297740986404897654 76632342158188518 231587696985053574)) (.seq (.w4 301389612850678750 324758297989161682 281689315034863938 223572210041821338) (.seq (.w4 200628996163217290 312936967283082626 241022812497451310 236230213144611598) (.w4 30611466819411934 176274659795730442 239330470810689806 214422331901805926)))))) (.seq (.seq (.seq (.seq (.w4 136167740001032962 223570951659657654 105905241525128122 313642690799148870) (.w4 226349835199387802 72130159882080482 194576649594537318 186415318197143862)) (.seq (.w4 48913499252400814 51727690682671118 159675448926608110 356143805926280982) (.w4 9225428788906862 139549816179990674 301392528918386898 231590299806803006))) (.seq (.seq (.w4 271385831473096438 175714969722618210 248478987409367350 239471852570084682) (.w4 102956540227430090 9229015250573802 3734007290634614 48631904172573134)) (.seq (.w4 229051050732326975 352906756689982 31314999578658090 299146656434552850) (.seq (.w4 232710921129629486 138281525323441226 356143281778790174 233416348018483810) (.w4 221599771891138822 287325493406541558 344595759608663899 104504656791543810))))) (.seq (.seq (.seq (.w4 238905092753529174 48908289569266762 227368814862338146 326450515144806234) (.w4 105905035441408930 136308413115334918 350938378419509686 102960341354879902)) (.seq (.w4 223816388406220954 103090500265383398 213713069584097166 93945260773676182) (.w4 49048515828845314 260300510977656670 141936989180598674 233422575642808186))) (.seq (.seq (.w4 221879602128427782 221601958139467842 281693468466289078 44269917130299602) (.w4 351921702476126690 231587696891337934 223569091706693366 221591972344047498)) (.seq (.w4 219171372599942042 48907782770330334 139408962902230878 351960142646025118) (.seq (.w4 8234077261463801 102956561580629982 287070088801360362 12314794677967857) (.w4 34410330935592282 249739633040884686 34453993840124174 0))))))))
def a21 : List (Nat × Nat) := [(1574,13423050782),(60,5128631734093857677341),(681,628944270382462806518251356305),(536,19849750590980353040523),(36,579423645795522274249895575568),(2319,3578961116713105727493),(1039,500955465858082620298930950164468388331551),(2001,109961632555037),(1636,77077691870952947267928111),(1843,33252552281085747751834729460836118056192222552080),(2500,77077655000006993684807825),(2039,279806791223248843762116591647),(244,43769727072482285774187036832106431494116053816194621849577402553348871300259986779897870)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 37655196123988945 16959840188171222 295908156339453954 106894282208518030) (.w4 227790748204731246 293373932556976870 356143805730983806 353328300163144082)) (.seq (.w4 350935749994944950 234511759024398150 227931172281979426 223282256578155210) (.w4 9506401290885338 138704712642792306 217516615128000274 100000653627695250))) (.seq (.seq (.w4 223569091737096634 221879602128427782 231590299843762398 230360680668014326) (.w4 104366792708264641 352271328418674 49048099270886722 105911486452277946)) (.seq (.w4 102958923902554050 227794493544536554 231594319812696226 227643701536433910) (.w4 343759911899437262 351464611847674066 95919412488111426 230323718195717306)))) (.seq (.seq (.seq (.w4 231594027875375326 221597998302701302 230360680668007354 106193536736633109) (.w4 199359494831282378 249606523552728050 75506811505024238 223989436001484802)) (.seq (.w4 56931035170149882 80863434533832098 49053832997963642 242851321833129810) (.w4 243412514921062010 231587696859618014 350938378419506142 102960341354879902))) (.seq (.seq (.w4 242041892074494106 640420471317457 281415046917855434 241998890772797650) (.w4 221601958139468106 342106246523591094 65233447378290421 239052156819539778)) (.seq (.w4 48911966016839418 194149042422875914 220332481851753850 191338746772526542) (.seq (.w4 221734444879910602 139545474085099722 223569091933971042 104782283549386634) (.w4 223990475368890650 39486856834293574 283947114789146446 106334274196020966)))))) (.seq (.seq (.seq (.seq (.w4 342065697642059214 242005234557194014 227794334619739962 342104412508068222) (.w4 39483409002600649 77311657444354 186272892973815118 223425944686500166)) (.seq (.w4 353322244261225978 309699910621534590 356143037070386934 221598560620977990) (.w4 51445039054628347 102248227032475478 284222121590986954 263536975024816834))) (.seq (.seq (.w4 91274349604051158 105907444714775274 139407549679734722 356143037070380926) (.w4 9930589523479406 342069404173671134 281270696438900470 223280087841701890)) (.seq (.w4 223994525565524754 231587692595974586 350935750057994122 221598560620977990) (.w4 223818604694939130 72130159865696482 194575764771512662 312367613726235450)))) (.seq (.seq (.seq (.w4 223709339514505042 75514473810953582 354309751749154878 135886917831434386) (.w4 248762961873541558 281693206478133458 221598560620972962 197570959098321214)) (.seq (.w4 232716869752000545 281412719244679370 106894282180335706 105626626987468682) (.w4 47650078735535010 37648332846995678 25831631977776226 197531827595057358))) (.seq (.seq (.w4 219381945496967606 34133988464335857 105063724298870678 186415215279934330) (.w4 75507155065184942 29204001676007514 77771168481762 319405183861201118)) (.seq (.w4 227367440632709854 104779363194309506 105630608476281566 309697101801656094) (.seq (.w4 356143037070386934 144721920058526574 3029002273363430 213713069383155946) (.w4 141941700644245886 223565758928195450 8662118207396734 105913547807588362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 315892721023788790 168924980019797830 247067807198677990 237503215375687114) (.w4 98870952551453054 48907774045390202 308573469483534174 227931133694648470)) (.seq (.w4 243412738374969158 283806785611441706 102960341378343522 226941684873894042) (.w4 139545474001609346 35536226555205842 98913979541299006 192606247467293061))) (.seq (.seq (.w4 117869826412061842 250310228117357162 128004407237610810 126315600326495594) (.w4 124767500838178778 123500889211342226 123641639588793774 129834123430530646)) (.seq (.w4 121671542381809038 126597723847200246 132512701258337958 133493164993613158) (.w4 134478280168508726 193728724111920398 135041139928272110 114212008831814846)))) (.seq (.seq (.seq (.w4 135322567598215174 95775324944928162 241161204659326762 173884661038913990) (.w4 330105119991468562 98877283250544298 159669796750950550 112945852473871870)) (.seq (.w4 111258686218112122 109286003442388038 107880780335877142 309696118263319538) (.w4 226941684873891602 129553228449782170 139404813932892138 221599286691827582))) (.seq (.seq (.w4 14003450964934902 12737835765924758 493128850407426 37936370360845302) (.w4 136312845292339210 105908222341880246 133817035676785566 223289970502738325)) (.seq (.w4 223993434674760562 223005557802473578 356143281746939610 141943242703970914) (.seq (.w4 247634433446711162 15270045610220930 35536226560180290 960687645990718) (.w4 51722764452304901 104358860136449390 334610806960101986 309701504221651578)))))) (.seq (.seq (.seq (.seq (.w4 221594317515725726 310829452745056070 223565758842343362 318673030258428802) (.w4 242428705418583330 262447298905706938 310438640801620597 25826778891486469)) (.seq (.w4 222864605594327210 330101190064808566 262410353503961106 231591648286018482) (.w4 9086160178315466 351914588708282 226942432197936114 248760273356392714))) (.seq (.seq (.w4 350935750057994122 82831414529004367 105350018312115022 330108371171085210) (.w4 309699910743949570 281692845700881310 265789672602011914 2322385487069202)) (.seq (.w4 105913547807588362 7142455547864822 243837171263284705 247630752818206942) (.w4 352108067757442 350932159438980082 7114048617914242 267799124591058758)))) (.seq (.seq (.seq (.w4 243270235517421153 263398591351818538 309695370940057022 81423399535451038) (.w4 141943242768455986 86201739664887674 223570096636106946 9648688054773642)) (.seq (.w4 223007211101427934 7151024117448906 311526672037780333 242282672340409822) (.w4 106896906635516514 223569091933971042 283797362370750346 279688784900203282))) (.seq (.seq (.w4 138698291851495234 25128365700618894 205271465958777418 309700095255454906) (.w4 281692905730418422 102397391419932874 30617719428454562 269730485276968010)) (.seq (.w4 308716354402067878 103520787158473598 100000623676169070 248764220384677666) (.seq (.w4 139541436873385866 330810422290880674 283805741939760606 217551735259473450) (.w4 324057346251103729 247074082083242370 308745792407929590 0))))))))
def a22 : List (Nat × Nat) := [(2001,13423050849),(2205,39050535013906948067863274665258770449),(50,15772221596),(1911,900805697045266461),(2350,67707225465339113668485232),(1545,77076400481774195072827421),(2193,470631977448376065164189654288039711070807360740072474124284469764686363756707845)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 330810104538667613 136308413173143882 221597998297848246 281695723261591754) (.w4 99017779341139422 139411191928653922 7114065949167486 233668837458123526)) (.seq (.w4 289574952268403234 179090861418941310 100000653740938374 243405703333220794) (.w4 227931314002667402 308718171429348538 221597998233363218 186972375616886851))) (.seq (.seq (.w4 78749924227752514 66078975998888658 168962924696111134 247075387588412726) (.w4 218502198518285046 217512934325033230 221882071723091130 283806785549311454)) (.seq (.w4 248764220457422718 221594317515725010 237607493942189894 223568284382732470) (.w4 269063489946717038 320394190083129401 269028125193738422 356146923999792926)))) (.seq (.seq (.seq (.w4 243405703212767442 194149098253884895 222864755864175982 302243215923678106) (.w4 106335352431122762 309696105369247198 356143037070386934 104779277238733678)) (.seq (.w4 269061656015995138 247074130425882165 222302115136610842 223570951659657654) (.w4 7115839634876150 269026471643906306 95641433658009143 197922404474096406))) (.seq (.seq (.w4 254532129380698878 2043899775880070 284078622624128530 337851003276301138) (.w4 307166640225716346 222583564343517646 159677183961931422 309699910621400850)) (.seq (.w4 102960341354879902 243405763416621258 350937137255749786 3314510297867831) (.seq (.w4 328692612359848174 301390089531104878 153339387355169026 65937005858195942) (.w4 94337070222220354 225533321964096134 258607988878674642 233557042448239406)))))) (.seq (.seq (.seq (.seq (.w4 103800759172671194 302375221956254786 47506867336839362 76360397708657374) (.w4 86208925038352574 227371916109356482 309696105369247198 281696951589611254)) (.seq (.w4 223565758719139986 221598603569865078 246370433261542879 221598603569864518) (.w4 229904147109684791 223572368987725470 243405763142557510 76641871693453466))) (.seq (.seq (.w4 3449419260929843 276206943990653198 304064784578969830 353047297641095530) (.w4 86201713793768138 25550805839454606 214420579559742026 136308413141686594)) (.seq (.w4 350938378389100982 102960341354879902 9086765678010182 269022833786297094) (.seq (.w4 65938534988292715 94900634448502398 71708733322102134 234225220315712098) (.w4 172762175431182350 248762961788605702 9077785226451154 281693511112269278))))) (.seq (.seq (.seq (.w4 48389221338781850 97888946888706545 240734547121736290 23855895709549918) (.w4 320398115698311170 232153709310708114 248756772822525494 7116196117161866)) (.seq (.w4 24849364575391614 221599772019204714 280113290942290358 200769313641138106) (.w4 65938483339790294 48907782635193718 73819078306498618 106893040907526170))) (.seq (.seq (.w4 7116196252951138 350935870236856190 68224578723584770 300968319419620369) (.w4 237501553242734698 36100370730125202 71096992203582 320398115698317646)) (.seq (.w4 289574900655135050 356139476437765918 24843411550970230 221599772019204714) (.seq (.w4 289613070332533174 324613986953663885 248764220261998078 356143036918989002) (.w4 39340335151226367 230740561713504618 227925142027043074 49331000322202015))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188837155759396086 230749465418079045 12737633935492194 227924364561161710) (.w4 25550805839454606 24843428849323806 221599772019204714 274656078422284726)) (.seq (.w4 86208654658832690 270156318687435678 269028546062263862 23901057271267530) (.w4 21610675747756737 25826778965017178 188800068917074286 82832393622461950))) (.seq (.seq (.w4 227509574047041938 309699910783280694 356143037070386934 221598603569856714) (.w4 104640699071569374 88174078776904470 181486679978739514 143345515034382214)) (.seq (.w4 260303126616805350 323774926512915826 67485182665098842 285489205797389686) (.w4 275642885813900698 53553309648493678 242562553972459346 227362991041874018)))) (.seq (.seq (.seq (.w4 269022833868606338 243408683994382594 136167666901125974 309697097390561718) (.w4 102960341378344694 7116196283619482 189616010614607742 258612618855121498)) (.seq (.w4 284789465429383366 9359045331583338 309696105453658914 308854180106668434) (.w4 16263450073172274 221598243048462718 281692888575711434 356143037070383878))) (.seq (.seq (.w4 192996115635437770 153623475012964710 192606062578703542 348965759940100458) (.w4 274656026995656006 223712651100888574 223986240481600454 25544350417493526)) (.seq (.w4 106897189901506942 350938378419507066 86210372625570718 281692888575711434) (.seq (.w4 243405703338072274 268070025399671167 66922713737403493 193867391363385902) (.w4 256079898154174726 48908289471881902 75513065166410790 268041382090311102)))))) (.seq (.seq (.seq (.seq (.w4 223287032611412286 223007211180859038 221599771799132934 223565759000943518) (.w4 290946396763530998 91552568792258446 351774849231947990 249042379525135842)) (.seq (.w4 231172167325125582 243134720846404314 356004137928038610 228075560479922603) (.w4 156858220008806818 231309215590320954 49048726324583778 238911294670577226))) (.seq (.seq (.w4 308007139339340678 227223812695074050 86490778280598270 310825668875724682) (.w4 141941700681994214 139551929420943226 353613400099688431 231277339421776246)) (.seq (.w4 143492712357502702 141936241856291458 283804565151357242 356138853670522746) (.seq (.w4 332924653149853906 107180954193962174 105206270030323074 93103773634337366) (.w4 49329982253107526 216672203113170554 275641313887981430 103093377937512502))))) (.seq (.seq (.seq (.w4 244257356638265906 350935861654398834 139552084088396542 223572368747731870) (.w4 291861421279875054 82965516166832585 243134720846403742 223572368747731870)) (.seq (.w4 26255231751854239 239473922687441222 76212508990839226 309140847815104674) (.w4 102393289714899298 136173980510265446 223572209969073954 356143268998619010))) (.seq (.seq (.w4 83534938766616079 223572368747727138 163862154170796298 353187772978103866) (.w4 223568434808823150 163858000942147318 229342528436897338 279576526058622958)) (.seq (.w4 350935749981185930 232712682058620802 143520286044792334 285211583542139745) (.seq (.w4 264665804209456494 102396347804096846 247346146564968430 310827331067380722) (.w4 141936989045070130 102815802739199774 4380119734586 0))))))))
def a23 : List (Nat × Nat) := [(2204,42041724006836090328618797024605733003),(2400,77077728877066276656627899),(176,386271447953510387608398831621),(1951,4787193422950786419176943297593483),(1639,33618552228350137854663458348943735593852398198813),(1904,626062474973798417),(1588,1638556),(1642,918844286823825438),(2524,61964827601459152312057872),(1575,1085496166815694993),(2435,900815590502432798),(1986,1361806587434073813812904067152),(1019,12706325284759507309158057198798884935542396619381243503968286)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139411346562158573 231163964112703358 342769397945411466 343471333013098479) (.w4 60734838506325626 353189753116493370 136308412979417530 223568920135276982)) (.seq (.w4 106338041098870658 194122960439810518 192038083444671854 353604651093792782) (.w4 243134720963713398 231168916242634962 342773254716860298 159923750571550598))) (.seq (.seq (.w4 107174550486191030 186975673965810214 217097005537891530 227227446188377582) (.w4 102395475869509510 243130666388489658 277051179852831042 49330136918462374)) (.seq (.w4 70018998622684806 85077609200682978 56090501266081134 31877399774693050) (.w4 33714249909469186 136172606016258058 358954174865152438 106896945057177474)))) (.seq (.seq (.seq (.w4 195278025056692106 350935749821802378 228497412274034095 249740840079402266) (.w4 34832887029105546 83671033135300610 297731649145996146 216669613291144826)) (.seq (.w4 60589200569346010 106900832122507038 283803967919826826 342773254833115002) (.w4 353183851750041478 47365786564593339 31878065494369470 73579447779658))) (.seq (.seq (.w4 98032463355779158 58900419186722158 218080029043005454 60595565480581282) (.w4 232713816043621214 356002531510265358 102811997486911262 223568920135276858)) (.seq (.w4 178676323044403082 98596955290406814 92541313298014286 351776438369853014) (.seq (.w4 79590311921523622 269161943362112042 221883519033345758 353613447459313842) (.w4 241864441322605422 91591743429613882 350933254625369573 45216246595659658)))))) (.seq (.seq (.seq (.seq (.w4 312799227855045834 144751777488509522 233420075915219166 138701122165999830) (.w4 269161943374702038 232716371551918846 61860897412418090 353613447459313842)) (.seq (.w4 350935994797984622 211849742063048914 49189257617278598 243134720696452958) (.w4 211922244438661330 55240965325133481 65096794421659414 210620117652937294))) (.seq (.seq (.w4 138560290025574622 106334274498271898 50174553206360618 61860897398785394) (.w4 344321646491670706 243134720846404022 353611600625998034 168922965563738990)) (.seq (.w4 49050199713581938 101128348677905266 26676701411351270 343058410588412242) (.w4 227227742413464174 283808013891476222 91552878273042762 231169435899992370)))) (.seq (.seq (.seq (.w4 281405692446048654 222541582211681218 350935994804021050 316872583356523119) (.w4 239188221344814210 54959782442769414 242282672183646250 243134720846406298)) (.seq (.w4 356138853772234618 353328423727110354 353613649209402130 311635378666015598) (.w4 353611600583131534 242282380295211886 222155570916663919 279576526095062842))) (.seq (.seq (.w4 353750499868347330 318288539632213530 26111534117522382 341787791823021334) (.w4 102956892387484946 271137593952636794 136170471600627430 318288539632209698)) (.seq (.w4 100040038356421582 75933138461203005 227932855782411166 318281989718219082) (.seq (.w4 224976002730888142 100039879565188634 181063411019752121 100000765107176770) (.w4 353746844729022958 227790580861836826 350935994709643038 224096132511769430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49331000154724950 339676707955608286 297731112246248738 288161508679158702) (.w4 341647195926894782 318284953313679610 106334128481443354 136308413078643310)) (.seq (.w4 283807854981093814 248760565247715138 223572368752445850 285207790926994151) (.w4 49047828800152250 221874667102340462 278877967026423518 226947702073662050))) (.seq (.seq (.w4 350935861537343754 102960264101567230 86490778078878122 102393345665731114) (.w4 105207196638747366 352056607632328046 138985341568484070 216251631540046762)) (.seq (.w4 221879773839956022 221738890299508446 227223812638973678 353611600520750838) (.w4 86490778164333422 102393345665731114 9506958687574758 160511356732246926)))) (.seq (.seq (.seq (.w4 54822373560354978 78182808006755830 216385385292825974 213860021743453550) (.w4 308435163172379942 102815368878168226 353609891123763514 356138853772233582)) (.seq (.w4 226946593854527698 139545474001609346 231169435899988522 35536226558083318) (.w4 281405701036245102 226488438113373122 282958619630442290 183172802574224142))) (.seq (.seq (.w4 86491847491652246 353609895291329254 231169435899988846 249598998635413506) (.w4 281405692446049334 105908222230728482 278596492070558166 139404813979951674)) (.seq (.w4 66218489449746302 275636396066933470 243130936853863326 350935749981185930) (.seq (.w4 334190711877309527 231164466721531638 217378690917539566 241718352293437291) (.w4 328414199999564486 95355238357337174 217378691035635562 39759497957678006)))))) (.seq (.seq (.seq (.seq (.w4 633320853143986 35537308911730698 105911885884235138 227223937193021218) (.w4 86490778175481590 242286409090927146 353611441592798158 336398248834304878)) (.seq (.w4 339820232987706102 231587696891334982 289011388136234882 227228687412562858) (.w4 221875289745333150 58759406824655710 58900148649007190 46241067460265058))) (.seq (.seq (.w4 137718755588112394 493515624095702 102960264114537342 194150575921764778) (.w4 138983314244306286 243125898975059674 15277411604437202 240275012550593066)) (.seq (.w4 47359635931206854 278594116687956966 221879584839637038 98030350125439902) (.seq (.w4 48912202165716350 277890412191745658 350936346827626550 15277411604437202) (.w4 107176752491498026 334470180916373254 98029585751017694 58477936138192242))))) (.seq (.seq (.seq (.w4 138983314244830842 221879305702809622 223568920135272158 231164466721529730) (.w4 242290454703709086 52717168605888946 274651220920698222 243134720846405274)) (.seq (.w4 223572368747731870 339107354308150747 34270538375561230 33566945664506810) (.w4 325884567036698590 106893268526768346 283803967919826826 147986265939450598))) (.seq (.seq (.w4 278311542382992086 136170291293919702 227935072108089122 102960264049401582) (.w4 99577671213095338 218920077362270510 243134720846400478 86490778079006586)) (.seq (.w4 344704251721230218 334184376820367630 96903685671295270 288443112324400514) (.seq (.w4 48907924414728822 58900419186591102 216672662865774214 151792770820282422) (.w4 138982502666273510 24353090 0 0))))))))
def a24 : List (Nat × Nat) := [(1387,1173708006509351487375278669983),(1642,109962840244254),(1007,71031919074767577669779616),(650,112163609231424),(2214,1085496166815695041),(1721,109962840899648),(1979,109962840637504),(108,129206039461952),(1576,109964116213824),(374,8633999574382656438417),(688,10304702095771988955647095589871770),(185,11349318402423788903424365597188862089955265830109516188907361634259106819718913253017124097480308476768600326158)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 106891730967528165 223568920020061034 102397391278513054 278315506440149734) (.w4 227790396213238230 350935994709643038 102960264096717134 81282570707507626)) (.seq (.w4 65938011040325854 52567069290988910 223568920135276858 166107026207087518) (.w4 212586104592729566 186972233676167250 217797918504065094 227223812472247634))) (.seq (.seq (.w4 248757769354553078 225116435511576986 181062985703266559 334188139003978426) (.w4 221882290663005926 231587696891337034 353611441592805110 26109971843582830)) (.seq (.w4 227511158845375223 103794711768009598 315892394601153254 278596813913135266) (.w4 353609890982599398 136308413068282734 177652950560872886 286904264196948126)))) (.seq (.seq (.seq (.w4 354454805681209402 354176740948902166 159677188401862834 223572209969073938) (.w4 103378146222250410 150527288728688750 103660227668808122 242843057997814078)) (.seq (.w4 317011280711422135 355298590703950398 104640631233122486 157420711399721150) (.w4 310540044846570358 237219601623616462 90145193910012638 64530193626892610))) (.seq (.seq (.w4 49048515828845482 287880553274744446 227223812678949622 231168263407606526) (.w4 356146722001197982 8663466711783634 105913547807588362 263256710317975286)) (.seq (.w4 49048507270629202 51870485582910682 287604511616337466 2330546185771346) (.seq (.w4 81425224833761290 135746180254206914 283804565036145078 248764220384287038) (.w4 223572368987851162 283806656648748667 311706729989347754 159249259421305665)))))) (.seq (.seq (.seq (.seq (.w4 69737545259356914 180642792084936950 97323076554398338 54679093437729410) (.w4 48911914643162962 51872250956682754 243130945453622842 350935981909548930)) (.seq (.w4 356138853772234618 139549597311244498 260682596865615418 228631093043337258) (.w4 264666933857425758 5146429824239042 102115555670957690 223568920135276982))) (.seq (.seq (.w4 344356504381499274 140951680704386005 105067847369172142 96337115290602390) (.w4 48915801592367426 313778557666002290 227228055908589026 283808013891476222)) (.seq (.w4 344321667964279102 243556489869760938 231309125416068443 136308413184547682) (.w4 274651740740065718 353254865176986 344036022509569010 167832648459820930)))) (.seq (.seq (.seq (.w4 52710521153069626 227227613599305594 50174935426598422 66077747653051894) (.w4 350936329821822194 223568920023735002 356041168899745674 236798153754220229)) (.seq (.w4 136308413068810902 274651740740065718 281405692446049570 75655834150970930) (.w4 209913041325855394 141943242728736370 86486324197920634 51724151770908886))) (.seq (.seq (.w4 49189425116677854 66077747628935002 223568920040119538 265793611109443466) (.w4 227368793388420034 350935982018468590 103371975399213875 243552685384864210)) (.seq (.w4 100847140026522474 209913234831121278 61859247934737310 103661821071009330) (.seq (.w4 82967955866454878 308293579368636030 139545474001609346 53692883025987366) (.w4 54819268247226582 187817311450498422 248761467156366702 51727849737755390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 17099963501969654 35536226582469558 106897189901508414 241858982302525322) (.w4 344321667964279102 91276302466914730 355724269150210710 241724713149209462)) (.seq (.w4 353254633579282 265784239293270538 82966761867124542 260720528751397130) (.w4 355864173251206782 139404740907698586 227371920301431514 231587696891337130))) (.seq (.seq (.w4 223568920135276858 357412722802272138 222159307554858927 59189500794050930) (.w4 147008632476470130 231588409824183866 35536226549303562 310828151257243454)) (.seq (.w4 50740123142000578 343049640103839794 274652414816885334 66077747656591770) (.w4 243130937000271514 231172231901288762 230846919390602998 237215289546973366)))) (.seq (.seq (.seq (.w4 86491568320875450 275636387476736322 226946254789614494 223568434808822526) (.w4 243975141643233014 102107571391896410 223568434572890554 105067589873903350)) (.seq (.w4 222583783364397359 105062551621409158 102813607979064958 86490778175478074) (.w4 223572368882476974 281405683855857970 177507175075875778 330670955971939162))) (.seq (.seq (.w4 47646586941809742 343052281670081086 229198045887799718 135746180389479878) (.w4 260300807480354698 139548287202824130 2330279818897326 12737827175728418)) (.seq (.w4 105913547807326210 66113451738736374 56093937281605193 314201337097951406) (.seq (.w4 80010758981093842 82691398416271642 223572368747731382 139404813979945226) (.w4 77423560822654 35536226549302250 82588430892080958 60878350462555301)))))) (.seq (.seq (.seq (.seq (.w4 222583396834024214 159668697103145350 81423459780732810 141941700681863142) (.w4 357407110354112378 35536226549307818 66122144754507582 137431611437425825)) (.seq (.w4 227794093893556394 9928987490583254 231587679733358574 231172231901292426) (.w4 353254619807990 247630752791856114 350932159424431958 222297562536781335))) (.seq (.seq (.w4 103796399752676722 231586060674473358 81423459900787098 139404813979949362) (.w4 77423560822654 35536226549302250 82729168380436286 82690290399516853)) (.seq (.w4 351914649396758 231586769313661938 195240098497111798 139266425627543930) (.seq (.w4 200910055556973946 243130945451399210 56094757756014458 275601754215356626) (.w4 36804345802458962 37648410039753650 336573705549450158 251995839504784778))))) (.seq (.seq (.seq (.w4 216112504418542670 296466639731104618 84097639667014118 136172421313927546) (.w4 227223937193021218 104785882862528246 356143269099805598 105208893206792022)) (.seq (.w4 48909423447838762 275637577198409782 106897189901377150 243134720846400362) (.w4 223572368747731870 332921634926665371 327011717013638058 227506400104489418))) (.seq (.seq (.w4 34552202527317658 186273184746636218 84097428942559558 136173856036034978) (.w4 227223937193021218 357405491167438582 66083073670060458 250171019738129819)) (.seq (.w4 58341927658392510 48906644457324914 194147367334379530 2040777335178810) (.seq (.w4 340239881261747118 159675581869269266 356143281778790162 231172034332793146) (.w4 48908289630971335 1875 0 0))))))))
def a25 : List (Nat × Nat) := [(1599,77077655000006992611066001),(1642,1638464),(2539,918844286824480833),(469,1058455875272966256),(1958,58493090672496272402378619179093467230),(2406,596747551720571643413392007198),(2417,38884077265906148060789077282673377297),(468,19886729634875973075101)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 356142139394426705 65981407375726906 207379702056815361 161921746805656122) (.w4 139409967740160430 223564139741515646 314733695175297810 48489332657429366)) (.seq (.w4 105066047886530746 58338186655503490 65937005925303826 225532480361403790) (.seq (.w4 216816191933056694 231587684028327422 248757765059582266 139550172895316378) (.w4 103797121250305966 293413188557932090 103097092925367245 227227742572454702)))) (.seq (.seq (.w4 356138853755856630 92260262488676562 336576961318816454 82264053569227694) (.seq (.w4 58337194355393902 233279269688772234 293374074126926554 229198045962765882) (.w4 338687933475268038 243134720846400478 231172231773625246 338721966794549130))) (.seq (.w4 231590553189423285 204817132537849590 281265363287214798 2047683640500230) (.seq (.w4 353330241579195154 231587692595974586 357409674565592822 218892762569048346) (.w4 138980062958786470 200910055556973946 350935861531580458 231164522434992894))))) (.seq (.seq (.seq (.w4 252521282871303070 169809870938244866 227227742411233450 248756708598028498) (.seq (.w4 105634353640712110 47646521478453618 65937006002505338 227503866066568646) (.w4 103803147179861174 229191779535357698 102956595944433466 102815802883909018))) (.seq (.w4 357413561387522362 224098168288778666 237500552707115946 58341549608076654) (.seq (.w4 243975323339130550 56084381154091798 275780002776946862 136308412979417530) (.w4 243134720846404022 231172231773625246 291680461311780746 224127656603587023)))) (.seq (.seq (.w4 48915079923302402 60874824398341754 231309314391475770 102109942131136694) (.seq (.w4 350935861534462394 357405491167435518 66083073670060458 294640714848378978) (.w4 357413720349940570 102958374113188266 103521185553945038 16123313680622206))) (.seq (.w4 66083266819201634 135746180430762446 223568920135276982 135783546707453834) (.seq (.w4 49195579887788029 105913762703410542 297880594287758254 231583878816924126) (.w4 104786479963380026 231172231773625246 105626730066683786 39019811296582102)))))) (.seq (.seq (.seq (.seq (.w4 353057084480438 231587697026597874 106338040966751990 83253463738254443) (.seq (.w4 195275861446297878 288161508576793990 248757765159983418 223572369000040858) (.w4 39761572521642958 11195624693635406 135748362047789526 139262225132587347))) (.seq (.w4 39761572756130130 11195624693635406 135748362047789526 83995805885204026) (.seq (.w4 49195579887788029 227226600037614958 248756708497630966 223572369000040858) (.w4 39761572521642958 11195624693635406 135748362047789526 222154909507946759)))) (.seq (.seq (.w4 137861602091272530 34833557055669334 352314053690478 297731116570050574) (.seq (.w4 227925575795411886 232709778658886094 136308412951364966 106334227263068598) (.w4 50740349670100754 256497193035040110 81423562892582254 227227742413458370))) (.seq (.w4 248756708479408894 16821375037941678 244119883268562370 102253981372878610) (.seq (.w4 48915080074035202 102813607979064442 223568920135276858 356147121584278434) (.w4 244116228051766222 272792265667710738 49189532712502978 227226600037614958))))) (.seq (.seq (.seq (.w4 231172231773625246 135748757238523786 56091716817197362 78008004191656146) (.seq (.w4 198516345561353118 49048507248740530 272125874620925562 305338066358836058) (.w4 56088139111009198 243130945574211358 139403680150788306 268035059919693742))) (.seq (.w4 227509075687578026 138742688886099814 243975142698193969 138704321918075582) (.seq (.w4 268041996432382274 136309130207625694 223568434572892598 159706007622461174) (.w4 49050285391811929 216668569570575466 230888957177304230 223568434572896138)))) (.seq (.seq (.w4 227924858558552238 105909102632049010 260298359270738186 350935994712526786) (.seq (.w4 102850974432300926 185989244556485749 147432193562058814 25550805771689454) (.w4 12744359916407662 633320853144630 35537308911730698 281412719145586666))) (.seq (.w4 141936989045071078 356139476526501666 139411191925119290 105630269244379006) (.seq (.w4 229197955701473742 336545514584084922 47504264748145106 159954935369239514) (.w4 194153307418725294 2597460710906 0 0)))))))
def a26 : List (Nat × Nat) := [(468,77077655058556538089455770),(708,42374031005782319296903296134587482144),(964,109962840899696),(282,60451013856181566527111216),(750,109962840899681),(1134,109962840899601),(1628,129206039462032),(604,66897048294831366713024164824146851479097762446150729162948688961873843523324733209042960)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  rw [seedExpand, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2818502ca0514092810501ca0314052808500ca01140027fe4ff89fe13fb27f44fe49fc13f727ec4fd49fa13f127e04fbc9f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee8a87150829e453a0a6c14d229905318a62146c236c454082b0de418b82fc058e0a7414e016281f8 else (if page < 2 then 0x28dc51b0a35946a28d251a0a33946528c0517ca2e945c28b45164a2b145428a65144a27144d2898512ca2514492890511ca22944428865100a1e143a287250e0a1b9435286850c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465084a10141f283c5074a0e141b28345064a0b9416 else 0x29aa5350a6994d0299e5338a6694cb2992531ca6294c4298452f8a5b14b5296652c0a5794ae295a52b0a5514a8294e5298a5294a429445284a50149f293c5274a4e149b29345264a4c1497292c5254a49149129205234a451486290a520ca40948028fe51f8a3e947c28f451e4a3c147728ec51d4a3a1472)) else (if page < 4 then 0x2a945524aa295432a7a54f0a9d95392a7054dca99952f2a5a54b0a95952a2a505490a91151d2a38545ca8b15152a285448a8895102a18542ca8515092a0e5414a81150029fe53f8a7d94fa29f253e0a7b94f529e853cca7914f129dc53b4a7614ea29d253a0a7394e529c85380a6f94de29ba5364a6c14d6 else (if page < 5 then 0x2b48568cad115a02b385668acc95982b2e5658aca95942b265644ac8158f2b1c5634ac495872b0c5614ac195812b0055fcabf157c2af455dcaba95742ae655c8ab8156e2ad855acab515692ad0559cab315652ac8558cab1155f2abc5570aad955a2aae5558aaa95542aa65548aa895502a9e5538aa6954b else 0x2c0e5814b0216032c045804b0015ff2bfa57f0afd95f92bf057dcaf995f22be257c0af715ed2bd857a8af315e52bc25778aee15da2bb25760aeb95d42ba65744ae815ce2b985724ae415c72b8a570cae095c02b7e56f8ade95bc2b7456e0adb95b52b6656c8ad895ae2b5a56b0ad595aa2b5256a0ad315a5))) else (if page < 9 then (if page < 7 then 0x2cec59c0b37966e2cd859acb3516692ccc5990b3096602cbe5978b2e96552ca8594cb2916502c9e5938b26964c2c965928b2496482c8e5918b2296442c845904b20163f2c7c58f4b1d96392c6c58ccb1916312c56589cb1296242c465880b0e961c2c365864b0c16172c2a5848b08160f2c1a5830b051609 else (if page < 8 then 0x2dac5b54b6a16d32da05b3cb6716cd2d985b1cb6316c52d885b0cb6016bf2d7c5af4b5e16b82d6e5ad8b5816af2d5c5ab4b5596aa2d505a8cb50169f2d3c5a70b4d969a2d325a60b4b96962d2a5a4cb4916912d205a3cb47168c2d165a24b4396862d065a08b40167f2cfc59f4b3e167b2cf459e4b3c1677 else 0x2ea65d48ba7974b2e925d18ba217432e825d00b9f973e2e7a5cf0b9d17392e705cdcb9a17332e645cc4b97972e2e5a5cb0b95972a2e4c5c90b9117212e405c7cb8e17182e205c34b86170a2e105c10b8197012e005bfcb7f16fd2df85be8b7c96f82de85bccb7916ee2dda5bacb7316e52dc25b70b6d16d9)) else (if page < 11 then (if page < 10 then 0x2f6c5ec8bd897af2f525ea0bd397a42f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e4cbc897902f1e5e38bc6978c2f165e24bc417872f0c5e14bc217822f025e00bbf977e2efa5de8bbc17772eec5dd4bba17732ee45db8bb6976c2ed65da8bb397662eca5d90bb197622ebc5d74bab9756 else 0x30366068c0c9818302e6058c0a981430266040c07180d30186028c041806300a6010bff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85fa4bf317e52fc45f80bef17dd2fb85f6cbec97d52fa85f4cbe917d12fa05f38be697cc2f965f28be317c52f7e5ef4bdc17b7) else (if page < 12 then 0x30d461a4c34186730cc6194c32186330c26180c2f985c30b66168c2c985830ae6158c2a985430a66148c28184f309c6134c25984a30926120c239846308a6110c211841307e60f8c1e983c307660e8c1a1833306460c4c18182f305c60b4c16182b305460a0c1318253048608cc109820303e6078c0e981c else 0x31866308c6098c0317862ecc5d18b9317062dcc5b18b5316862c8c5898ae315a62a0c5318a531486284c50189f313c6274c4e189b31346264c4b18953128624cc491890311a6230c45188931106218c42988431066208c40187f30fa61ecc3d187930f061dcc3a987430e661c8c38986f30dc61b4c36186b)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x322c6454c89991232226440c87190d3218642cc8519093210641cc83190432046404c8018fe31f863ecc7c98f831ee63d8c7a18f331e463c4c7818ef31da63b0c7598ea31d263a0c7398e631c8638cc7118e131c0637cc6e98dc31b46364c6c18d531a66348c6898d0319e6338c6618ca318e6318c6298c4 else (if page < 15 then 0x32f065d8cba197332da65b0cb4996632c8658ccb1195f32bc6574cae195a32b2655ccab195532a86548ca8994f329c6534ca599493290651cca3194432866508ca0193c327664e4c9b9936326a64ccc991931326064b4c96192b325464a4c941927324a6488c909920323e6478c8e991c32366468c8c1917 else 0x33ae6758cea99d433a66748ce899ce339a6730ce599ca33926720ce399c63388670cce099bf337c66f4cde19bb337066dccdb19b0335e66b8cd699ab335266a0cd319a433466688cd099a0333c6674cce199a3332665ccca999433246644cc8198f331a662ccc49988330e6618cc21982330265fccbe997a)) else (if page < 17 then 0x346268c0d171a2d345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0c1a17342c6854d0a1a1134206838d069a0c34146824d041a07340c6814d021a0133fe67f4cfe19fa33f267dccfa19f333e467c4cf819ef33dc67b0cf599e933ce6790cf119e133c0677ccef19dd33b66768cec99d8 else (if page < 18 then 0x35166a28d439a86350a6a10d419a82350069fcd3e9a7c34f669e8d3c9a7834ec69d4d399a7234e069bcd371a6d34d869a0d331a6534c8698cd311a5f34bc6974d2e1a5b34b46964d2c1a5734aa6950d299a52349e6938d269a4b34946920d239a4634846904d1f9a3e347668e8d1c9a37346c68d4d1a1a33 else 0x35c46b84d701adf35bc6b74d6d9ada35b26b5cd6b1ad435a66b48d681acf359c6b30d659ac8358e6b18d629ac435866b08d601abf357c6af4d5e1ab9356c6ad4d5a1ab135606ab8d569aac35566aa8d549aa8354e6a98d529aa335446a84d4f1a9d35366a68d4c9a98352e6a48d489a90351e6a38d469a8c))) else (if page < 22 then (if page < 20 then 0x36786cecd9d1b3936706cdcd9b1b3536626cb0d959b28364e6c98d929b2336446c84d901b1f363c6c6cd8c9b18362c6c50d891b11361e6c38d869b0b36146c24d841b07360c6c14d821b0336026c00d7f9afe35fa6bf0d7d9af935f06bd8d7a9af435e66bc0d779aee35da6bacd751ae935d06b94d721ae3 else (if page < 21 then 0x37446e84dd01b9e37386e6cdcb1b9337246e44dc61b8b37106e1cdc31b8537086e0cdc11b8036fe6df8dbe9b7836ec6dd4dba1b7336e46dc4db79b6e36d46da4db31b6436c26d80daf9b5e36ba6d70dad9b5936b06d5cdab1b5336a46d44da81b4f369c6d30da59b4a36906d14da19b4136806cfcd9f1b3d else 0x38447080e0e9c1a38327054e091c10381e7030e051c09380a7010e009c0037fa6ff0dfd9bfa37f26fe0dfa9bf437e66fc4df81bef37d86f9cdf29be437c66f80def9bdd37b86f68dec1bd2379e6f38de69bcc37966f28de49bc437866f08dde9bba376e6ed8dda9bb237626ec0dd79bad37586ea8dd39ba6)) else (if page < 24 then (if page < 23 then 0x39147220e429c8439047200e3f9c7a38f271dce3b1c7538e471c4e369c6c38d471a4e341c6738cc7190e311c6138c07174e2d9c5a38b0715ce2b1c5538a8714ce291c51389c7134e239c45388870fce1f1c3d387870e4e1c1c37386c70d4e199c32386270c0e179c2e385870ace151c2938507098e129c23 else 0x3a18742ce849d083a0e7418e821d033a0273fce7f1cfd39ee73d4e789cf039c27370e6d9cda39b27360e6b1cd439a47344e681ccc3992730ce5e9cbc397472e4e5c1cb7396c72d0e599cb2396272c0e579cac395672a4e531ca53948728ce511ca13940727ce4f1c9b39307254e4a1c9339247244e481c8b) else (if page < 25 then 0x49e495a11cf27773caa90293da274e4dda9a713f7272d3b307654ec61d8a3b10761cec21d833b047604ec01d7b3af475e4eba9d743ae075b8eb59d663ac87588eaf9d5c3aae7554ea91d4e3a987510ea11d413a7e74f8e9d9d343a6474bce941d253a48748ce911d213a407470e8c9d183a2c7448e889d0f else 0x813d227a26141c27c350dba0b73f8e96653ef245d4864828cfb4a5b54834909d2b1a45a4b247a8d3a9a68f4d208809381200b3c5e90593aaa37c4b3488c91549ff63ca07c652f027aa4e4a80d932ca7d546b8881536ba6564e909fc132f1e544db69b11068261b)))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<7667 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-7667)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 55, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<1655) : wantedMask i=outRhs i := by
  by_cases he0_13 : i<832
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro f
  dsimp only
  intro hr hi
  have h := CollectiveLeaf.allReplay (CollectiveLeaf.seedInit f hr hi)
  intro i hiOut
  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)
  rw [CollectiveLeaf.outEq i hiOut]
  unfold CollectiveLeaf.outRhs
  dsimp only
  by_cases hroot : CollectiveLeaf.outRef i < 5054
  · rw [if_pos hroot]
    exact hr _ hroot
  · rw [if_neg hroot]
    by_cases hprev : CollectiveLeaf.outRef i < 7667
    · rw [if_pos hprev]
      exact hi _ (by omega)
    · rw [if_neg hprev]
      exact h _
