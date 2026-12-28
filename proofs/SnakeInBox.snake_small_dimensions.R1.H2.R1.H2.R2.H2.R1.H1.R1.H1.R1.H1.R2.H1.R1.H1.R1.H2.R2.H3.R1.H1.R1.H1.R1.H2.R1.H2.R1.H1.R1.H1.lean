import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3200c603140c402c80b102bc0ae02b40a702940a10268095024c0920244090023808d022c0890220087020406d01b00670190062018405f017005b01680550150051013404c012c049012004701180450110043010804100fc03e00f403c00ec02f00ac024006c01a00640180058014 else (if page < 2 then 0x590161057c15e055c14f05341470514144050c142050414004fc13d04ec13904dc13504d013104c012f04b812d04b0129049c1260494124048c122045810d043010b042810904201050410103040810104000f003a00e603740dc036c0da03600d703580d503500d203440d0033c0ce else 0x80820108001ff07f81fd07e41f807dc1f607d01f307c81f107bc1ee07b41ec07ac1ea07a01e5078c1e207801cb07281c907201c707181c4070c1c106fc1bd06f01b006981a4068c19a0664197065819506501930648191064018f063818d063018b0618184060816f05b816c05ac16a)) else (if page < 4 then 0xb102b60acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa02a70a982a50a902a30a882a10a8029f0a7829d0a542940a4c2920a4428e0a342880a1827809c026f09b826a09a42680990263098825e096425808e823908e023708d423408c823008bc22a08702190860211083820b0828203 else (if page < 5 then 0xd783510d4034f0d3834d0d0033e0cf43370cd03320cc032f0cb83280c9c3260c943240c583150c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be42f80bd02f20bc42ef0bb82eb0ba02e10b782d80b5c2d40b4c2d20b442d00b3c2cd0b302cb0b282c90b202c70b182c5 else 0xf503d30f483ce0f343cc0f2c3ca0f243c80f1c3c60f103c20f043c00ee83b90ee03b60ed43b40ecc3b20ec43b00eb83ad0eb03ab0ea83a90e7839d0e7039a0e643940e2c38a0e243880e1c3860de43780ddc3760dd43730dc83710db836d0db03690da03670d983650d883610d8035f))) else (if page < 9 then (if page < 7 then 0x116c45a116045711584531148451114044f113844d113044b112844911204451110443110844010f843c10ec43a10e443810dc43610d443410cc43210c042f10b842d10b042b107841c106c416103040b102840910203fc0fe83f90fe03f60fd43f20fb03e90f8c3db0f683d80f5c3d6 else (if page < 8 then 0x141450413b84ed13b04eb13a84e913a04e713904e313884db13584d2132c4ca13244c213044c012fc4be12f44bc12e84b912e04b712d84b512d04b312c84ac12ac49b12604961250493124848e123048b1224488120c47e11f447c11ec47a11e447811d847511d047311c8469119445d else 0x15ec57815dc57615d456d15b056b15a856915985651590560157c55d15485501534541150053f14f853d14f053b14e853914e053714b052a14a452714905231488521148051f147851d147051b146851914605171458514144c5121444510143c50e143450c142c50a1424508141c506)) else (if page < 10 then 0x18a862918a06271898625188c622187c60d1830606181460017fc5fe17f45fc17ec5fa17e45f417cc5f217c05ed17a85e917545d217445d017385cd17205c517105c317085bb16d85b516d05b316c85b116b05ab16a85a9164c591164058f16385851610583160858115fc57e15f457c else (if page < 11 then 0x1af46bc1aec6ba1ae46b81adc6b61ad46b41acc6b21ac46aa1aa06a41a546941a4868f1a246851a0c67c19d467419cc67219c066919a06661994663198065f197865d197065b19686591960657195865519506531948651193464c192c64a1924648191c64418f863618d463018bc62e else 0x1d287441d0c73d1ce07351cd07321cbc72c1cac72a1ca47281c9c7261c947231c887201c7c71e1c7471c1c6c71a1c647181c5c7161c507131c487111c4070f1c3870c1c2c70a1c247071c146fb1be86f51bc86f01bbc6ee1bb46ec1bac6ea1ba46e81b9c6e51b7c6d11b306c01afc6be)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x1f687d91f607d71f587d51f487d11f407cf1f387cd1f307cb1f287c91f207c71f187c51f107c31f007bd1ef07bb1ee87b91ed079f1e607971e587951e507921e4478f1e2c7881e1c7861e147831e087811e0077f1df47791de07771dd87741dc076f1db87671d987651d847601d7c756 else (if page < 14 then 0x220c882220487221c487021bc862218085f216085721588532148851214084f2128848211883520d082b20a48282098825208c8222084820207c81c2064812203880d2024808201c80220047ff1ff87fd1ff07fb1fe87f91fe07f71fd87f51fd07f31fc87f11fb87ed1fb07eb1f707db else 0x247891d247091b246891924609172458914244c91223e88f223c48f023b88ed23b08eb23a88e923a08e323888dd23708da23648d8235c8d523508d323488d123408cf23388cd23308cb22f88bc22ec8b722d88ad22b08ab22a88a922a08992250893223c88e223488b2228889221c884)) else (if page < 16 then 0x275c9d527509c727049bd26e89b926d89b026ac9aa26949a0267c99e267499c266c99a26609962654994264c98e260097c25e897825cc97225c497025bc96e25b496c25ac96a2598965259095e257495c256c95a256495725589552550950253c94024f493b24bc92e24b492c24ac92a else (if page < 17 then 0x294ca512940a4d2920a472914a44290ca422900a3f28f8a3d28f0a3b28e8a3928e0a3728d8a3428cca3228c4a3028bca2e28aca2928a0a27288ca1b2860a15284ca112840a0f2838a0d2830a0a2820a072818a0428049ff27f89ed27949e327889e127809df27789dd27709db27689d9 else 0x2bb0ae82b90ae22b80ade2b70ada2b60ad62b50ad22b24ac32b04ab92aa4a8f2a38a8d2a30a8b2a28a872a18a852a10a812a00a7f29f8a7d29f0a7a29e4a7829dca7629d4a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622984a60297ca5e2970a5b2968a59))) else (if page < 21 then (if page < 19 then 0x3678d9c3660d923640d8c3628d883610d823598d653590d63357cd5e3574d5834f8d3834bcd29349cd1b3448d0533dccf633d4cef33b8ce53390cc032f8ca9328cc7531ccc7131acc4930dcc24303cbf92f14ba32e64b952e24b732d44b312cacb232c88b212c70b1b2c68af12bc0aee else (if page < 20 then 0x3da0f5b3d60f443cf8f3c3cecf363cd4f323cbcf2e3cb4f243c68f083c08efa3be4ef83bdcef63bd0ef33bc8ef13ba0ee73b68ed63b54eb63ad0eb23ab0ea83a98ea23a78e9c3a68e983a48e903a38e7e39b8e6c39a8e5a3960e563910e423900e2d38ace11383cdf537ccdce3684da0 else 0x42850a0421908541e5078417d05e417505a4165058415d056415504a41250484111043410903f40f903d40f103b40e103740d9020406901140150043ffcffc3fe4ff73fd8ff53fc0fef3fb8fea3f7cfde3f64fd13f40fcf3f28fc93f20fad3e94f9c3dfcf7d3de4f713dc0f6f3da8f69)) else (if page < 23 then (if page < 22 then 0x4931241490123848dd21f487520f483920847f91fa47b91eb477d1db47451ce47151c246dd1b3469d1a34665196462d18845f917a45d516c45a915f4569158453914b452513e44c5124445d10b442910643f90fd43c90f043990e443710da43410cd432d0c342e90b342b50a942990a5 else 0x4fa93e94fa13e74f913e34f893e14f813df4f793dd4f713db4f693d94f613d74f5937f4dd136a4d953644d713574d5134e4d193394cc132a4c8931e4c513074c192ff4be52f74bbd2e54b8d2d44b492c44b092b94ac92b04a9d2a24a852964a5128d4a0d28149c92704989260496124e) else (if page < 24 then 0x510d43d50f143b50e943950e143750d943550d143350c943150b542c50a942950994255091423508941d507141b50694195061417505941550514135049411504140c502d40a502140750194055011403500940150013ff4ff93fd4ff13fb4fe93f94fdd3f14fc13ef4fb93ed4fb13eb else 0x52954a4528d4a252854a0527d49e527549c526d49a5265498525d496525549152414895215484520947e51ed47951dd47551cd47251c547051bd46e51b546c51ad46951a14665191460517945d517145b51694595161457515945551514535149450513d44e513544b51294495115444))))) else (if page < 37 then (if page < 31 then (if page < 28 then (if page < 26 then 0x556554c550d54154f953854d553354c152e54a5527549551e547550d5429508541550253fd4fe53f14f653d54ed53a54e7538d4e253854e0537d4de53754d953614d753594d553454d0533d4ce53354cc532d4ca53114c152e94b952dd4b652d14b352c14af52b94ac52ad4a9529d4a6 else (if page < 27 then 0x58c162c58a5621587161b5865618584960e583560c581d60057fd5fe57f55fc57ed5f657bd5e757995e157755d857595d457395cd572d5ca57255c757195be56f55bc56d95b556b95ac56ad5a2568159f56515905635588561d58655f957a55e557655bd56b55a1566557555c556d55a else 0x5c097015bf16f85bc56ed5bad6e95b9d6e25b756db5b616d75b556d35b496d15b3d6c45b0d6bb5acd6b15ab56aa5a9d6a65a7569c5a696985a456905a3d68e5a3168b5a2968559f567a59e567859d5669598d660596d65a596165659556535949650593964d592164358f163b58e5636)) else (if page < 29 then 0x5f617d65f4d7d15f3d7ce5f317c75f197c05ee57b65ecd7b15eb57ab5ea57a75e857a05e717995e5d78d5e2d7895e217865e157835dd97735dc97715dc176c5da57685d9d7655d857605d7975c5d6174e5d3574b5d297425d0173f5cf57395cbd72c5c897215c7d71e5c5d7165c3d70a else (if page < 30 then 0x625d892624588e6235884620d882620587a61e587661d587461c987061bd86a61a5868619d8666191863617985c6159855614d8506125847610d84060f183b60d983260c583060ad8226059814604d8126039806600d8005ffd7fb5fe57f85fd97f25fc57ee5fa97e85f957e25f857dd else 0x64d192b64a99296495924648591e647191b64619176459915644590e6429909641990564018fd63f18f563cd8f263c58ee63b58eb63a58e8639d8e363818df636d8d9635d8d663518d263418cd632d8c9631d8c663158c363098bf62f18b962c98b162c18ac62a98a962a189d6265898))) else (if page < 34 then (if page < 32 then 0x681da0267e59f667d59f167bd9ee67a59e067799d9675d9d667499ca67259c766dd9b566c99af66ad9a7669199f667599b66559916641989661d986660197b65e597565cd96f65b596c65ad96965a19676599965658995d657195a655194f652d949651d93f64f593c64ed93964e1937 else (if page < 33 then 0x6b55ad26b41ace6b35acc6b2dac96b11ac36aedaa86a99aa36a7da9b6a69a986a55a936a49a8c6a29a886a15a846a0da8069fda7e69f1a7b69e5a7569bda6b69a9a696999a64698da626961a4e6929a496921a466915a4468f9a3c68e5a3868d5a3168a9a28687da15683da0e6835a0b else 0x6e99ba56e91ba36e85b9f6e79b9d6e71b976e51b936e41b8a6e19b856e09b7f6df1b776dd9b746dc5b706dbdb656d91b626d79b5d6d6db586d55b4b6cf5b396cadb2a6c99b246c8db1f6c6db166c4db0f6c2db016bfdafd6bf1afa6be1af76bb5aec6ba9ae96ba1ae46b89ae16b7dadd)) else (if page < 35 then 0x73c5cec73adcea73a1ce4738dce1737dcde7369cd97351cd1733dcce7301cbb72c9cae72adcaa729dc9b725dc8d7231c7a71ddc7671d5c6e7149c4b7121c4470f1c3570c9c2f7095c1b7051c097021bf76fd9bee6f95bdf6f71bd86f5dbd56f4dbcf6f2dbc86f15bb96ee1bb76ea9ba8 else (if page < 36 then 0x77a5de7778dddf7771ddb7765dd77755dd27735dc97721dc77719dc576b5dab768dd9b7669d98765dd937649d907639d8c762dd8a7621d86760dd8275fdd7975e1d707589d547549d4c7521d3e74ddd3574bdd28749dd267489d217451d10741dd067415d037405d0073fdcfe73f1cf3 else 0x7bb5eeb7ba9ee87b9dee37b85ee07b5ded67b51ed37b45ecf7b35ec57b11ec27b01eb97ae1eb77acdeaf7ab9ea17a7de9e7a3de8c7a2de7d79e9e7579cde6979a1e66795de4f7939e4d7919e3378c9e2d78a9e297885e207879e1c7865e0a7815e037805e0077fddfe77f5df977c9df0)))) else (if page < 43 then (if page < 40 then (if page < 38 then 0x7e65f977e59f917e3df8b7e29f887e09f807dfdf7c7de9f777dd9f747dcdf717dbdf6e7dadf6a7da5f687d95f647d8df627d65f537d49f517d3df497d19f437d01f3f7cf9f397ce1f367cc9f2e7ca1f267c91f1e7c75f1c7c6df187c5df147c4df117c39f0d7c19f047bf1efa7bd1ef0 else (if page < 39 then 0x811e0458112042810603e80f203b80e603880de03680ca03180ba0278092023808601f806e014804e011803a00d80320058012003800a0018001ffe7ff1ffa7fe5ff87fd9ff27fc5fee7fb1fe67f8dfdf7f79fd77f59fd07f39fc87ee5fb87ed5fa77e99fa57e89f9f7e75f9c7e6df9a else 0x830e0be82ee0ba82e60b882d60b382ca0b182b60ac82ae0aa829a0a1828209f827a09c826e0998262097825a0958252092823e08d822e086820e08281fa07d81f207981e207781d207381c606e81b206a81a6068819a065818205d817205b816a058815e0558152052814604a8126048)) else (if page < 41 then 0x8626187861618185fa17b85ca17085a2163858a161858215e856e156851614084fe13e84f613c84ee13a84e613784da13484ae127849a125848a11e846e1188456112842a104840a0ff83f60fa83e60f883da0f583d20f383aa0e9839e0e183620d7834a0ce83360cb83220c7831a0c4 else (if page < 42 then 0x8996262898225f896e255894e251893e24e893624c892e24a8926243890624088f2234889e226888221f887221b883a209881a2058812203880a20187fe1fd87f21fb87e61f787da1f287c61f087be1ec87ae1ea879e1e687921dd876e1da87561d087361bf86ba1a8867a18f863618b else 0x8c7e3118c3e3078c0a3008bfe2f98be22f48bb22eb8b962e48b862de8b6e2da8b662d68b462d08b3a2cc8b1e2c68b022bc8ae62b38aca2aa8aa62a88a9e2a68a922a38a8229e8a7229b8a6a2998a622928a4228f8a3628c8a2e28a8a222868a0e27d89ee27a89de27289b626a89a2266))) else (if page < 46 then (if page < 44 then 0x8ff63fc8fea3f78fba3ed8fb23ea8fa23e68f963e38f763dc8f6e3d98f5e3d48f4e3d28f463d08f3a3c98f1a3c58efa3ba8ed23b38ec23af8e8e39c8e6a3998e5e3938e4a38c8e1e3858dfe37c8dde3758dc63688d963628d6e3588d563518d263458cfe33d8cea3398cd232e8ca6325 else (if page < 45 then 0x923a48a922248691fe47e91f247a91d647391c246f91b646b91aa46991a24679192461917645b915a4559152452914644e913644c91224469116442910243f90fa43a90e643690d643490ce43190be42e90b642c90aa41f907a41b904a410903e40e903640c90224069016404900a401 else 0x9546550953e54a952653a94e653394c252b94aa526945a5159452511944250f943650c942e50a940e502940650093e64f493be4ee93a24e1937e4d793564d4934a4d193424cf933a4ca931e4c4930e4bc92ee4ba92ce4b292ba4ad92a64a792964a4928649c926a4959252492924248f)) else (if page < 48 then (if page < 47 then 0x984260e983660b981e605980a60097fa5fd97f25f797da5f597d25f397ca5f197ba5e9979e5e397825de97625d7974e5cd972e5ca97225c397065c096f25bb96d65b496ce5b296c25af96a65a8969e5a296725999656594964e58e9636586961658095f657c95ea57295ba56a95a2560 else 0x9bf66fb9bce6f09b7a6dd9b726d89b566d49b466d09b326c89afe6ba9ae66b89ad26b19ab66ac9aae6aa9a9a69b9a5e6869a1267e99e267699d6672997e65d9942648991e644990e64098fe63598d263398c662e98b662c98aa6239886620987661c986e61a98666169856614984e611) else (if page < 49 then 0x9fde7f69fd27f39fca7f09fb67ec9faa7e99f9a7e59f867dd9f4e7d09ee67b89eae7a29e4278b9e2a7879e1a7829e067809dfe77d9de67739dca76f9db67699d8e7629d7e75e9d767579d5a7519d3674c9d0273e9ce27379cda7339cca72f9cb27269c8271b9c667109c3270a9c1a6ff else 0xa19682da09a801a0027fe9ff67fc9fee7fa9fe67f8))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3148 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 12, refAt (3136+i.val)<10342 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3148) : refAt i<10342 := by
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
  · by_cases he25_37 : i<2368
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
    · by_cases he37_43 : i<2752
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
      · by_cases he43_46 : i<2944
        · by_cases he43_44 : i<2816
          · have h := inPg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases he44_45 : i<2880
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := inPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5288, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3148) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5288, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 442838837402087725 77058089502454054 304351469528099718 57491897824248410) (.w4 57636835507513306 207247992956196710 207388717192124638 224137951435621950)) (.seq (.w4 354594946134911338 164007869609089350 442694788444006366 304346573081880206) (.w4 57643011964479418 224271520970900686 158412006847090610 224126166238440386))) (.seq (.seq (.w4 210755988890392622 207247992956192234 442408296837093598 442738378126075742) (.w4 442696149993467317 394148841874462570 207242280584948686 224131285844956938)) (.seq (.w4 439881967294421222 442408296844821842 353466976090501411 71109960340042) (.w4 215271494117044510 439881967294425102 159779770335299886 104500800210272322)))) (.seq (.seq (.seq (.w4 357831633440807786 246972613625846086 431717294350996017 159819235679218042) (.w4 354033744171307626 229057243910445930 164177124530131362 158551790981427490)) (.seq (.w4 392026625440024906 77621004848928814 394140170330246922 442408296844826494) (.w4 217938948158068962 213582562700237134 93384324169437578 165157055354704478))) (.seq (.seq (.w4 357835868489847402 392026625440027034 213295199506077742 92407336115312926) (.w4 158406775631317150 72084780690370 227931013357056286 442554042411587566)) (.seq (.w4 227653708920854502 165409269930602710 150245122321483230 165301057405129318) (.seq (.w4 104500795690002062 246092673345461098 442554042545934754 141375645669595110) (.w4 92400807932266638 158406775631317150 72084780690370 227931013357056286)))))) (.seq (.seq (.seq (.seq (.w4 226240333830887406 439881967294421258 354032812163373931 353466975882645830) (.w4 157984735068754506 158833210136402278 442554042235299770 212448077289035750)) (.seq (.w4 217803226933039026 77621004848924974 394140170330246922 442408296844826494) (.w4 217938948158068962 213582562700237134 354032812163373931 357829911227341158))) (.seq (.seq (.w4 392026625440027034 135462201347086382 211610841945675902 224137951435621950) (.w4 227931013360330590 387280901604317166 109568668160694709 154892397194059606)) (.seq (.w4 436779523253404162 164733378656932166 358961884204439498 215271494117032626) (.w4 77623208228759566 392026625440026378 135885792469391406 211610841945675902)))) (.seq (.seq (.seq (.w4 224137951435621950 227931013360330590 442731472016316398 44973480920289885) (.w4 159809215475421798 215261177550808718 442550409004656570 77058089546486170)) (.seq (.w4 211610841945680774 224137951435621950 439881666528487262 164500449564891186) (.w4 156438331958959941 165864170237920298 164462559264844406 246937433368236474))) (.seq (.seq (.w4 158833210136402278 442554042280257466 212166602312325094 227931094878718102) (.w4 77058089368098798 211610841945680774 224137951435621950 439881666528487262)) (.seq (.w4 102113643335096370 53270284096970582 382459186378386678 229057244097351594) (.seq (.w4 360787120963523130 227931094878718102 207810942696364014 223990556977867114) (.w4 158829765508007250 392026625440032698 56231084448354710 354594942058692610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158547431591975238 153482826486231254 404973748608242014 150245122321486430) (.w4 347274629506994790 159670986341157810 357829911348321106 215271494117033218)) (.seq (.w4 77347613062277134 215546419321179910 392026625440028598 56231084448354710) (.w4 394564199563860194 224272723561748242 439881967294421214 405161545832662354))) (.seq (.seq (.w4 165301052748278749 165866790453713334 158547616407037882 217803226933039026) (.w4 220610146975289234 56231084448354710 217938840865669122 373031230699411790)) (.seq (.w4 227653708793715562 439881589384352330 35261867610321186 165301181886180638) (.w4 93945114696684126 232292101609818738 214279369546596482 164171742811465658)))) (.seq (.seq (.seq (.w4 77619544671856654 394140170330246922 442408296844826494 215546419318692066) (.w4 224272723561748406 215263015910713182 387243947708199126 148274010281585914)) (.seq (.w4 353607975443959934 23859778276622850 214560840089672098 164171021382657978) (.w4 77623208228759566 392026625440026378 135885792469391406 211610841945675902))) (.seq (.seq (.w4 224137951435621950 227931013360330590 215263015897602030 387243947708199126) (.w4 53280698550562042 207810942874751594 223990282099960170 439881967294421222)) (.seq (.w4 442562533363090770 347278688350542699 304345950651231322 358961884158041054) (.seq (.w4 227653708793583838 57633717365572274 165866665958899714 77058089581352934) (.w4 77621004965718918 217936834909376266 213582562700237134 281970661356252411)))))) (.seq (.seq (.seq (.seq (.w4 356284049315670646 405126035129963058 77338739598233650 373028846917847198) (.w4 158406384962574462 52859182934069854 217516297430566378 217797892710799270)) (.seq (.w4 227930940461226034 32728310281611194 164183781396251986 354599112260399394) (.w4 405152866113362246 165720147180857105 358961562283737678 225820204456019558))) (.seq (.seq (.w4 159527594674292214 431716963681112222 141381727226892890 159814064854468750) (.w4 405116513185499406 92398982405756874 158406775631317150 217945501947997334)) (.seq (.w4 164176797980105038 442555979573176334 232540407893530598 70722733298626586) (.w4 255373230093446322 154605175607729742 217516297678166574 164181200323155878)))) (.seq (.seq (.seq (.w4 225539360810021154 157979482429785590 209775632714633654 141372269697903566) (.w4 114355856115697806 220610146975287874 227653708958863766 227931013560336386)) (.seq (.w4 431753947924600814 354035749917758053 165160190694730838 118293494674559578) (.w4 353462844385464670 82686094456853066 135462184108887986 401599257213086598))) (.seq (.seq (.w4 215546114375882678 223994667364849998 72127555901666 215271494117044510) (.w4 226240333861955598 405126284363114334 158400685295054831 57645425613809626)) (.seq (.w4 353504922308640770 119139285682557525 77620820408605494 220617976754538638) (.seq (.w4 215546114375882678 442408296822937934 210759210248901178 165441528536441778) (.w4 225859306010379730 0 0 0))))))))
def a0 : List (Nat × Nat) := [(3144,1204301),(1754,1204333),(2878,17046855775),(3067,80820480720907),(2511,5423892255653985902603),(1604,2843673083898463793452015270427726266455416843)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 405119807550728121 442562456254091850 163899192795765011 36109781075175054) (.w4 158828906564751702 157991331908617122 351501689216636774 431713845559365830)) (.seq (.w4 357831633708066654 340421163432483142 119138723072118921 225817528778430930) (.w4 213012826696389194 164176926830696374 151086562242013198 354601276772258398))) (.seq (.seq (.w4 227653807569580322 313745938642186454 359102467012892818 380345422496600218) (.w4 158828906564757450 165441528357654922 164173933438240210 354599112260399394)) (.seq (.w4 227653807579402098 70414695336325334 211739575007250422 347282162836910326) (.w4 20477951271830466 238914451738530390 163752944723759666 119707995297752710)))) (.seq (.seq (.seq (.w4 210900175333955858 209353445690906454 351498386537787374 77212983306170) (.w4 215271494117044510 354595006301153294 431759793375091014 12744531619807429)) (.seq (.w4 154603002155045310 134200674956808754 165448881333799054 52431129142432150) (.w4 207805247738293186 405126035234035402 217796084541364490 357832050120792114))) (.seq (.seq (.w4 56226089243056350 442554042624704514 227653708920854502 380356515402330326) (.w4 131527109446798650 245098427079790982 213292489121796294 217234831087704102)) (.seq (.w4 49761622301153638 360787120963523130 207810942538029342 134197213133347038) (.seq (.w4 394140170489890958 442408296844826390 217798210669713634 159776248579043542) (.w4 91272944936229454 358957503337670466 215271494117033218 207810942538033166)))))) (.seq (.seq (.seq (.seq (.w4 77619544518629598 394140170330246922 442408296844826390 217938948158068962) (.w4 213582562700237134 105349610256377667 442554042545936302 227653708920854502)) (.seq (.w4 103659807000692878 217938733205620894 213582562700237134 35267897623548226) (.w4 153487440546824938 16262779998515022 357832260490695258 77058089505198650))) (.seq (.seq (.w4 135462201313012614 227931013295839358 419615919108593646 207951667294443742) (.w4 131524231810844222 442408297004476254 442555549948778414 215264489075316766)) (.seq (.w4 144758103201001686 426091909712253042 419615919075829570 213012826697439150) (.w4 223994632874170322 138140186675974714 217803226933039026 135462201309203634)))) (.seq (.seq (.seq (.w4 207951667248437374 224137951435621950 227931013360330590 131524231801018350) (.w4 426131354488615202 165728990518521165 119144220710740310 213292691101129170)) (.seq (.w4 214560801633277902 57642955998435358 43565788502102586 47927950418979790) (.w4 135462201309203634 207951667248437374 224137951435621950 227931013360330590))) (.seq (.seq (.w4 426087747684079598 300312121712515046 165719193582776285 156157793493264014) (.w4 77620214688716750 215546419321179914 159807931387549622 164183283332622958)) (.seq (.w4 165300193874356238 141381727286925870 394140170489890958 442408296844826390) (.seq (.w4 217798210669713634 442562456254093362 102389712115114687 69314967653646922) (.w4 421302355344953942 119701479777309118 426087747764818242 358961884127105630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 215271494117033574 394558878126516238 103654622818670354 158406775631317150) (.w4 72084777282498 227653708793590046 439881597809268786 358822172062226358)) (.seq (.w4 321522658414236262 72561095528878686 158412006847090610 347271855106234414) (.w4 215262002240891626 43569207190040866 47927950418979790 224126166238964674))) (.seq (.seq (.w4 57645425613809502 391439143987511298 93243360045500490 351645785325643586) (.w4 217804266390630038 133359780518234126 158406775631317150 213575716533901362)) (.seq (.w4 215262002240882598 223990054604189986 56230972779201874 354594942058692610) (.w4 346262410223098182 213300666832588082 217797892710275110 145877896677233210)))) (.seq (.seq (.seq (.w4 217938733205620894 155169598725364046 131524244551173730 43569207372224486) (.w4 47927950418979790 56230972779205014 439881967294421218 246937424549185126)) (.seq (.w4 156434591311900495 232579297661491974 164740890433487426 68892755188592462) (.w4 140249359002178154 77056143680670898 158406775870263050 207951680352879830))) (.seq (.seq (.w4 213012826696390418 217938647382431670 358957919950542822 224131285979566498) (.w4 47934538917291870 72582853494334 43600972950352158 165720404871680609)) (.seq (.w4 357829937168975866 354594941855279066 442408296860031302 439881589161531678) (.seq (.w4 17949051778347298 25829648056787938 442272610334476438 165720404858710014) (.w4 357832045997918202 226237726795569374 347274814281154698 373028301484927690)))))) (.seq (.seq (.seq (.seq (.w4 71109834900694 165018719077871902 354599112212811050 439881589419219270) (.w4 17949052052672862 25829648056787938 360231098529024150 74244082585636678)) (.seq (.w4 347273766560540630 118576378532145866 357832045758450958 442408296815077338) (.w4 373024861398176314 227653708793709782 439881589161529686 46237140896821538))) (.seq (.seq (.w4 357838514168992350 4856815926317626 45119870743024202 373036857116534746) (.w4 442408297001321686 440768053289101150 300554168594140349 165300928267100514)) (.seq (.w4 440730042975460146 213574011553780326 71109960345530 224266517334012190) (.w4 165863895504987998 439881589160480042 122796960344813858 155589307330011486)))) (.seq (.seq (.seq (.w4 385417087600366170 214424161673609790 18236424896190390 4866453649818290) (.w4 156155087401199978 71992085202668842 303513014554003470 226242348305945194)) (.seq (.w4 354594942058692610 439881589419219270 131530068616321843 244957140093439134) (.w4 71851347715232166 214422825673371114 224131285980616658 72583011837790))) (.seq (.seq (.w4 165863895503679774 439881589160480042 388799742573392162 328836657127297586) (.w4 114217287552405910 93953056064605958 165305553882517950 118580596070885242)) (.seq (.w4 214560818810262122 223994439601297454 44976637831087442 442555601439228042) (.seq (.w4 397942152818918658 77212815141226 439881967294427422 93953969857335638) (.w4 165305553882517950 357013422 0 0))))))))
def a1 : List (Nat × Nat) := [(1607,1204319),(1769,71939720185566280021074065),(309,1204229),(842,139650527510675),(2723,190835669913284610073240471607575390334510244569808926)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164181200319752845 164733378338170894 358952340999444454 43569636827404574) (.w4 354601603141015782 383337352827443526 407228756690151329 56231466667682754)) (.seq (.w4 224266517334010926 156153271001481218 118574970040297102 360787120963523130) (.w4 303549002142656350 164170359625557933 373035723234947362 227653708793709782))) (.seq (.seq (.w4 425109018186854614 165447507136414702 303506838631680098 20195978088616550) (.w4 25128485742389610 441433730211719822 442554042323111226 227653708920854502)) (.seq (.w4 115765072384078038 325599647813406802 114212494170067034 381338668043536534) (.w4 356984867876704046 379221747385832018 303512155440222642 119147755381140110)))) (.seq (.seq (.seq (.w4 214418328885989814 217797892711716790 358961884205357106 164183781396251314) (.w4 224266517334009870 215263015910713182 292491305170317526 77058819427470582)) (.seq (.w4 353463175179610826 153346488370139542 217797772339521330 24288171388639282) (.w4 82513100214842 373025350692974878 354601032062933222 43561871309740358))) (.seq (.seq (.w4 442562456254091850 93389912020726034 353044866517766750 44976637831096250) (.w4 226246466887286922 77213121981486 354601032062939422 43561871309740358)) (.seq (.w4 442562456254091850 307161245813483315 386546715564387478 213579912659141682) (.seq (.w4 49751443351476270 4856815820277350 397942152818918658 165156080799645698) (.w4 224266517334002986 215263015910713182 32274844616831190 401595266993162158)))))) (.seq (.seq (.seq (.seq (.w4 300696452303884878 374436836004401734 37799421283343678 358961884203520618) (.w4 32722206941452514 4862347920211970 373028331549557330 227653708793709782)) (.seq (.w4 442562456254091850 281545515254851967 158404452204359494 392027239847893658) (.w4 98027790366871334 122795818746317150 354034323992285106 23578277539156274))) (.seq (.seq (.w4 217797781190942014 229056840254167090 44976637831086770 226246466887286922) (.w4 20913018250538030 43569636567224918 215263016028936422 373732985333297442)) (.seq (.w4 354073760462219194 159809778417739573 307170380958732214 354026253948097114) (.w4 353050587719217426 360791471680591798 45111392281625854 373036857116534746)))) (.seq (.seq (.seq (.w4 442408297001321686 118576374295504734 353088679845763046 307019932537922909) (.w4 425801604160488862 213581325878111382 32728305986639918 226246522832749958)) (.seq (.w4 4868944578030638 373028331549557330 227653708793709782 442562456254091850) (.w4 158404722907326271 118294495790047658 163893849777711026 347282682874757838))) (.seq (.seq (.w4 156441128217284934 20910303985477426 164733378406715990 24288171388639158) (.w4 442554042624704514 43569636792801254 439881967294421222 4434641821798987)) (.seq (.w4 105212214189953470 351502728556253790 358961884217678194 215271494117033218) (.seq (.w4 373036857116534798 442408297001321686 164746654252214110 347269823633070503) (.w4 213299919702393142 165441605671911466 358952340629161250 43569636827404574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 354601603141015782 439881589419219270 165867670721835255 411729628989948194) (.w4 392035103627348110 165450375989232218 217938647378756898 215271494117033574)) (.seq (.w4 45107737489909774 373036857116534746 442408297001321686 441049528265811806) (.w4 150240921818575125 406391753608467050 154605179845026634 83116080639709446))) (.seq (.seq (.w4 105344499301423914 217797772663525822 357832045826221830 164171798482065630) (.w4 397946258673840418 77212815141226 439881967294427422 139132499216011850)) (.seq (.w4 159668959173741898 163901206939376066 154603002230674014 206116324644958426) (.w4 441005603633430654 71831389153210 215271494117044510 43569636667500558)))) (.seq (.seq (.seq (.w4 439881967294421222 114743288859398730 101686982362992034 165447915044411518) (.w4 92253558950266146 355295004208075198 231027684679428722 213012826697439150)) (.seq (.w4 217234861153654710 227930940336838702 164171657037817786 226246522880340258) (.w4 224266517334010926 227653708996870146 313745590525964502 158828773632184518))) (.seq (.seq (.w4 164736857419491258 360787120963523130 313822838792595294 919855621673517) (.w4 211471019483539414 313779064640968582 35407772665446950 104930395553988674)) (.seq (.w4 224135370305112986 442408296844820998 373032248741925434 227653708793709782) (.seq (.w4 214418620986757442 402909668909986082 358392311283650485 158829245881323718) (.w4 164746654252214202 388235045590706123 122796557515819262 26682697270103862)))))) (.seq (.seq (.seq (.seq (.w4 109848953383096902 72410561040814674 165870080109512702 77619656246110154) (.w4 99161588976265850 214560840232931178 358961884205357106 72582852188386)) (.seq (.w4 214418621044044062 164175307536404750 402868007856973838 213575776649812434) (.w4 213012835290001698 358359481965025254 402867711584309106 217516297492696370))) (.seq (.seq (.w4 217797892710799270 215271494117042106 439881967294425102 71964336538980938) (.w4 358956026003391498 165730579718801422 223990282282145742 439881967294421218)) (.seq (.w4 134028224791248898 77902222166923922 228773106043259030 442554081067080042) (.w4 347277181072381926 282533357736767090 132649693533769586 165446729789679574)))) (.seq (.seq (.seq (.w4 357829911341368610 360787120963523130 358952340629164618 43569636827404574) (.w4 354601603141015782 165131214010390854 441286047718516694 164181007001396146)) (.seq (.w4 354599112260399394 165477129602668870 232572945410235301 49622156281844330) (.w4 390201084186394918 163893849661966434 441568587823123054 81562423383239466))) (.seq (.seq (.w4 217516297424931762 217797892710799270 224131285979571974 164171996052260178) (.w4 397942152714594318 77212815141226 164740177559761182 215271494163829350)) (.seq (.w4 4444184535740630 224266517334012194 439923628358969182 77338408009572814) (.seq (.w4 214842336792480614 215405677443879234 26670555218618207 379790336620308598) (.w4 299285199306435066 188944753332004702 223425558337885882 11123036328374))))))))
def a2 : List (Nat × Nat) := [(3125,147),(2163,706),(2519,5172603769145298109765837087039546),(2589,472486234357654444408744017816171934587691502443599770487532148526797907864682507)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 439879265541236853 22881277557385335 172051783558168582 155588482779119782) (.w4 204707364771670134 417755173111928510 335030734255358698 153197444370993834)) (.seq (.w4 212874059665092822 397244417877158850 71566475635665870 359373195842750030) (.w4 51440636867058770 300415204985866338 264804514548492666 153203878054531774))) (.seq (.seq (.w4 223989959923406526 223425558337886434 439875533146231182 363185087028308087) (.w4 77196872595344282 339679452307852162 227082319093501714 153199003280679258)) (.seq (.w4 439881838261509362 35397456547589031 178398250936631494 127580837562756006) (.w4 312096416418698398 264804514548490586 188944753331999566 260723037122270906)))) (.seq (.seq (.seq (.w4 46237090528563570 361673584750952926 69748909938643945 76705968750778) (.w4 401607138655932762 158411684801490098 379790336813240706 299287497076975002)) (.seq (.w4 204708442949095694 157141362384378078 119702102234699982 335074199659020766) (.w4 374713766823264905 172065063960642542 354593447142951834 364450762326614150))) (.seq (.seq (.w4 224130701673828210 364488334404158754 175160790330847161 2183147065516166) (.w4 76080597900656642 204707364932485890 16819540902484174 30752371036369110)) (.seq (.w4 441846515237065670 38640500417826018 149683164357133446 155871537914773514) (.seq (.w4 159678936611621022 139543584360049242 379784924961509782 302381424013288858) (.w4 153197444427882810 224131285836961018 158125386574142706 155449269763638562)))))) (.seq (.seq (.seq (.seq (.w4 364440239490534730 265931637524377814 178387427314044126 153333564514308798) (.w4 363321636659603798 227089461576534130 364451367766922390 204708442949095694)) (.seq (.w4 16819540901566670 31037999189569750 178252702780172422 264107381096649842) (.w4 149674518644467790 401607138344894466 145315715259109818 338689578361754006))) (.seq (.seq (.w4 183178974624028982 153615482127848258 224130697411760386 46239083331656946) (.w4 364488334499975606 333304416259219685 86767520027060098 401596774688030722)) (.seq (.w4 76922089170343022 132931391872634750 227090273656705410 183034693784773010) (.seq (.w4 204708442949096258 46239083331656946 173507562801795510 342775909009525293) (.w4 214988051137925414 291824827117711574 441715969947931322 70863453688107306))))) (.seq (.seq (.seq (.w4 102670795932501546 109433857589182474 148701412519906338 287465307332350394) (.w4 156295545957721498 88176479703993490 128150547942150530 92398728929415138)) (.seq (.w4 78182052142320818 77478368971393182 223988387980054798 223425558337886434) (.w4 155449269763638562 215546037075774794 364445019995445582 104641287508832470))) (.seq (.seq (.w4 171811841082462994 75646428146630817 368948404685318018 174867151910799974) (.w4 67777597242779895 70383838243886 158691046565414702 159105468217630678)) (.seq (.w4 157141362384378078 286792685284563150 168116008746556965 16576557290422742) (.seq (.w4 168114110350566041 255941978106041114 175011673137686614 223427009937088470) (.w4 26956531268650274 104219173653156714 12462515509990170 70375557246662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 276064166179831998 77053841540581618 340517834303279914 16545032571260110) (.w4 148975972379070878 150945829213243482 159530738624565518 174872881606236494)) (.seq (.w4 368947889259351446 229197989936698130 274370093714182138 290698575945734474) (.w4 227091059440946506 46236940172600730 143952690326345934 2181922891176385))) (.seq (.seq (.w4 175152934742198362 274517561441325342 128003114440133778 260720588929441722) (.w4 46237090528563570 215122544850442218 364445028503982954 188950414167313738)) (.seq (.w4 143952690278373050 168110996427450453 75226556306891026 144757571465055798) (.w4 171770927157940266 274373070117604050 338691695818645574 229197951391832430)))) (.seq (.seq (.seq (.w4 204708442949095694 46239083331656946 439886141833940298 178387762540357019) (.w4 158833343211963122 46237060498526478 325280330844410702 300408414835772334)) (.seq (.w4 312087749231316922 78041323273785714 153199003280677174 374578268358029526) (.w4 153619716723252330 185426947531019962 2322977323856086 300408857017393346))) (.seq (.seq (.w4 77619192383212350 78183817423692454 223426069407664298 439879695117128954) (.w4 227364258158904051 363183257248928006 260724007600982758 101269790590832934)) (.seq (.w4 135744127240047490 77339010167802030 325320363164240018 312087749221223974) (.seq (.w4 157138081011275002 153620275014996366 303613758635972814 16119594566886494) (.w4 223425558337884458 185668424769933606 255935995284628118 127447723695342026)))))) (.seq (.seq (.seq (.seq (.w4 77619484430503466 227089053809189542 338690072331230566 153197444370993986) (.w4 157141362366289146 439876430898600142 185564665639512183 159678438306680850)) (.seq (.w4 439877865548981023 185424868707049783 58904083143788627 246795901365195162) (.w4 264804424434782638 312087749241802682 339672284007173550 227082319093501714))) (.seq (.seq (.w4 153199003280679258 185707911458657102 363291358551283918 26146676591493862) (.w4 144754174030720577 71565809685965510 422986540632180342 16123571526893630)) (.seq (.w4 127440615434422794 46236953028791850 77902110640775966 135751673700485282) (.seq (.w4 260725364858620078 77339010209621026 76915389014673554 312087749241805110) (.w4 173889247990321410 204708443014499642 71143003315876054 153616053365842786))))) (.seq (.seq (.seq (.w4 441710956535460054 41871114692270950 211129899485154 6544497226088450) (.w4 91245986632374494 265932750905481618 372466442465381598 168817278408392870)) (.seq (.w4 159248885620876130 154460804557508878 288169660432583178 298717692076166714) (.w4 78041323273790902 122944128433070426 143765700216556974 149681248867256462))) (.seq (.seq (.w4 157138081111279774 223424398615846246 439875533293819130 285774498904449891) (.w4 115899982640521654 372325704977027774 204848102263433562 298718954867858674)) (.seq (.w4 312087749188454922 77759839700062578 188946896539556150 372510371367425722) (.seq (.w4 185430550964940797 47925983277691058 775767736516610 150242926773502154) (.w4 438614732741486082 13386399953162 0 0))))))))
def a3 : List (Nat × Nat) := [(2793,22016522484124178998655125701464906874207896985611),(3023,190835578569432276891584969925252082496129971530088459),(665,15053448493787249893529),(2686,110513469382827),(1220,8600316137788874707979281650778152),(2621,1698644494302095958657667051396034924165576864247228451307023470018564),(2037,1718903123659617306124720841260839571532527905908292413837248596918283),(2589,347121913123065122978302275302489875136523),(2247,209827143115853587811131126837558337121810537681299177551658844232),(2125,5196637207320814436162854937875380561631101066),(532,5530933297596253489815229004500927597821657160),(114,190832290146135902927135123592100263941966174907121675),(3005,45365016840330807874152004760071569412),(2264,1563333290817999509567835172670216430040278011215033253899),(2646,1667545980752233205625379251620884896138197027537037672459),(3116,66649054652493200741696671658626369622582919205824603595273350878940131383372788084768772)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 775333990969521 372461966949941254 16818918281784006 288169660361544834) (.w4 123219581925926326 149678070653718290 77056160800901286 78041293155010718)) (.seq (.w4 300413693262497930 180081697543102762 188944753331999566 223425558337885882) (.w4 300452777297773858 302379306389810325 204708442949099834 439881838261509362))) (.seq (.seq (.w4 292947386424664863 88184077628944650 158125403754532546 439879798116651302) (.w4 173041159656079819 157978945385862002 423985043236915298 401600760657544926)) (.seq (.w4 157141362384251818 56225367522875598 272261921121218774 211886746365407438) (.w4 209348613997670098 223989959771499670 114354464224254158 16123507064375454)))) (.seq (.seq (.seq (.w4 92256333596532670 274380719454357802 22871119662752542 211129855313234) (.w4 6685247599214594 188944753331994810 223425558337885882 300410742554037562)) (.seq (.w4 315429608804264054 77056856606706478 168119247152549034 25825507497148478) (.w4 214981768751551258 364448893814773718 46236952933773582 35123364391719711))) (.seq (.seq (.w4 179372233403732314 250735949732063286 114352029023668158 77617998351761418) (.w4 158402407523495346 316312317713254858 302381424014860582 56097373319799098)) (.seq (.w4 188944753331999074 260723037122270906 46237090528563570 300407804728119734) (.seq (.w4 13555152345311350 312543076056367326 13446707239789817 403821203720438146) (.w4 419938905001111198 55276196936222241 364863770385788857 494309990008622)))))) (.seq (.seq (.seq (.seq (.w4 158552821820884318 296991975411357566 439878930547678970 134338431734033623) (.w4 130401789260014118 109152189586374879 107601955352677398 252703418423249462)) (.seq (.w4 393018677000082538 229056840254165314 302519906569621910 107174417135113062) (.w4 97322900337133726 78182962697799822 155593185655852606 227648352920344342))) (.seq (.seq (.w4 266210380589674710 19493553202334626 300122696065553634 233002983037667114) (.w4 298438678360953250 207947075925778998 378377915237472558 83534221522834402)) (.seq (.w4 229195687903168770 297030375518964050 227648219898386790 91526624292052150) (.w4 156435445821148858 72562168958495558 305057132491375954 35266545550688262)))) (.seq (.seq (.seq (.w4 177686720733191434 105345254980917782 153203169368937690 308149418796851582) (.w4 205271886908035398 394845949409302222 169668149838026562 81144209552255490)) (.seq (.w4 83955244287595274 157705420349835422 227649881982049462 41589913517928662) (.w4 59330010419233434 336441075924177314 266911968924732382 252703311052344306))) (.seq (.seq (.w4 23857811056039018 24289210442256734 229056840254161046 302519906569621910) (.w4 107174417135113062 97322900337133726 78182962697799822 155593185655852606)) (.seq (.w4 155451503164855050 16262791665660118 50745397404173290 47226668009067626) (.seq (.w4 5136920483922566 114358441466861926 204571003972159646 158827489237997334) (.w4 169664507596969186 209499801158883626 174730404581937558 227653300707859638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 16256611207721174 351863092489050 35264982200681010 105063732832572346) (.w4 153621357449648486 158406436570470166 227648219763515682 335562598716742838)) (.seq (.w4 177686720488473130 46798459825096006 302803876649178330 394846460603732326) (.w4 169668149838026562 213718923582974466 153620202033056070 128003114411825522))) (.seq (.seq (.w4 157705587947413754 439882912068997990 156429720820422587 234966659290701110) (.w4 386820201626669450 81141684313068762 301675481507500810 229200403760613954)) (.seq (.w4 83957348684732774 302524295867467934 394845949409302222 157705463327823682) (.w4 439882912068997990 79318616514402235 153483016484885730 36954064354612454)))) (.seq (.seq (.seq (.w4 262410778771526790 70379549165354 228775781693719082 155589981465552354) (.w4 128003114411825934 394845369676800250 157705463327823682 213717768281985894)) (.seq (.w4 177649145302683970 35262331433622926 153476780188439254 70384160146578) (.w4 184860651667522586 106051429168911330 106478383317584822 153625381901113714))) (.seq (.seq (.w4 77619287002911046 207948871353830966 209499801158752558 174730404581937558) (.w4 155451078037150022 15142565504987350 181485520621318231 188246889897861450)) (.seq (.w4 362052929163428830 428768292737192346 8376120553832894 356841334156231078) (.seq (.w4 47219387996373014 24840929072579718 214144658108383234 169661462825472266) (.w4 179094095406116950 106330391629206746 229057248274880494 128143860729712998)))))) (.seq (.seq (.seq (.seq (.w4 127721622310948018 228775781962813710 77619287002911046 204571171633303094) (.w4 226946117229025046 298438678238276566 258612082125246850 106472653931221286)) (.seq (.w4 309416978661617878 37653022753363170 411880803268494998 83532383200030634) (.w4 158824212124600526 47500334735109802 70379482056490 343188951635657262))) (.seq (.seq (.w4 156715937174198578 153618239263942114 155592275059614262 128003114411825934) (.w4 226804808580538618 158406436570470698 227648219763515682 106516518432218294)) (.seq (.w4 15130355888107617 79316048123986482 256497270302905314 106473426924149854) (.seq (.w4 156718175120725946 153624076165519170 77619287002911046 157705588010978870) (.w4 439882912068997990 211804185204667 235247889387029482 179093133372887994))))) (.seq (.seq (.seq (.w4 255516737784583302 155589981546679210 128003114411825934 227648219898388730) (.w4 439881477535243446 37096901858069419 368242187520116994 422853607221694726)) (.seq (.w4 70375187088010 235243298066989614 228775781841308638 153618239352546786) (.w4 35267533564349194 156723599394542610 243691709345765182 297030375518964050))) (.seq (.seq (.w4 213721260025910242 157705588012290306 439882912068997990 255544556590247359) (.w4 252698620767441037 341926502087726146 281412367000216586 61302757705318862)) (.seq (.w4 64111666213360030 47782364112825110 633342320379454 23292769456422914) (.seq (.w4 213863578157384326 171491105687408902 412012242182937694 35267533564349194) (.w4 412050574908920802 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2247,2314960720259309579),(2134,23294957275529146213299208590665772123151440920587),(2220,47523105702777470716640527152832430091),(2366,47136617025559084936932707531342706411892465844235),(2983,19849786604933092294735),(392,7139962816313299977154640080011293),(160,21270163221247639341948023042371813381),(2869,20366354014384787562697),(55,42374274397173745943487373276286287962),(295,2596457948433448315544215778205701),(3093,21269940033032515639705661613923344389),(1518,505140290454481962840911085573),(746,36225600994402894678337419231340625927),(1815,23097932768330474092431460996751794190),(2927,213712003765030367107760450234345641680510263885022570310166236232396656823581919613172600987053155739118731529400077710892216018103793175443156512811368455)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133352938588941757 308149418850191938 243691709386660210 297030375518964050) (.w4 211605280024762562 406523441475819386 209351796652577174 302519906490722666)) (.seq (.w4 184863503706428262 428590241728371014 171489215838093314 105485223736449566) (.w4 228775781962817770 77619287002911046 180784109444730422 298438678421769130))) (.seq (.seq (.w4 213721260073357670 258610467336556802 439881967136346498 256082286251513787) (.w4 118723820480700330 188247637326373874 179101590310032490 229194244732687578)) (.seq (.w4 156295971090274634 40040698221891922 128003114440131718 127721622267693474) (.seq (.w4 86064884769557178 177690143696686498 208086842803561962 204566721809422142) (.w4 154472473792938530 24007095685812538 155445004713001662 211761357723850))))) (.seq (.seq (.seq (.w4 36950400652345754 184869104247844786 157705463327824066 439881967205028710) (.w4 153334157138897231 24007095662739630 309693291950441150 301675481519558978)) (.seq (.w4 36950404866709174 6544411637919666 155592099151675394 372081682121167142) (.w4 375699457457062593 153333603116188266 223005360160182594 21780253895760074))) (.seq (.seq (.w4 352602002370137 305200708924145682 154464137645457806 255764515631864002) (.w4 407084832246796686 158401905343267354 237084340463806802 54537810473070170)) (.seq (.w4 48070002285943326 633342320248034 24558698335376314 105908179088507590) (.seq (.w4 31460294015658378 163335169225458562 13445251258981234 28932907987173774) (.w4 19211910605243506 70486861873650 156718153677352882 155590037330929122)))))) (.seq (.seq (.seq (.seq (.w4 223145530803294466 224694252987553986 227648528888697126 388935871306117334) (.w4 388967972942185098 379787819791223961 183884878162634986 396532647331038242)) (.seq (.w4 211108400005770 179095633213456930 99293500200129466 155590002835395602) (.w4 224552914203515078 427778062211028798 227648219894583702 141655771836520690))) (.seq (.seq (.w4 157705420349835422 439879866870996150 255512125060460415 341230291944542754) (.w4 427467189182861638 180778431621432258 169671293773351834 204566687728611198)) (.seq (.w4 298438678324910274 258612082125246850 207670951658107094 48497420306689434) (.seq (.w4 223010324952449446 40720094442493630 25973658342721554 156577261379457346) (.w4 118438741014446510 379502178902543510 107879418802670770 98314161616522658))))) (.seq (.seq (.seq (.w4 406769819294835090 70375206496586 224693651522126986 103664612952287563) (.w4 97603808331237522 104781995781065426 19186936802119990 157703535113078802)) (.seq (.w4 204851306520325042 227930940296599794 439880442459264142 62135624789955727) (.w4 224694579462341174 287459452335915770 77339645876308866 19954282856516310))) (.seq (.seq (.w4 27796549824086833 9077849319342086 167408309704794210 111115655257199654) (.w4 19917316072739154 258618275472149390 229056840254165862 223145530666717542)) (.seq (.w4 339816277360842942 102635776006752942 155447723553136618 88033796563176535) (.seq (.w4 227083740790202614 79028263951343594 228071677748250770 103656296700686550) (.w4 135469060351527190 155451133898592126 227053814806154570 77337605767893250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 97188296038484862 228071677835674166 119701964897458542 145320443148742870) (.w4 135886415276089362 132933513651886410 91552341381123863 227083053542088586)) (.seq (.w4 78323244880832710 296888667422264738 155451516095106754 367228353208061258) (.w4 297030727753600418 171492282707157282 339817625791175862 341051180373971266))) (.seq (.seq (.w4 227931313934507346 52707733475990867 395831472558244146 49752040209591234) (.w4 145320520404010558 439879149584719890 209918083906175283 211181465393504130)) (.seq (.w4 258194834847080323 132929350917656866 15281305982176546 167418991599845811) (.seq (.w4 335174143356507066 229196332306334834 156580826207164754 97322621079458114) (.w4 78182627643033742 256217581098862762 256258152266400478 113369615560942901))))) (.seq (.seq (.seq (.w4 179093992645797386 40185322519593958 82685892479622258 77619084990680242) (.w4 227090140228290706 156577416001955298 174735962334892374 171489757134658742)) (.seq (.w4 309283809037496534 353147257030682 309588765375791118 223286830675597893) (.w4 61291968954145351 237467147497183426 70375570473314 309248025212159114))) (.seq (.seq (.w4 224265623683801714 157274316330735854 134342580676661774 128572472515430550) (.w4 233839367863864954 185286575097058458 227649856161124998 223849776518735330)) (.seq (.w4 283416759491172546 162661207021135537 130678965004864997 186834468518177530) (.seq (.w4 6551124562874902 131946357260523494 135462201333453782 224551376776534142) (.w4 228353161391577330 134302583004794298 153345006347815062 130264019606376006)))))) (.seq (.seq (.seq (.seq (.w4 174311778254261926 174167570469557086 223849819403259378 217659963945713674) (.w4 13972030460991462 273250271139540426 77906375392432414 311104317681109142)) (.seq (.w4 166286666266118790 223146131961615202 412472963357546714 166567522967694069) (.w4 129699274362916442 94789067237429906 247352868443066122 224265649547062730))) (.seq (.seq (.w4 224553468255082694 215262801153038578 126456406628702198 317200538422415014) (.w4 416524405834585081 223849785108664614 400446050981583042 308713171823166490)) (.seq (.w4 154190629644610358 317019531334061658 223146131831853350 224553468255082686) (.seq (.w4 123644452819507442 247350836747505318 135462201333845606 228353161391577214) (.w4 389221332373450966 224265649547051290 224694252987291846 283234206066060087))))) (.seq (.seq (.seq (.w4 154471434800661850 125581668889598182 158401226440249614 436088497518486882) (.w4 42715496319102554 351966139057494 211121265639426 14707524960453022)) (.seq (.w4 204566648901927322 224694252988078310 75789437459698106 74525312858789634) (.w4 12421753029986418 38774834157912070 185845521981055614 15133993988593410))) (.seq (.seq (.w4 157698677339658438 223845249623200950 137159980402247187 134056540230323782) (.w4 125330828758026402 129832684574935698 215824793359421022 131948364039000094)) (.seq (.w4 187538422153548962 224270515775280310 370258571613771994 247358847035446369) (.seq (.w4 157708233636911322 326699607283931126 416517886297311506 308707683076080666) (.w4 317046838896824602 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1518,4138109269075076442033515135598621),(154,24481156062283198516729977662235637933892295540743),(2168,14955072605591283374811676757211561991),(2763,10506538261551305324584528259448839),(3039,328066101102879782747285379092593873510407),(2741,18777495529402019848701903795627745287),(1767,21269940037982160065973386570463682567),(766,344405969217443774404297728034191933915194),(2642,794789543969304448173267591175),(2666,38551465991204503401984395828096278664),(1315,4746593940212091839656216115027975),(2023,2654017369645918820465401078425028683408678919),(141,70620409889754481720370421303329734818),(689,1563299617820163885506713731319435519625896408405499846663),(789,91389597323893792234492406620210118818),(965,11358780800613063647263601531830431),(2109,347122246018296061252026540248590067531806),(1876,694259442748083461035921298071620146348158),(1696,85405434332470710991735828086945562629),(76,19997419131811084705954),(2016,2329656640249687729839021015066544743871125576682633232401),(2773,479173738268024538659038822784894031339531),(1890,8397548991527636887231121677467678),(108,1277592810780863011858403270661),(2618,29232330001074992335154005689802899764385363124256),(2199,461465095130121626821621343015231352463389),(1681,91278585362841720091566087),(1820,91278585362841721098330119),(2928,6510876330719821531984379311669260),(1687,1272640445090869003620941275143),(2013,1667530268056920236360331416386386813888438540450186592263),(1155,50059285880259857616326242965494306654821261508640),(2930,6212319941144667628883227693619285825538506931055474348576082275168616455),(2253,105324043782415711509661997022511907804653762648187139718182535175),(2765,311989907440293280055944257543),(2012,311989907440378833605457297415),(388,42207431209089286421610312040980889607),(2630,12857061533434968449608530956032780097059230325449537655930887),(2959,859444573332155678712818316042037204675523238570188662518116249706503),(2252,143361095106247427902347565142860116384817319415781685378741249648575043073842010588281052165558799237127)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 222864622690181937 157708233643333850 144048776188104202 247350123949395722) (.w4 274936385242077310 132792789048694826 247035076408970682 153344984893821214)) (.seq (.w4 275220643294813954 174449436294852558 220612573759869422 130257508379856650) (.w4 154464171791945222 224271430443274530 156999254795426010 186798795451734362))) (.seq (.seq (.w4 129552803191918210 156434264669096086 310687473943388758 417497769957066250) (.w4 224270021815242618 132790632983238874 115768074572893626 173326860691902750)) (.seq (.w4 7254541413192542 317155789424760658 15138761309360654 310718002789816538) (.w4 77346556468337101 230466646015027986 217657159719132190 439878999342780802)))) (.seq (.seq (.seq (.w4 123220170153962259 124067820696838734 130397314149324906 174027593206273190) (.w4 188946909471384190 157708233636648630 77901964556411519 339250737329546030)) (.seq (.w4 36949142106345434 14575768381096978 162766077161177098 122797489784303226) (.w4 298721643754098702 183319759248626862 15139650358809778 188946930945824998))) (.seq (.seq (.w4 389216144941192886 287603999475208578 283203979260923990 129272973097899778) (.w4 157703186963440206 36956116179455678 207246528350068402 308996085775799102)) (.seq (.w4 77056122194694290 15133259420078610 204567705526540518 439879832727918614) (.seq (.w4 227083732328948303 77337627187547650 81702662647386274 182190187104505734) (.w4 309275404551128090 48206457380077982 145604973034279450 174449831463431518)))))) (.seq (.seq (.seq (.seq (.w4 15138709771850850 188946930945824998 132790633136592566 185751724466577766) (.w4 180359448701906953 156430837180339254 48202600512692822 418917175420328438)) (.seq (.w4 274936338000451330 300833350067623070 224553494025282174 217657146624120058) (.w4 129241681305997698 76916986820103630 370214754306295950 131945374755524894))) (.seq (.seq (.w4 186553264030025234 156579937098208450 224265649546924326 159672923450054874) (.w4 216949151209816838 76070886788115254 280987825703203030 103653261416275354)) (.seq (.w4 377812156331658458 378093742936369710 182893896169758934 175716387372339754) (.w4 310366980528609606 179516093257547870 81286111058272262 180923665710524922)))) (.seq (.seq (.seq (.w4 227647300753494566 132086490362188327 188382885737467946 134479237973480570) (.w4 77619286872493234 227652115427430154 142787894083563734 173181510382856758)) (.seq (.w4 175293839752106878 36944774128669222 14575768381096978 154177933525975698) (.w4 283239029345813850 403707270273642106 227653300755967326 157708233723549670))) (.seq (.seq (.w4 224553506715408426 74521331231166906 310726613907343454 173182751521450801) (.w4 118716841096712994 144756244302728502 213435245282925582 173648300379019230)) (.seq (.w4 275216837942910709 70744866757342 332504868650685218 249603233474085826) (.seq (.w4 154465906938549118 223849785108664610 158829112733407426 15141750628882178) (.w4 142783667847016662 148980344622617626 379791680993006619 36663243179234330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 414273606861001054 175579042875773334 204567705526927790 393294808963553606) (.w4 88738476278093570 135604476375404702 215405381098997926 439881589247908170)) (.seq (.w4 333759175112954751 386399118795014146 338553161777089158 175716516221358634) (.w4 143767710352741614 408633666185922734 341221946909199934 228916515110066230))) (.seq (.seq (.w4 228775360981047630 15133993925286218 223849776517683430 159672923450054894) (.w4 75367199224825970 175618625304987754 30897340056409013 308707945160835278)) (.seq (.w4 222864622489764190 15133989638969562 11751801813902627 17663154180269390) (.w4 211121430266210 99009104387186074 180642173391934526 156430905899549774)))) (.seq (.seq (.seq (.w4 14296956537611498 128573172769423362 51019725692932478 128288957498065182) (.w4 154466048754789290 223005351587550902 187111321993287918 75792856299148482)) (.seq (.w4 310682715188697430 186550025646708482 157005138849896678 439877294248231342) (.w4 83389919029011695 145744730972031926 79454595311407534 330665806368018750))) (.seq (.seq (.w4 158407175245858966 218220753664159230 103657612217096186 174590564611723706) (.w4 75792856298493138 126743589616949590 186550025524417730 15141750587726054)) (.seq (.w4 83671518535686362 143767559992184550 439879811005096994 238484495504680175) (.seq (.w4 128008126763569558 159670776100227230 228353539308590278 408636277572313726) (.w4 224270880687460718 74522821722444994 139687469019279574 419754380154970818)))))) (.seq (.seq (.seq (.seq (.w4 218077572308217342 332635405341369954 174590564612507914 163188985655400790) (.w4 186548002670194014 76075443775674598 334437609342961734 48911382148094442)) (.seq (.w4 301389333548700054 126744259808142122 207242280618103326 188946935241445742) (.w4 187112803757004470 186549862418944866 74522800213792998 439884501008980186))) (.seq (.seq (.w4 178960857048198495 123788338446272726 185850435626802114 204562401322806622) (.w4 76074318482707654 228353539216184530 223845249623200950 149396324267045078)) (.seq (.w4 145033527514439202 36245416013138358 158412853029569562 223848646908123234) (.seq (.w4 337000775758032539 145772858826760174 386679326874869281 145741303779370166) (.w4 138419771645568034 77056865187729506 419756940243044510 375561992945867094))))) (.seq (.seq (.seq (.w4 174590577557574838 419798167520613574 310128432354628125 250020150411854010) (.w4 223011360250474078 204567705527326958 185850182200529314 224270880847505842)) (.seq (.w4 223848685550769362 362478916076417238 143064057410296766 78183430808604450) (.w4 81419057299654822 316733817215323894 163194594711375570 419754277055824310))) (.seq (.seq (.w4 158828498519927218 228211556279719110 131244552095471962 439881851174196434) (.w4 143064057397554843 309976704162535562 126738182430592758 370355680910840994)) (.seq (.w4 188944796153086390 187397293826315958 224270880886036822 439881851174194834) (.seq (.w4 283238900836766927 223146131961621238 413458409226967234 11049544539777133) (.w4 167275925921137046 207241623452453498 187432869251192658 0))))))))
def a6 : List (Nat × Nat) := [(1156,10953135087745798597202894067925116),(2195,12857067688861236313255415425701209424605485581605633152753671),(2207,66193448392814458480861191),(1233,2709758937970103690707481126589312687149612790181521522695),(1247,60753282204548627194683399),(2903,628933991007722824618656112647),(1035,46408319422282747748582777252615336986222265606268),(2982,191585146377782214000649843023107813319816168746508295),(2937,311989907440378833605457313799),(1331,143361026913209881807430619533128098684297880289741021832891292190421086896612869669558629228000539901959)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169531114610824397 186975446433869150 224269901595087714 223005381652060358) (.w4 76073485305583294 75789437503734534 310266905407762646 154459829419443714)) (.seq (.w4 204850219884681446 141937894296230126 158411822297189994 224694253168438574) (.w4 228353161335740458 310266905407631574 154459838009509386 204850219884681446))) (.seq (.seq (.w4 134901458141681902 230465916006239990 253270237982689914 215826644430426762) (.w4 204567705526540518 417502593394481186 253296325616144770 276484072374347177)) (.seq (.w4 154183182219674450 149957724738626578 33711307912060350 77337635945120774) (.w4 134761073736622142 412441176473800426 123640763455841966 174308454130454022)))) (.seq (.seq (.seq (.w4 156574486857978706 223005381653369126 40744196664793330 9087843972089414) (.w4 158406664221038338 6555406436740698 75791950152794114 76069443601631326)) (.seq (.w4 253296287013867534 253265500688159909 283380643170949350 413422696391583074) (.w4 364584888899606 174584856458373230 74522800109719938 319235537900208902))) (.seq (.seq (.w4 186411903717935738 224272916661867358 283381575119083738 413422696391583074) (.w4 364584888899606 174584856458373230 74522800109719938 253305718658630406)) (.seq (.w4 134056591698628333 228350429709408382 168960420807511674 169104645844046538) (.seq (.w4 158408691261578270 364168526829006426 174584856458363138 223849819644565250) (.w4 27235025575286462 187112803678488646 364198248205064214 283524447187310717)))))) (.seq (.seq (.seq (.seq (.w4 81420766761782786 227082297618402766 126741841477701362 130397696252781194) (.w4 168960420833726122 169104645844046538 188946329650403558 169144700754007734)) (.seq (.w4 76916986968086837 81424339323171030 237779828726373974 264239605883799778) (.w4 157000306974861598 83671703266595346 223847027890260110 217657146624120058))) (.seq (.seq (.w4 250350231454158862 123363338786249709 77056130778735154 134619502935214246) (.w4 166989061050142442 224272826466768046 217656768652450010 250350231454158862)) (.seq (.w4 330392229917432837 123640325507589186 126174841384671554 78183430808603626) (.seq (.w4 134619520115083430 132795314406493930 174167961311580654 130823134230287186) (.w4 216953669654089742 238201242260772887 126181241065244990 81419057305947114))))) (.seq (.seq (.seq (.w4 77337627231455674 253401947455428918 132086116693380626 186412517936271898) (.w4 169102713125016414 154600605565387190 156577089575004270 204850245655531814)) (.seq (.w4 158827128439903482 75789437459695730 8626806222165190 49469517103438314) (.w4 70392366967814 235674259369033926 223849776517682946 27235025635711170))) (.seq (.seq (.w4 305932803283552362 263957650115336713 262552937961425038 217094347044892582) (.w4 204567705526540402 439879025124251990 261987677482424347 154182293063147186)) (.seq (.w4 89442765055271978 134203050055766174 142358338224720386 128004600594237582) (.seq (.w4 218080372729254746 154466357882723266 188946883701184742 116182801838053046) (.w4 234088296927139906 174028834556809018 245386185577666626 188946909471383534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116183214133417654 305898236566548694 220329848902201218 77900551371692342) (.w4 223849819397099606 439881653622084858 9361106745596735 223144065946559678)) (.seq (.w4 110271169296308414 156008427477863482 86065782568854974 78183422265199694) (.w4 128286139824934630 427918988556306574 173887749018035094 166286632028931078))) (.seq (.seq (.w4 154466117441361890 131243950802278618 75787612301762542 228208158823352390) (.w4 154325289760788146 439879892565169350 330944206052954943 181341359728438278)) (.seq (.w4 156292556534256726 158408841531043270 375564917895928770 223144066140672830) (.seq (.w4 188946930945038554 245384587856254646 187110965506021410 27234978252130410) (.w4 217136184229169266 156292561064235985 339252549834057818 140249474963152774))))) (.seq (.seq (.seq (.w4 215691275742681598 77767832587143334 183317508797434010 217095532377084554) (.w4 223849819488067566 158827128439903482 75367199224825970 217369525532952682)) (.seq (.w4 396500178827940130 339952646710558722 223005360115492030 9513048886974702) (.w4 6544505809469454 74529967533693122 3600357318657338 351966171825294))) (.seq (.seq (.w4 9359345771020302 13440857495765262 14286506887950486 223146132008276262) (.w4 224552914203515098 434848454414631942 430598464219589625 305753196352833466)) (.seq (.w4 39337049294307334 380071038387159450 75789068427532778 204850258475419718) (.seq (.w4 48906502834690250 336715714541721458 24700088674353410 46663898438509958) (.w4 257211029270892826 287601745630403298 222858287612232710 308749696432806126)))))) (.seq (.seq (.seq (.seq (.w4 204573490957582437 396070587342198462 69607828813982022 220437079589658) (.w4 380062787775038310 243968700212773274 54819530245872966 204850224115680570)) (.seq (.w4 156152944381204682 208086821138665846 204562216663450786 3871524326152770) (.w4 71809914181862 153622160688099398 287604906714405058 24700088498324486))) (.seq (.seq (.w4 40743612688041726 257211029270888558 287601745630403298 15558293751661574) (.w4 48356682818298439 336723861901345186 257211029270888706 223005351599217378)) (.seq (.w4 36248680160237806 437635260127478202 9500229333099874 30619733867600110) (.seq (.w4 223145530530398462 336759901114931390 258372268290415789 241865489151625737) (.w4 70693520350587818 335700338056693662 431820202827516254 14568556997843142))))) (.seq (.seq (.seq (.w4 48202604794414270 55534307609347422 74661716832354306 74698043438601986) (.w4 72972798089441265 492591986442654 431892881162044762 373037179047981253)) (.seq (.w4 394564401433489566 48039848226009074 380073628267120614 242117029415688430) (.w4 153621812789455682 127164453501578051 270607208508623810 380039802171371709))) (.seq (.seq (.w4 24279130368968430 235988440723034434 209359965694399741 133076504770872738) (.w4 69180525493072086 106648579986857291 252280703488823090 139405316312469542)) (.seq (.w4 128003114433449770 82126906705254454 223416809795798 381904074592687918) (.seq (.w4 46514227588831458 207530228077363290 119701501201776731 177123547336483474) (.w4 227082301913108638 10015199662862 0 0))))))))
def a7 : List (Nat × Nat) := [(1329,76774168824184915114582023),(1240,1272640445090868987128266850311),(2742,1332100560627108511827098837126),(1544,542278188257746205375717408775),(2415,25257624050095708470392418197156601863),(1743,2821350554978237281327540176789664334384078855),(1489,25257623993149559895095210692361527303),(2043,10072201505016578777095),(25,435605961392996643715468467845013730074631),(1674,19647221500728248037941255),(3109,19480040982608450101255),(2392,693329841128286071899289755655),(1835,560852471831485637579274713951905971798044),(1889,181107275898176619247927195412319334246205551219998748),(1453,940873120095325172421897191483),(559,1381603955364594702891453890700),(530,23202754739689049283829803947955435906121930629134),(3068,104498277900245001591203624493105391389975480004669904852447510532),(3111,272374012573057243585773158407),(2768,55833093153395568986211998925494255623),(1922,1228184016813492830410116497553),(3119,3579024170407497441285),(1676,85407726254661256632466867027309608967),(360,10425861733372508290627252714201117),(945,42374051248573006061972601355262746766),(1874,856720398328562041439042101277),(757,130572843820323778231337104),(970,190835761602821636356546985052377718849369829327069230),(22,61659386120333452390932497),(2331,2821350556142183978206608445100599960888999976)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 98174875904707737 156300076977301602 12609442023805842 206115280819393422) (.w4 372334290503139450 177122817445669826 209070377275823878 59185527854139006)) (.seq (.w4 15978414415352710 147566746592160106 122944128262408350 408778964929415310) (.w4 171635700154565378 113482501404168558 363739034713790550 33852745734622514))) (.seq (.seq (.w4 177405009448079706 328134849991782614 64676733760505926 12737122801221638) (.w4 206115281157685578 46518428205002818 208790444296704370 59466955446883250)) (.seq (.w4 419479467868754210 77478356151504050 76915388995281954 188940905278937398) (.w4 224410716378437386 439887919999949102 440307808840756975 176838928315257782)))) (.seq (.seq (.seq (.w4 6698029791772678 58477846091476718 15975511127299886 77621292916353386) (.w4 157005143204366490 171635700154565378 98740479263748310 355159146092237714)) (.seq (.w4 422710421526227334 77056865196248038 334183530550855838 419480559122979126) (.w4 156575143895826886 46518530962690830 208225952495637754 439880420831335302))) (.seq (.seq (.w4 56508165312780063 153620739209632290 72691111759025930 224553519805443678) (.w4 308826036457115918 425954341670687162 425978612559315714 311391990374801421)) (.seq (.w4 176842072384809762 159669002038347882 77478356151505834 128143864779706130) (.seq (.w4 122944128262670502 188947008118392974 439879811050444554 308887182710710931) (.w4 158822352439677853 132653373329477998 407651531807200182 288164725444772282)))))) (.seq (.seq (.seq (.seq (.w4 127306174641143934 134479517159068574 77759839700061738 117317695481915754) (.w4 77621228156556166 77057526831581338 188952570240895114 208226253096293134)) (.seq (.w4 158542565246309298 46514566877352206 337809042706208522 56518262774892570) (.w4 72329797114486 176279122300181762 146589194605105582 207382094430151242))) (.seq (.seq (.w4 325457806273482850 227082284732714406 156997906166256890 157138819845000454) (.w4 287748271578001622 404421102207570870 16830085108930862 228212806089118626)) (.seq (.w4 235392952007987570 208226253059338058 122938338693686306 77056160801427554) (.w4 76915419017971870 175863983823849626 209067323705201586 153619806875616922)))) (.seq (.seq (.seq (.w4 27096813543953166 188941497796858222 395232424741246730 404417030478692358) (.w4 46550343953224046 224689562743025245 176280076134458698 332918392108815270)) (.seq (.w4 132512035550204426 209353407286808946 218360872677610418 77620828740847758) (.w4 154324044211226778 250026730389443002 301396033822202166 158123380837913514))) (.seq (.seq (.w4 401325576526082262 396400414250802171 37226700069089050 177545089743914902) (.w4 176987693203792090 377673815359691770 162486135733420474 240313940807982950)) (.seq (.w4 310119928434594566 209492577112101234 301394165503170366 76915389084145734) (.seq (.w4 77619432880146954 207524399670823066 215685588988401414 171634179725138882) (.w4 439879759494714290 269446420530895199 115899982622296806 139261920355881874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176138367598397730 155586081528546886 154324070171880386 155310147180630286) (.w4 224694205729673478 2474290065904542 392878277978724106 176981641568521058)) (.seq (.w4 155586081528550286 176274741768170346 90145524624861934 77056143621032758) (.w4 345729021263808794 228359157110743414 224271993234463062 171635734340643178))) (.seq (.seq (.w4 177405992982614954 439881352959824238 93383367643540935 176840904085932174) (.w4 157275558593635938 224277826009240478 156997356382130958 93389864821043414)) (.seq (.w4 92398071837692818 90426303809653038 4446010601188490 77762854720047270) (.w4 373031643096221850 154324061357806846 207523192719741198 439876813150950150)))) (.seq (.seq (.seq (.w4 77626180362611851 410046053311513602 228355772693676766 176697331985881430) (.w4 224271993455586446 177123366955330698 171352631715238158 299425665122676950)) (.seq (.w4 176842029357018254 395407365908923102 156997480980098554 439880433708242694) (.w4 102539249960398331 155447066388532122 96759387696073602 138703763431295150))) (.seq (.seq (.w4 115899982664863591 156430850195002294 207518167870155126 228463525953476358) (.w4 6557614214285918 25836743336591362 398503599328662414 177122924706868722)) (.seq (.w4 156998082213517122 77478356120573702 412303110254303542 439880257760466170) (.seq (.w4 177551386232660343 176285638024954590 357244963979458 56518761077736850) (.w4 45962818168619022 224124585887346138 128150680984559590 82686094194183598)))))) (.seq (.seq (.seq (.seq (.w4 77900959396465114 77196885404616854 373031642855966874 412302715326895358) (.w4 157702748925924110 207381480270663970 207523192738743718 254641884396983046)) (.seq (.w4 224276910813020626 45950865114075406 1197993080717506 177235926142353426) (.w4 412295344847268642 224270593070404530 308825817413784478 383874352343486682))) (.seq (.seq (.w4 176989973861961542 60458994058724098 414554300059156490 156998060800545086) (.w4 344573409631606534 176838266925690486 45955374966969270 224271520970899582)) (.seq (.w4 308852307419639415 153627550774668918 141656785581049114 325464965983964714) (.seq (.w4 156995015531761062 78041323273790902 207523197044463926 171634759589634594) (.w4 175851682970932138 439875846800605930 308852307419639239 52859280395833158))))) (.seq (.seq (.seq (.w4 150241901106893730 140707705069178406 176275583232975601 93390368353883062) (.w4 140672533807436706 394559023925888626 153621804124024262 264798986840512258)) (.seq (.w4 43276852835328298 80858190417570154 92398484066863578 312087749241802282) (.w4 325457814863679034 156995015531761062 78041323273790902 207523197044463926))) (.seq (.seq (.w4 171634759589634594 25830704409678762 27097367454225286 394523166726886150) (.w4 492969948817050 223984797244796378 207528810393048834 177517761858312422)) (.seq (.w4 159248885494121962 440302002045001950 10345762709504330 12738218064161742) (.seq (.w4 188947008239769822 43276852991038718 15980549151992170 177404395110863782) (.w4 418531530073779674 176140523763084061 413286778184209298 340099270))))))))
def a8 : List (Nat × Nat) := [(2908,42014083301682294854656012),(2980,329427728239951424799416283321435431206919),(2194,1257824460501553204928275914909),(330,174243349399701378786737495433012026900491),(2850,7200451027097028742073300799332363),(2992,3114213540335098525882469525096479920073383140078907432971),(905,209003989163982490605365603097478310385507637546577086237075439696),(186,2297249009259163449082399210728102604723961873),(2934,47152719006815671323697169),(2973,718712584456805089526739669551045476155409),(2594,67146620863298924107695624237487760585040369534815231571198655450953458930488682827857932)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137583665953056905 3171994794005426 153620107779441094 2463041380487534) (.w4 227082284732721514 224271520799593722 5956358766269198 70400962534470)) (.seq (.w4 171358434234018910 154600322098856402 298716721484075946 90435220081410174) (.w4 92396684481202426 128146274474199198 188947008119179430 176702760853771518))) (.seq (.seq (.w4 1104139598762766 259872096716390437 47922830991895490 224131285647688962) (.w4 189082218105345794 373026033590534270 127403989153289994 50881998832079066)) (.seq (.w4 127582856216118682 122944128480905374 339674719253235854 227082319093501714) (.w4 307447376417592570 177123366972365030 420564201982596006 394147051046776670)))) (.seq (.seq (.seq (.w4 10631081333435958 156999508155631086 373026033781380866 175856884240291594) (.w4 220894237608154023 115900317631846526 227082319093501714 80434533891289302)) (.seq (.w4 248619505746911086 227082319093501714 775539149877462 314201843676556238) (.w4 45957114495959786 72204884050690 176139707792043102 431436137259795166))) (.seq (.seq (.w4 101263786192076830 189085606932056222 177122817338316026 373024848179565326) (.w4 26288118490666762 26260192569274049 399624100373792430 27097341865694098)) (.seq (.w4 153620373901083358 2463041380491810 147566419878291818 325464965983963438) (.seq (.w4 227082284732714406 224271520799593722 431436137261110030 325504050278629406) (.w4 176849683099228965 176278933609450078 399625474763467726 394135338286777682)))))) (.seq (.seq (.seq (.seq (.w4 384155217276240062 177122838527812642 207240639768762590 2463041615894278) (.w4 80856446924031182 77619544551000538 77902110518616742 189086581810464930)) (.seq (.w4 171634759589631754 431436136116498646 80858826299736518 298724843196451646) (.w4 207522217791919358 298755895946580750 78716965559543449 80187630072958494))) (.seq (.seq (.w4 205131144912250077 294219852140287683 127019352200253386 71293036505632283) (.w4 48204052198391810 311278233720787362 52436579504694513 46128810108585246)) (.seq (.w4 205267617512227621 357233195246491342 344459062900262550 344503611157317922) (.seq (.w4 215261164659482869 97331605134612806 223010650384992934 341365690951342326) (.w4 155867002686481978 40743505065739082 341395222951428370 411451817642238357))))) (.seq (.seq (.seq (.w4 394845592974201190 364863894212817110 211117026117418 226804911396028970) (.w4 390724293710256426 158824065976445790 211042781044873078 81146334359294386)) (.seq (.w4 227089002255819450 77619080736607982 386115951526217878 167412969907491878) (.w4 163331591193166690 171493347597287886 359521174988457086 228071673540716026))) (.seq (.seq (.w4 215263320959163574 439876121659513158 436086633582996051 12468584671290962) (.w4 211125573190834 40744750605336578 33848472222105882 119559280889004486)) (.seq (.w4 111964782043695478 264662385378003618 91273829906849626 298439309546950338) (.seq (.w4 188241225062096154 29344146447991342 497690449619906 226383098555858950) (.w4 417358269444075118 36105507476019818 222998702946455874 229057222506254602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 15978380031758626 156721606750442250 92255637724922006 420174131660130998) (.w4 215265880653894502 9647816265412822 492600575590958 40885496683626502)) (.seq (.w4 84625715273083486 362338484332466326 239188470402845290 119277519141671866) (.w4 344183966865756938 258609844432470786 86911972824650598 223289231634532926))) (.seq (.seq (.w4 189093956224617194 439885390199062982 40745721601238583 250724946156786058) (.w4 139121693937964262 392877806394479006 179091454064140254 154324426479448014)) (.seq (.w4 15978393030958262 95352463788020034 171492269677546366 156721606594602490) (.seq (.w4 430634954062767546 41169772343268581 158400058409820450 262135651663810846) (.w4 96475928735456658 261560624256058546 430592614321560886 156578347941433742))))) (.seq (.seq (.seq (.w4 301671293911499714 92255921305883866 342067698976361110 339815448397812582) (.w4 149395426327113942 93812593681829422 154321256673121494 81843958542834870)) (.seq (.w4 341223373037966090 92256076075700582 391613418404819158 262693701070815318) (.w4 6967105069587314 211121354768886 40744750605205506 339816234377478998))) (.seq (.seq (.w4 301671293799966178 10777671977505722 432420612550235366 88032542639851714) (.w4 73398972911062 127872831071133946 77339379535907062 258609844360776342)) (.seq (.w4 15978393097541990 342067699040194818 339815448397812582 435479884667231090) (.seq (.w4 19641008095828510 211121354768582 40744750605205506 33852148429171282) (.w4 344176436894597574 266352510908308110 96475760940490026 41165717491887782)))))) (.seq (.seq (.seq (.seq (.w4 341223372960236678 180786510069698918 439885390218603090 86345311876450999) (.w4 95352300650964498 18238327714023574 153621954517605558 85221310525412370)) (.seq (.w4 156571673447305878 174736030870868922 341927296700846438 15984118108064438) (.w4 144047638251155670 132656866299546026 110948109591972458 369233839593295266))) (.seq (.seq (.w4 187817088190845234 285075566081279278 142789557157429434 188241499707872478) (.w4 30892808583320642 341926501849305426 180780248327324782 228916519329671762)) (.seq (.w4 153616001625299310 174736030870864326 381233041926989282 227089002066026377) (.seq (.w4 439881979920977458 372780920069196471 110135195784389505 229194407932798446) (.w4 86910155949021162 394103561306966738 56237926027566990 41447192468717590))))) (.seq (.seq (.seq (.w4 31044262024119446 33850774171484918 88177020922172522 233277105057630802) (.w4 156717767048898618 86908257532317990 302379327806965910 227082284732713318)) (.seq (.w4 119564388636895586 174735962204080502 284231384933052630 775772431255438) (.w4 41307717700222994 381645917342598278 107456399109334509 381615311402372242))) (.seq (.seq (.w4 187962034635737614 145315994606047654 372752465793847166 174733484072181690) (.w4 85221331845850594 110411375077167542 92962288785756314 184861545112601334)) (.seq (.w4 439885390134053478 108729470385819519 379791393163906034 381190607675394498) (.seq (.w4 287463249987963158 77902338078089430 174733483925507642 85223509394397162) (.w4 129994054 0 0 0))))))))
def a9 : List (Nat × Nat) := [(320,18964180692732534317073),(1569,176913235148285621860720148849926674456022475862450261070249836588),(964,1449273222334755815782154975727852371532105492565508919231397769887788),(2122,510091748675010230241672364049),(2217,5760590602511620902176934651330571),(569,1381613929187182053460620222606),(1456,82209870612118796127838213),(902,51155244867641968450605090531853624347066511704176),(2211,3780319337046980442028284040680082218284392453),(327,2329656651213291760931078278673438908473755993900082225205),(1458,93091900341316166906978309),(2538,90674048666058111538536453),(2447,42374051293147007762431186995374211231),(699,5172596341504619662112315541127198),(681,163212402031820673585037474),(2425,53336855537100940304140167644874792985),(2805,60754499658152639289999366),(428,6024469902193604627606086613336108),(295,174245343343121960668128637953572843397149),(2430,220524242994916820712097972930096314687505),(648,8397548992433962312554270893916190),(1699,174237200989974891495494666547411000958984),(685,90063594263426529644865965538229346454),(2648,1025091429629824984658285346955),(793,740527213847322509842140931601994431537302),(2711,1427412408979812676708747479628922519583719453),(991,4539422689751144766198260401157388950427683053238128833105038270992091373832732233012027861475345)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169662201305567101 93525045346503250 86908257532318650 296995544745321914) (.w4 77761368800569698 114493436510537886 296995424486234450 77761360210635106)) (.seq (.w4 85078395206174862 302482644638832978 294079531127082690 154041895031220410) (.w4 119559311788149158 139517412036512118 85087187018255462 258607950306807566))) (.seq (.seq (.w4 119559097123284410 140530838279851075 158551249753803542 129277525716308134) (.w4 88033676303468738 153195253745126870 285770294132804358 295768604460916986)) (.seq (.w4 129553077846477494 135321450916810290 174733483898374294 228072055780087786) (.w4 119561364782654906 289436464274583766 134195843137604202 392732944760942806)))) (.seq (.seq (.seq (.w4 187814674366005986 130824280939897786 72956605436262 295763635092663974) (.w4 129549186742947590 77201442569259462 127868729264642386 187681333040715754)) (.seq (.w4 35115220162293974 156013044226261470 378938322597253666 287884272776972882) (.w4 93666440209568982 229201413015670706 85221250184714602 84797706304294214))) (.seq (.seq (.w4 420171773670264482 295763635092656518 129549186742947590 77201442569259462) (.w4 127868729264642386 439882912173463530 332222079219569799 154605858596786722)) (.seq (.w4 290275753593997570 92121355801927794 6548238308149390 301675618916567494) (.seq (.w4 227089002255941634 131813480479662294 135321450962292322 228071673489988790) (.w4 119559097104410042 110457168009958418 318317371672437589 432005800298752865)))))) (.seq (.seq (.seq (.seq (.w4 392741221967145942 156716018695089806 243270264799724290 11473109660271506) (.w4 210062725298069458 408356074069107138 156721606815067090 188100521690342842)) (.seq (.w4 3905841115107734 40465397332251713 180780278090893462 181484210403876006) (.w4 427640017576596450 177681197369339198 11190758520467538 56787587289383610))) (.seq (.seq (.w4 46949071588492870 40744943900231542 341218626801697598 156580826139793766) (.w4 188100886756659926 182444089479468254 180784586170369038 394137696579160638)) (.seq (.w4 56237449595923562 158413162121593522 228775781838560438 163332377303914834) (.w4 439880197754130786 59321777149489083 180782872363216798 294361006112838626)))) (.seq (.seq (.seq (.w4 77619286862012650 302383309227364106 157843778482155450 312796904212730046) (.w4 174733484055402910 228916506492741090 171492664834860474 441113515959981270)) (.seq (.w4 296468336193111702 7813406938830050 227079939690794454 129561680734265558) (.w4 77337627241678994 258612176576909042 228775781993616230 171494357045811538))) (.seq (.seq (.w4 339815443937171386 406632831312925398 262417530416212830 296464951767274466) (.w4 81136603058219190 227079939756329414 77207335066083542 134617767768952582)) (.seq (.w4 341223372960239338 156718153491224946 158827983099995578 357271392471462102) (.seq (.w4 147425075914703494 79449329667218034 400046313080689634 341223372862064898) (.w4 156718153491224946 188106023531255738 408457801571701142 304064776345034018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 411868261863327522 153479747994059806 158402467961973346 228775781993616230) (.w4 169669412556839250 439880760253682210 337847902153901375 68189166436943886)) (.seq (.w4 41597207452385282 296466313263518046 135462201294654018 47226655349475586) (.w4 133917460540889166 188238957209525802 341223372960242078 227930940346931570))) (.seq (.seq (.w4 167407614059288938 15978689436910018 132233240652353890 16260907258024714) (.w4 79418084987441878 133923370415888462 338268070438837802 227929110501992602)) (.seq (.w4 228072081562604390 12178511080790378 171492664697623074 169659538455855534) (.w4 246225846390993110 180786261057409434 306607869215703754 77337635779186630)))) (.seq (.seq (.seq (.w4 243689518818729890 215409139316887878 171491105784800698 30334496357331158) (.w4 365570399970198654 339815409554623410 182435207485400546 245517474170349734)) (.seq (.w4 138843049182561406 71612203212706 341228410791603306 188100762210210146) (.w4 211609131456762262 70375555280314 156571690636346506 301530075309845947))) (.seq (.seq (.w4 266918132272408350 306602041120986150 411873007782011166 90992354708226910) (.w4 107737500160559478 141654865543110690 78185419475193010 151086338828863630)) (.seq (.w4 76915419088491538 303791259684112538 302522161458522722 229201413097594038) (.seq (.w4 339815448292432230 158405783527428494 284928788929425622 297036826778865110) (.w4 243689518812302898 174733483940456602 158128938578942310 30057857539748054)))))) (.seq (.seq (.seq (.seq (.w4 106338371745158210 265364629885880462 124627283098936790 174733483918690758) (.w4 339815448280635750 171491105765528790 400046312850653730 57117659995378070)) (.seq (.w4 152208725722731741 251290859403285434 77619286901204618 57078116303965750) (.w4 227794038292157658 187683811133561190 171493613946081942 158412251588527238))) (.seq (.seq (.w4 122796032402370774 297031934639415530 249318202442981826 228775781993618614) (.w4 12174288955183462 171491105784791490 400046312863498670 156570943426205626)) (.seq (.w4 439879854156747050 128005141683411887 227791517182142622 365895709485242726) (.seq (.w4 179093292458253597 79452044168341682 132656247624371670 174733484027745510) (.w4 12178502320334306 15134513430992086 72531281384674 15978689436920938))))) (.seq (.seq (.seq (.w4 158410413486444898 112668753100517590 98456213380471974 127864679038912938) (.w4 179093876496730474 25968426758899870 84233949011837690 365713800402110798)) (.seq (.w4 70868934066381498 174733484168118274 156718179261031906 16260907255271714) (.w4 15838076317668106 156570943426205626 158405783684190506 46947794897318102))) (.seq (.seq (.w4 212822116075302 211045435438333954 25973022494758782 381760562717594842) (.w4 174733484027748758 228072081562609122 187673812380225894 167407704267358670)) (.seq (.w4 15978689436910018 188106023529419106 72700483228643542 207946083840502890) (.seq (.w4 249325688636643662 156721606594600118 163332377155539234 339815383801332166) (.w4 134446442934375650 132227004340570270 298476010176847890 0))))))))
def a10 : List (Nat × Nat) := [(2056,10953501509533913310284082289254550),(2261,1262775918316581869878943137975),(2790,273613942467777404927385090180312986034193),(2599,557140121105108996596807467104),(1771,41875448743574662935948801468528861213),(1619,41874860548716893817968753084920504349),(2120,329432215662432061150151049038269892411488)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 298482452563042593 72833787004396929 85216556043015234 321808595972985826) (.w4 86771007612199146 188242161042000230 132651935467505806 365859103384997422)) (.seq (.w4 227790619575132410 209774335457827174 51871327224793346 298438678415736834) (.w4 258610862354538938 404035568763348410 156437739529641265 129270177105908142))) (.seq (.seq (.w4 122797412193870374 133915819842144406 403990995527732694 51863927266808242) (.w4 158412251588527266 209778497358465282 341223372960240006 339815448293218662)) (.seq (.w4 209817834845705430 344315508722041673 31034628391250134 188242126774014302) (.w4 265370797203591446 92396744797659558 177683447794831086 106331306484372498)))) (.seq (.seq (.seq (.w4 187822993945594802 174733484007824302 167414228376036834 339815443984095050) (.w4 154604840401306050 81135658280357550 171491316077892130 213853161757573550)) (.seq (.w4 88038254980966562 229196332229396738 163330573574412646 15134513538990534) (.w4 88079907273774294 302383764539775917 187678773164575174 156576977898509066))) (.seq (.seq (.w4 15833455070881210 154319152061677998 369473779290280234 275076843561750742) (.w4 40466788901389150 321798867897091094 86769048918102342 188236393049688422)) (.seq (.w4 132657291534600334 365851935197564462 88038400973414650 171493738623604554) (.seq (.w4 15129763334132950 154319143475544410 228075513190751414 156580826207164778) (.w4 181446179860189482 366837032991793246 258610312598726074 36386384383946966)))))) (.seq (.seq (.seq (.seq (.w4 124630122183726186 129558013019885954 134195555303099954 366837037454921450) (.w4 228065471552495922 158118999971143970 258615505214181674 81847823017029846)) (.seq (.w4 37085451483944002 36526894319375114 280140764617443606 167416397296766650) (.w4 163328223926094402 154609195839196726 299004686354944350 339817625639785174))) (.seq (.seq (.w4 439880352069653258 130543128052408655 228773612996726446 169663760550402410) (.w4 300017572605395290 378941204316755173 174735962232531118 156430089979629866)) (.seq (.w4 16823114181186314 378984295968478422 81562942961030161 156432516563405174) (.w4 81566348040311562 37085451483944002 92403268707226854 378942617398610078)))) (.seq (.seq (.seq (.w4 16682376835574274 366841418295738846 174733483808723722 169663760550402386) (.w4 287989264613572954 243136975492679694 157984507404551294 167412020693640674)) (.seq (.w4 71273091995579 432135486677659434 291118297300406550 155590861829904314) (.w4 362334086309811170 317441275742065882 293652680177035334 16679954402314818))) (.seq (.seq (.w4 77763189727496358 227089062266865818 368391587957514642 228775781993613582) (.w4 366836973042210794 154470940576256270 169666934377489850 231448530232914134)) (.seq (.w4 424964055358310094 400622001846169006 70379504207886 341219275547018382) (.seq (.w4 154323438640765298 378377550040862990 169663820604313894 302379327789536274) (.w4 188241723193633026 245662750416416982 245702840639750858 85222087587337281))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156010136589764962 167417612810393970 188107385056823703 154470940522251230) (.w4 439882912019719610 188096733537928159 291540453881481438 156290043992017250)) (.seq (.w4 378375578905809186 258610467371290918 17949451359334614 226522453174462634) (.w4 182475502032203566 400617809926625918 132926800439870282 243125246156931074))) (.seq (.seq (.w4 167414739344498782 187675792231958946 227089062266865802 90426656258335122) (.w4 228072081666935122 153626163515822438 154470940636416598 156578347960444346)) (.seq (.w4 439877392992375510 419197499131990743 179094065330324414 22740647186074378) (.w4 400611818256533654 295764507194626454 77619089333623094 228067473017606870)))) (.seq (.seq (.seq (.w4 339815379712938370 77806070849540966 180778530039207017 378243181940247306) (.w4 420180797570088962 228075513154046098 339815379712936534 77762240708285286)) (.seq (.w4 387811509096657110 30616148407292966 86347222996681730 93108261732418678) (.w4 156578347941571074 227089165279496354 135321455216240898 439880352372955474))) (.seq (.seq (.w4 291827207426312615 37090073070079682 366837046162035038 302379327863987382) (.w4 228072029881698462 339815998007092510 79877597056053462 424964725373211014)) (.seq (.w4 183885642713738670 77760303583143394 77619484622918870 24284176947284122) (.seq (.w4 82448712796086 212384051430534 41306472211743882 86906651042721370) (.w4 369374766073320466 157700485385226574 174735962135538178 181458549366004918)))))) (.seq (.seq (.seq (.seq (.w4 116887176360690474 268178017891450918 157845968883351650 211748598653593706) (.w4 179094838641497990 238633668165970882 341793731525018194 29343888777086518)) (.seq (.w4 24278932953836530 633342360748074 41307717700222982 180779955972670602) (.w4 156718174966457826 93102536845496610 258609848931914114 187682668606589090))) (.seq (.seq (.w4 77478356098294066 77337807848282422 174735962204081926 130823210387353814) (.w4 181485829690035458 391181805640159662 226669804652010754 211121474181422)) (.seq (.w4 40885497040797698 341219150973830278 156575268622635366 222616944777172198) (.seq (.w4 113506595014912781 118862492271973602 177687871710635294 153338959053917090) (.w4 317441275742065882 114353712704331930 158402407595706706 367404441300312370))))) (.seq (.seq (.seq (.w4 228775781993621734 93102536845498706 174735962135538178 439877392969833654) (.w4 378235017380931815 179091011657205906 155586060257273230 228076342125072134)) (.seq (.w4 339815379712936534 368428984303293286 85641572991837789 77337601429940370) (.w4 369368014315260234 366836973042211146 93105740712191418 369414146824016218))) (.seq (.seq (.w4 40750312549593141 31174842213539618 146726547660281054 156721606576380054) (.w4 187678274853348794 188237522574316182 316600729037869463 183878220935538894)) (.seq (.w4 35396507049596130 179092510733047882 229193536240952926 154325646253955402) (.seq (.w4 378375578707241146 77762240708284710 114358334228336986 107174417171026018) (.w4 96759370515679950 90146990 0 0))))))))
def a11 : List (Nat × Nat) := [(86,62267206333058032733528093),(1745,544486018832398274658248489313416157470767),(247,560819572444603320904490470470141031718965),(2071,560819572444603320904785920117595668226109),(552,4178681505948866802870779124391969),(2617,4178681505948866802870779124391996),(2624,4178681505948866802904314363347009),(1125,63665084698254307313061600880081667055077493959770334066718492507851003744865816351604756),(687,37939702524884026766437758876206312907286302186301822879383585508873176103269520347003310042534772783)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 77337867723933865 34838066999789714 83957409012451850 369372468190447774) (.w4 180782636310796626 91130986617614550 317298184472695190 35396507141215338)) (.seq (.w4 79873217060209278 219346052211870198 93109043523030722 77765354462587394) (.w4 114358334228336986 181489888401363042 77478356098286558 339817625972447542))) (.seq (.seq (.w4 34881137003402086 130819917453400509 35396507141215338 157702933645169634) (.w4 77478356134863250 174735962204084534 434950428727423190 364732486245094630)) (.seq (.w4 33989046354389534 188100470196736954 243557332615236534 245661243881228510) (.w4 34843074736100370 92396779159360150 77337811883461810 77478343303956638)))) (.seq (.seq (.seq (.w4 156300253171753266 341222818741037286 154323438640109898 154470940576262330) (.w4 439882912019719610 354449535550138883 20090888512283802 406528204486553329)) (.seq (.w4 394986874987456874 395021338535331286 205447808732833733 361389713058896713) (.w4 53165207611974229 211605288771192485 70871455311532442 51440636619065006))) (.seq (.seq (.w4 394563954613329183 397243589002598286 436052047125092590 12889396980556266) (.w4 287044284594039643 157702087563221462 211188827292117290 492600575863642)) (.seq (.w4 141523667152996338 62711374059997334 24278507423598142 262264311707927134) (.seq (.w4 341223372960236982 223286830967886182 35541681364867310 181451548569310434) (.w4 113228418345676910 256779183281474714 188097738568307942 2192814883803566)))))) (.seq (.seq (.seq (.seq (.w4 179091471290408318 77620214705619030 215405677535497782 70300550834750278) (.w4 35541080057259490 183876210940511662 188945410559779130 227648120979265222)) (.seq (.w4 167372959305635814 49612827251515934 157702100550360194 215264935723864842) (.w4 341925058876319559 221732739780250770 78890537140951194 180779801426599902))) (.seq (.seq (.w4 153339221231475602 222864622827274346 341218107436898542 232709529504123642) (.w4 128003114440132810 87897135137495094 174733484074275946 171493442262865146)) (.seq (.w4 171537238053820742 180784882489435397 171501426590949342 223286830996718406) (.seq (.w4 24277867776252146 238059375011366278 227791731870598366 3031321493967138) (.w4 211181414066761378 134337091669524586 258617957549805494 212603037225830))))) (.seq (.seq (.seq (.w4 215264935866869130 211604579737872702 439876104381470406 180782052278699379) (.w4 187819922996275018 222998664506187082 205136273297971402 179098867297091646)) (.seq (.w4 77621047715371334 215405677535497782 439881589247906178 430030974545465275) (.w4 420031126383955898 157701688144896314 62980779825895282 211600959144787978))) (.seq (.seq (.w4 32727927868559794 371486730194322822 44128467540055290 227653300956758030) (.w4 205136273297840102 44169810893800434 188239352274293689 36663243180151826)) (.seq (.w4 44130653984592222 429754824922694190 3736112805914082 223005360145639742) (.seq (.w4 2187691331754222 235248099066479602 392598942754313115 433408227356250150) (.w4 103515916780767382 96197464263166118 228350842070961038 183175495510333782))))))) (.seq (.seq (.seq (.seq (.seq (.w4 180079060538168482 158267197819917358 344709186840106874 220190524536064286) (.w4 218044274794239986 127862630351318922 103515586000783518 392449482108111718)) (.seq (.w4 215683377237924362 234587632849197398 178812225579195329 139829834156978390) (.w4 234014435109574770 139404672088745189 99435474487152186 179940509074791070))) (.seq (.seq (.w4 233983988125471758 215687165406680026 156020396325187798 230322580062798594) (.w4 128146055343317046 96197464240098378 185993273234885350 178531098347377714)) (.seq (.w4 228354531451278162 215685030741088494 123782788347965654 176279096719781166) (.w4 176138384937784234 67350780327827998 52706788537337690 156430837180338570)))) (.seq (.seq (.seq (.w4 494756610244614 331939685233394058 153628083616286670 188951414686679126) (.w4 224694252987291846 159385272325450090 211605275553632610 154469806665830786)) (.seq (.w4 5664992479871262 47511939922991682 352279726194882 19351999501893638) (.w4 153621769839641122 275183776275699450 236522412735663002 153619764017039454))) (.seq (.seq (.w4 84515586060693718 275217473575651962 157838637387682598 156290065330537454) (.w4 166288560578173798 19211236589371418 635485514958150 211116970016782)) (.seq (.w4 42574380904940738 222867113771730102 211041101660225978 207945954991740794) (.seq (.w4 156999237559719746 1308168800113010 157843512135717126 351356264844726638) (.w4 351392893346449642 270854066217226917 174173364342164250 261004782620968238)))))) (.seq (.seq (.seq (.seq (.w4 215266387345354630 214702002921869678 77057599636969438 220329350729904002) (.w4 226798786769129798 276309792541841706 172899532862590938 341926991586988710)) (.seq (.w4 35404298073875890 71659591244074 304773381152507042 41025362261515666) (.w4 209353407133189930 118998341881632742 427914685039319002 78183057273329586))) (.seq (.seq (.w4 215686929173909054 15556240762147202 266211308298416342 19493424224612554) (.w4 236518648898230078 6827217775566226 170503941775491082 157138196985221902)) (.seq (.w4 278594275718142070 77620214571535670 215686929173909046 439879785333330306) (.seq (.w4 102252796940817167 287179687710364058 30471966400906366 170086436714513382) (.w4 169943096413850522 156997347629406894 41026947298301914 90146216234520930))))) (.seq (.seq (.seq (.w4 220337596940094954 77619432901384114 215687165397110326 16400987746277498) (.w4 240591211093495438 213158262825232082 274937549217267906 170046142655702182)) (.seq (.w4 159671454473985246 216387970990283438 90146216238455166 220337596940095206) (.w4 128003114416281522 220471857758541878 439883410229366414 158832883832365027))) (.seq (.seq (.w4 241297677381217098 170086075901485890 156432830252916602 72974305436571454) (.w4 90146216217481570 220337596940094434 128003114451015602 220471857758541878)) (.seq (.w4 274935801077769890 258750556161253346 16400987745353794 349669632209387962) (.seq (.w4 225391296105490750 41035051846277370 349776608299258242 102254313161822086) (.w4 156577016557936610 267489714 0 0))))))))
def a12 : List (Nat × Nat) := [(2688,510092957269148779647311904833),(142,1918011102017576876553319066728824796617220137),(2888,11693407039516145988919016353817112607408240279556),(2806,1416263397509832544345414954837569302757163013),(1459,60485958956979995066422473189736398853),(2567,106393736843946474179567633),(377,86442882012315712676405255),(2822,63145510609706830260743200609292222471),(2774,26616909974696159275115959260443445511551103731660862500610058),(1564,581897712559173115397392425006),(1666,11952938195202392368843568882171272620083432578096318889967623),(1270,539805937834718236206338244625),(1622,6295127411984830543431971871393736902760278908726824868311063494293331975),(71,11693418215752697584695827256983593819485937737741),(1477,1388540931897372693773092053573775720774487031177406160789097156845582),(1494,42021138393635981930884218749080538939664680206347),(298,10587833791185874998182532992073769),(1219,7040482317504877506432902362103388761261244829366736275275144697185681414),(16,392123266544448104672804618332731425775279492567277581),(2040,68141236985618784276110315480354312635582928603459267884380499541834071582584730835861521)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 77619888189022177 215687165397110326 167692718281398394 155595964447130042) (.w4 224975753724635454 258750556310544006 153615176992620610 132370970448081110)) (.seq (.w4 126316768508186330 59326036708536534 104922973856270094 167692718404862018) (.w4 240601407333663162 225391295967072582 213158262890109178 77057870433296006))) (.seq (.seq (.w4 213435125009035138 169942967561135827 170786881551667610 225257215818143702) (.w4 153483570698813507 139269582445679326 214835967114936386 6827737627957206)) (.seq (.w4 327390654370355418 371481812613398590 100104674442942378 153333560291430218) (.w4 139262873754213562 240600629825835694 225397648363558874 153621473613781242)))) (.seq (.seq (.seq (.w4 15551980098191423 322364427949015102 167871199998317278 197390368473946285) (.w4 196686702506481154 196123769732273686 195560841253164586 194997917069022782)) (.seq (.w4 194434984294946386 193731318327481958 202456767726950006 387526861266294130) (.w4 17522377982552358 192599254961952398 192460231217845914 57497133433034386))) (.seq (.seq (.w4 192041141331367254 191758648442295982 62284802044270250 241298690946042722) (.w4 210760803395638878 327426181265823454 27092780561006710 157000010808892614)) (.seq (.w4 214701594948605494 14578366905390770 225397905920165486 202879675989300862) (.seq (.w4 191197721438656726 190071787144680754 189508815715636502 222019162672534790) (.w4 199361045500860158 88738811285933574 371481288794772870 240876985376511914)))))) (.seq (.seq (.seq (.seq (.w4 77619888073412238 215687165397110326 427914684933019770 6832281708335490) (.w4 304498980284472966 154608894841229583 349662356512903438 100989221996789954)) (.seq (.w4 220337596940095206 128003114430175154 157702937952065590 391285611789228154) (.w4 432558712717510474 396810295831506466 161923383207461614 206960788230312446))) (.seq (.seq (.w4 258722631409277182 306034615784647006 170790128450350210 391320777512522490) (.w4 349810086384444682 156577007966427098 78468024061729030 128003114460449486)) (.seq (.w4 128570423891400758 215684133193846494 134197277661927398 158125081883641998) (.w4 241299141924425358 171036416085268598 169775967479333306 77057870450339970)))) (.seq (.seq (.seq (.w4 126318619768991618 415532645396353322 415502921922838970 349667231328305902) (.w4 157708396687982606 320535941391913690 170503941886743259 268881580797891311)) (.seq (.w4 171214896578499302 214840958176922446 153478975047800802 143064868861848706) (.w4 218076653142084686 170932407886354418 77057870250577478 48355419877355394))) (.seq (.seq (.w4 213435125187805198 131103990740619562 15978822574346994 81703315650584198) (.w4 82261562462116166 310929492395360698 68471367371129830 153345522015083182)) (.seq (.w4 397653784090969670 170930874529808578 77620811571990086 77057681231253222) (.seq (.w4 396251211373811766 349662304896223214 228212565639632818 230042423508930882) (.w4 223708553700118826 166140796339296506 131103552599425490 15978822574346994))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170513541244322234 439881967040792850 6546511932588499 306043609371448042) (.w4 320531989972061358 133782353767108330 39619902996415574 167692718152683962)) (.seq (.w4 15551980100981494 154607151295959306 213158262888797938 81703315650584198) (.w4 273770075102841122 401043672923178786 161226963068326174 427922274193055446))) (.seq (.seq (.w4 77337601452215906 372607454790618854 39619902996418266 220331051486872682) (.w4 154607142706682230 223709060489090806 161641946934487358 160097158681925362)) (.seq (.w4 274931158245376430 82263555331007654 13265722892032326 241304768584819154) (.w4 134203484065436158 157696680370702478 8233591937903614 155597527978147854)))) (.seq (.seq (.seq (.w4 154606854928405210 371483431867586294 161928554454652842 227648090960105970) (.w4 160089363452068242 169848388142432686 400190954558003253 220475950801029278)) (.seq (.w4 215685142571851398 439879969996870130 242705215679669975 215123803073618754) (.w4 160483329034490354 297453429750310154 231310443891596018 134197350660383370))) (.seq (.seq (.w4 78463900775287814 274937235673257946 161643587564283046 70548083909400306) (.w4 71285129174131910 48202604794424866 394570530197144926 77066833869483078)) (.seq (.w4 169804729976294510 159953041293378666 161637437034660270 274931158245380602) (.seq (.w4 206679313312457894 220331051482157806 153478975054879062 81700622612896118) (.w4 10497240523706722 157708066080621510 220331051444416386 213158262880671710)))))) (.seq (.seq (.seq (.seq (.w4 264910137372250610 274934615669673070 206677934620615846 396810153761606767) (.w4 77060773673370606 162204896838749294 330108169408292566 229373886082390342)) (.seq (.w4 114080793295658609 160476396969990066 400895483691476234 242703789414745966) (.w4 311107277043995134 134197350660382058 90145331362336334 161215267576678582))) (.seq (.seq (.w4 349810026102064134 156577007966427098 161923374677825790 162206262639532018) (.w4 227652961516592658 115904675931986262 214699786596979158 147998681688545246)) (.seq (.w4 268892198110039082 326307196263533862 215123755879174594 330108169273676130) (.seq (.w4 156152338701552274 149677808535671246 110835138033289374 122796085081999534) (.w4 396251211178380866 206677934620607838 220472240010105326 37236113408504022))))) (.seq (.seq (.seq (.w4 337147285697663494 396246688462608758 8233591931209054 223566278790545422) (.w4 330108169273678042 161640087304867558 161925427612817138 81705136623522058)) (.seq (.w4 149498649411391950 119004110227443806 74525450185149670 230042449143466078) (.w4 274935625074546810 206677934620615846 8281751573172718 215688286324457741))) (.seq (.seq (.w4 270855603649842694 227647816197152390 9539060207393110 9502660359294685) (.w4 118435512356770302 214983069825568050 162345436734234130 330108169273680966)) (.seq (.w4 218076644551625602 215681676594844034 227647816082199026 9548388961687894) (.seq (.w4 160656737183538753 43701092826164990 64246665634065346 206960788286151134) (.w4 371483474818570454 48355419875907498 233028370916507662 256111925679299693))))))))
def a13 : List (Nat × Nat) := [(2040,43847658613406004049824669699748486071442404286510),(1195,5517409672681668360892154437173265),(2647,76168340985937581604085793),(1211,60452305330947398843244577),(2485,190088386258788855551125918282502883711315658203013136),(580,72543186917143820821340193),(795,1819901313604305873424210643498991428714401563163630949590362669694992),(110,10912567778754109417937844930060346),(1629,1544935114794665967823613923570541103501623372572556263440),(2210,71117856131500592005598325480563810320),(58,735049793588022458984183730096692674437136),(67,404124206436144041648597193036652315042766069357355024),(1655,40376068089166998778406442070909129751006508613648),(1819,435593334437109213907286388962816837279760)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 273528258969672813 158544601080467926 64538483165827582 229472485650141666) (.w4 9501505004047654 232995754926213978 128003114430172338 48355419877349430)) (.seq (.w4 400903416471553170 8243113986558022 220471836271251778 126318478029033826) (.w4 228215911470013970 100988642045136362 227647816082199026 412546258250174970))) (.seq (.seq (.w4 161641942483666642 8273234641492294 111961441691829365 156575195542399454) (.w4 206677934541835782 161787816966295218 40152480095869134 1347638351302954)) (.seq (.w4 160664515277427202 224973653346294238 330108169273678082 254810176921994386) (.w4 134205888922715938 396251211373807758 371489354419733854 160376688310425514)))) (.seq (.seq (.seq (.w4 223425699979789026 206677934618515574 347804629636289006 349385717697417646) (.w4 162204901282882606 159668980564692706 56506112313727454 61019530601764866)) (.seq (.w4 126318722842169758 132363932099088014 72329634058758 134203269248658990) (.w4 220337596940095574 149678229506168754 157703010873182366 417919986748566526))) (.seq (.seq (.w4 207104558014736702 228212144678180850 8238071751840246 160375309490520802) (.w4 347804629899876474 160665181128693606 162068999773168686 75792087576809178)) (.seq (.w4 222729919481582010 77057870262901214 10630635014131378 64258756151939458) (.seq (.w4 70817599128926 415953501689413646 161782675890450022 225260424304468478) (.w4 207102032567933178 161919272781943278 160799085379131314 149826031286456782)))))) (.seq (.seq (.seq (.seq (.w4 326591170833747298 128007400826146830 132367849379268766 274934547037755514) (.w4 439879214091019430 351069679757725027 33719971159933870 223567816194468874)) (.seq (.w4 398230060655810774 634785442769918 207095959314825222 10638562386482934) (.w4 359661946551479366 159922917237654078 376271620516020662 162072560307211494))) (.seq (.seq (.w4 137433836169660478 213158262879097266 228210731676279294 156577274206555662) (.w4 274936990812147342 160652609757979814 322046422535573978 133777994341224386)) (.seq (.w4 131101581179821582 154600592816413150 126318477982241230 274934723111358962) (.w4 376303677901317286 268599873867686213 415287648691228402 40603708164352321)))) (.seq (.seq (.seq (.w4 414401536664601734 161077678377741446 133773862606284494 131100649193538542) (.w4 213158262873067982 156441201046655330 132367849465123014 215690275006385670)) (.seq (.w4 223425700021473778 31316424510640486 322782655793924042 22730347833793514) (.w4 405957583661236574 151085316703454186 306184480018862498 20200607922983374))) (.seq (.seq (.w4 159526709900945726 118752029800737222 14714740687971629 160088908046467434) (.w4 161925591060393214 371481374720462126 160379711827023786 351038104232335102)) (.seq (.w4 348817884585198274 120404582892775998 53557269490239646 223567816147538306) (.seq (.w4 439879798150469850 493335302933843 119990878998038234 407755350863450462) (.w4 348256798429482510 119979033284521030 15129973784517086 162352777011855362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155304434751311150 206960788226644090 161784707352439102 206677934620612814) (.w4 207100108515250498 161224626455612719 160370666490892742 126318860286896446)) (.seq (.w4 223425700021473778 334861754441080454 223306100583478 38211261432015882) (.w4 73959373397861679 396259723641161638 775522971093030 335307506254675974))) (.seq (.seq (.w4 61714554920179442 78183786451141206 152211517241233122 328415874880972526) (.w4 18507424596567458 48206564754391050 53562767295458798 137716531078173066)) (.seq (.w4 161926518440134518 160653726320361474 422155043872256142 15129578833388590) (.w4 223567811912210550 213158262888798422 161640860310116694 274937501913388786)))) (.seq (.seq (.seq (.w4 207104557960996006 439879914121004094 399073275478454043 100147270761648454) (.w4 156291238171192510 270291296639062502 269162896886670278 214983065580022774)) (.seq (.w4 223709060489090806 126318860286896446 223425700021473778 207104558123654790) (.w4 38223175416486366 396004851800543750 151798715131304533 114353661277708338))) (.seq (.seq (.w4 107034955277207710 427918988467965494 228212565639632818 439879866842814450) (.w4 145883256715779587 128004939767024818 220471999483026946 270334954879654230)) (.seq (.w4 48213303557948089 157708525859440346 325882574315789826 160652609719840906) (.seq (.w4 424258044389436406 371483423262052706 161643823787349930 155454629990307570) (.w4 162341859094372862 429040970614280654 439879729393502654 121813066105008035)))))) (.seq (.seq (.seq (.seq (.w4 161218450445107498 120692264082812834 97746345470659998 78182262583265466) (.w4 134768817473259686 94650043410484978 160377083362219994 223567816194462054)) (.seq (.w4 215686705978480854 161640980519521798 223425699951875826 161365604501229806) (.w4 134900624652079570 161218875574652662 159958804991773322 9789701801454786))) (.seq (.seq (.w4 155590191860224454 374432811716645198 18507733499052970 492592088678454) (.w4 48206564876816890 393303278624769374 220471789197929422 223849802287879926)) (.seq (.w4 161640860310116694 274937501913388786 207104557960996006 161360424665809982) (.seq (.w4 213158262699142938 253971334438957270 137439299333462398 268741711042383498) (.w4 125330588318503254 77058265394515686 114355722811813762 218076644551626802))))) (.seq (.seq (.seq (.w4 152495796911806450 125154289779416710 162204742192533314 34422833954498338) (.w4 420739662904234470 160097863125631050 223709060489090806 155454629990305286)) (.seq (.w4 162341859094372862 10626297093755370 80578717157364174 220337596940094954) (.w4 128003114416281522 160654241843714102 228212144678180850 439881748128928246))) (.seq (.seq (.w4 410189204635561655 213158262830472906 162350766919716358 90144945109537258) (.w4 147145392854863438 213435125260683406 218076644551625178 215685103682916738)) (.seq (.w4 161784707346403826 439887859864639694 114359004213452491 218076644551626802) (.seq (.w4 115198399690381298 14857212372562134 58194953583002086 394136669957467446) (.w4 10635384849761862 156891498479786891 0 0))))))))
def a14 : List (Nat × Nat) := [(2210,89727758006350397825217740490318290960),(58,4077195182736697388079275598667792),(1655,4868209157279629241650746988412944),(856,12857067688862697681085550884131084327720361252019457202044976),(3106,2576046778556830040102519817101323),(2555,750239421062617016023302529038),(2315,215079558869243046460098540867104094142475),(2673,42372671908531439529362456077112975376),(2950,654742822991980086409859941134439158104208),(852,1557196574968563466581111622538031163389717499449905889291),(2379,11601806720446404648235396657538348367109198823435),(2382,18281090457218805173033218026208614788187864240607374638030859),(1920,104501643021451541853869037796866894923083331312722596792189272112),(3014,628922809513942161562720919568),(3048,13694709493096376967297319538216922444367428830386942573465249882907582528),(558,5152135655538214264087401485148176),(809,23204026029185128654393196738749883631342786969676),(2989,5152157939970595481561309819297808),(1970,5152192605011963042789858988122128),(2280,25513206802914963685192772315006930483204343164520452249067674),(1762,6460573830957455259790623623116190702138863523285364637719183633242243083),(1114,735052452814879310322211060776524632948941)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137440441824254945 152496140421241222 141374902421885346 231762347436740694) (.w4 152070573607035805 162209741517822394 277326736533822346 56518129999742886)) (.seq (.w4 154321544643280906 134197543938240182 84656350271966798 53563673239031186) (.w4 160654241843708206 220471990895187890 213158262888666874 206677934537382230))) (.seq (.seq (.w4 330108169364115958 38216548417999170 424258082976502278 423413682666320086) (.w4 161786077499173770 274936990812149966 273141020172297382 131943755542761177)) (.seq (.w4 321100132476849782 214983065634147526 274935337216841850 260268600792386494) (.w4 645471454430614 33296616225969886 415396818003504466 207104557966361170)))) (.seq (.seq (.seq (.w4 213158262689432638 206820561886456166 27381388557261014 398922294105931778) (.w4 321097298039221982 423413675175388370 223425700136425206 207104558008701426)) (.seq (.w4 9785995087381566 424255557640720838 213158262829683206 299564127224770307) (.w4 147715463995793662 131945331795759030 101408913132030118 213438204452211514))) (.seq (.seq (.w4 215686929171027926 116605216144821766 275682979492335842 140113316014006137) (.w4 100981499466288630 213435954015309478 214983065633888374 155307673338583150)) (.seq (.w4 71142848758788310 212303224887247542 155587245743997526 275646338927364390) (.seq (.w4 409616462061700898 116612517719773446 423413683788779342 155312152933237014) (.w4 38223175417661626 224973657780851206 126318400872847618 223425700021473778)))))) (.seq (.seq (.seq (.seq (.w4 306179150015831686 277007728805614030 77057870387153546 159115823212998530) (.w4 326159144366966110 156717917253742182 126318478034807102 274935302862737846)) (.seq (.w4 76636340925834406 101405691972061315 155592846301273582 161214795093575810) (.w4 323489796658507130 137855928373550618 213433265439837834 220049623806056566))) (.seq (.seq (.w4 228212342442104954 161784050174463494 151369489055684814 439879759658425990) (.w4 10487037000328171 77338983572934998 115056489821572494 374432807497699814)) (.seq (.w4 24699873766214778 492592097591822 421017671781124174 398791714585510486) (.w4 223709060488960122 228212342442105050 161643587621556726 207104557960992498)))) (.seq (.seq (.seq (.w4 330108169297007030 160511842357416450 439879798370927322 120831975302005423) (.w4 149678083620147182 323352834264338482 134197350599952550 128144994356366030)) (.seq (.w4 218080290978336310 160511842203021186 214842499944481498 156717921549883306) (.w4 161640860310116694 223425699952269042 392175085403967694 24185087846584674))) (.seq (.seq (.w4 160092404526813669 277046558426471290 158683380375694406 371481383165302706) (.w4 161640860310116266 274934723063650034 392171829713380518 38220100221866338)) (.seq (.w4 122348739832254926 111545959410239638 38074410635168966 24141377808827438) (.seq (.w4 220477952496567002 161784707352439102 206677934620612814 392175085403967694) (.w4 38220100221866338 100956641602245070 130259905297846422 214701762456137246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 161643823787349982 155313892501952242 322084337374637599 157703010873313446) (.w4 420880301559065670 162212632070392618 160377096412406762 215687165392529726)) (.seq (.w4 155450863198473734 330108169191624370 155308596759302646 299709132891861206) (.w4 77057548080582134 142219546628001186 323489963984761026 228212565632948146))) (.seq (.seq (.w4 155450863198473734 151369987137408690 439885093956420670 352288555967467) (.w4 161216264081309994 321386095990087362 206818633400258166 159532448124704978)) (.seq (.w4 132367849465123022 274934538380051518 206677934620615846 321414021685645814) (.w4 258895829089718405 216249746032369606 82687842406441286 128004656299182246)))) (.seq (.seq (.seq (.w4 427918988746492046 220331051467613102 156717921554864042 126318478048827650) (.w4 159530687034626546 151369987137408690 439885093956420670 116330144993420207)) (.seq (.w4 349104251422052698 2616032367804766 159957928833782214 134057175768435330) (.w4 371483470460034754 126318478048827306 330108169297006258 134197127290227046))) (.seq (.seq (.w4 161782555773831310 161643518899198158 420844203785524978 130964425715814814) (.w4 77619248400371274 25407929362091574 160661650880670974 220471788972352490)) (.seq (.w4 215687165392529726 155450863198473734 132369927991927294 161787816966292542) (.seq (.w4 420850148020263118 158685759551636194 162203865969796034 216106388483807286) (.w4 228212342442104954 206677934537381874 274931849709031746 161362348810642598)))))) (.seq (.seq (.seq (.seq (.w4 127975370328318954 150384661684097022 356570519379710338 70383814509918) (.w4 233003606137311686 371483328728072930 126318478048827306 207104558008701426)) (.seq (.w4 161787816966295218 155445722322507982 160380240113501210 95040100813710254) (.w4 95212177492090354 77065661458352950 220331051736705474 137434012324665466))) (.seq (.seq (.w4 349394027624509654 95635064107503778 123642296899012774 133773626362113638) (.w4 215684442571476706 126316506569576806 250560668931137158 437487187839356970)) (.seq (.w4 129830777567641986 322079213200015370 123650053677461114 371483423262052738) (.w4 207104557933860778 330108169279312310 161931234409254766 36955073587648990)))) (.seq (.seq (.seq (.w4 38220100220162538 161784050174464322 143486178589382862 149684148234426370) (.w4 280562551783362610 376123289243422266 417929315771029558 415250041883658654)) (.seq (.w4 232995853472829294 161356658178728878 155445722095363050 160377096252364722) (.w4 126318478048825702 223425700021473778 38258836688281222 86624953052893633))) (.seq (.seq (.w4 104505846739964374 139829276864352454 126321866715631282 223425700021473778) (.w4 349561485096328838 156290009715773909 161784050174463494 271176029790476494)) (.seq (.w4 162064099472778929 162200910987858362 40753997669270646 161926754980790274) (.seq (.w4 119420507105863374 326725199606125030 229760549158852606 371481494829340634) (.w4 160796847613613994 330108169279308862 220337596940095206 216421441489409970))))))))
def a15 : List (Nat × Nat) := [(2281,4888573283620886260335541902114912),(1958,5132046379392283401504476617793632),(585,23204014888340435662890186171283533499911382483088),(914,347124571944149983401413522401577215852558),(2969,190836766452102259206830462253773235692589124164329504),(271,6014350215940174897168),(1537,3353291076983602959599938078705833116322156161404229648400)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 215686856157892149 161784707346403826 439879798211025102 160660074413463559) (.w4 33848394625782214 348539269812100595 156714073163470847 132369915108199942)) (.seq (.w4 223425700136427142 26820672901123183 214701543414108486 41140713356200118) (.w4 333630897074667534 161921897148384242 150382617170481666 156717788354646206))) (.seq (.seq (.w4 330108169279311366 427914684965785318 128003114532411510 206677934620612662) (.w4 220472093919877462 110101872515944802 330949119602920770 70645807522874)) (.seq (.w4 311105138145700998 371483165571486202 427914684933019562 78183057266907254) (.w4 161643587616575038 223425700041529074 439879901230733434 110165913554693255)))) (.seq (.seq (.seq (.w4 7670470208465925 280563543998276666 95075503119208646 213156897029692778) (.w4 223567811852833230 77057870245857938 149680832389001090 156574375067322766)) (.seq (.w4 126318499575173386 132364774031560582 77620571278614150 161643587616575030) (.w4 223425700041529074 133597967850084474 345303738015354862 220049786962776262))) (.seq (.seq (.w4 216528940254304378 12290353042493066 326764936926136338 331379097283921041) (.w4 155588482540832862 162209926245718726 157845358977028550 216392540700871314)) (.seq (.w4 126316678445209558 132364774031560582 393291235786432134 371481494821738706) (.seq (.w4 427914684933019562 77620571169953910 161643587616575030 223425700041529074) (.w4 327678662258923642 160516046979017858 160655019183246546 270860800558834758)))))) (.seq (.seq (.seq (.seq (.w4 156717921548702086 206677934618257726 161784707461357190 155586459610192078) (.w4 75132058480871510 115479870246423685 160655199576591246 376685449107935342)) (.seq (.w4 215123807367800498 220337596940094602 78183057203992498 114357711322287678) (.w4 346571015094733274 149675437854896158 139826549691715850 161224867012873906))) (.seq (.seq (.w4 103658067398165510 38216883259508894 393291235680522590 223567807562455026) (.w4 223425700041529466 213158262829684470 216110974418399446 75086897038561478)) (.seq (.w4 153487457726042626 298018982578950630 216388662236611590 160796847613612390) (.w4 330108169279308862 206820562059985198 134199700220744142 213435125260683406)))) (.seq (.seq (.seq (.w4 128003114473032578 206677934620612662 220472093919877462 111928092610204002) (.w4 348399734938734790 14148998959140494 216388606382244270 274934723036516814)) (.seq (.w4 427914684963955878 213435125070238198 160904738340671986 73875606151798) (.w4 2616032669271702 160091588247232554 160515033469095562 155588473897554390))) (.seq (.seq (.w4 315749101491006346 151366774647104278 145878974579544554 77619888177875418) (.w4 393297566270688822 214983069935540146 156716087604221922 213158262888535798)) (.seq (.w4 206677934620612950 38215135218831798 161787816966295218 160623263581149390) (.seq (.w4 128744365656450814 280561323753804257 154603028063912322 134197767397515974) (.w4 103374852807133350 130259127656190414 352288398585466 216388701224633690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 153478850481428690 161640860219285782 274934723049101042 160799398857221286) (.w4 212724753669260350 20771129713302330 128711779792128122 315756523196451730)) (.seq (.w4 213428699882791702 371483466227454414 1912126031206314 494554799473298) (.w4 48202600570619230 223568103911533518 298016315395217142 161640860259519774))) (.seq (.seq (.w4 274934723049101042 160799398857221286 153337313154532414 160516055676690962) (.w4 161226760934854670 329124261162061962 125471690770813094 77900585678343342)) (.seq (.w4 134619520192678038 94654982792482538 151366774642905542 213158262880539114) (.w4 160796847644544518 161781516116493374 206677934541052110 23163486931721862)))) (.seq (.seq (.seq (.w4 157708396687982606 118190617509042182 161218424413561717 160939603672500126) (.w4 20769403188881066 104500787151573458 220331940547200746 213158262888667102)) (.seq (.w4 132368514928546230 130259363884109242 330108169348518386 58054920486988870) (.w4 48343342342670078 206820561840581582 78184250053988678 291401082165732498))) (.seq (.seq (.w4 132367874965835482 154604720149208710 212170626552103298 160652948921460382) (.w4 326591123651236326 160375116125901314 38215135287126334 161640980518997434)) (.seq (.w4 418635829158811378 23158135243613350 33003385593462798 157708396687851530) (.seq (.w4 118155433136953350 159957486340179711 70582730212836442 242571023570634714) (.w4 162204896765478522 207100086895317190 398783712881219846 71285013173700398)))))) (.seq (.seq (.seq (.seq (.w4 47921116940927186 353435314752798 216388701224633690 62988764342589650) (.w4 219768316338311622 274936990812147206 161782010114548902 214977679696140494)) (.seq (.w4 433367692765501550 77056152400236706 119418892144413574 94369367476474338) (.w4 156717754046288170 206677934537381874 274934723068628870 326341869535175846))) (.seq (.seq (.w4 81702958988861225 21188445925872130 156433349851939114 77901367475116734) (.w4 58345646929546994 160090815268720906 219768148829476982 371481494834452590)) (.seq (.w4 160796847613613994 130257482661037118 398788063665918450 223425631416954490) (.w4 48202600529854878 394559011040592130 206820561895231874 149218845510012190)))) (.seq (.seq (.seq (.w4 142788234568732822 161218136686530602 36244599948255698 153482543973598226) (.w4 156717758341259542 160796847696845018 14571198780081214 211353238044682)) (.seq (.w4 223566313130755414 213158262689437430 156581092354100294 118154015603625650) (.w4 161640860310769270 274937501913388786 110586403616793766 33857414309413205))) (.seq (.seq (.w4 161080328414494938 119424072030294502 15133989575527734 158975011741204758) (.w4 162060336964503410 159671282850267530 270154703594262794 118151043486253334)) (.seq (.w4 7390768993077086 211550792384870 47922581516648450 157708397032834394) (.seq (.w4 159530210224052230 223567811899757006 225257220121368790 161640860307761470) (.w4 274937501913388786 139859045286487206 161926424036184577 3763))))))))
def a16 : List (Nat × Nat) := [(1916,1059738637090827887172731232272),(1535,50061783605917605065692299937522429388808539340832),(2370,10953075650602435713259030048022544),(782,1262775918279652360081330593967),(2562,404122563696373624645800673263148532623254651525136480),(2321,25921812080248287915888596448545193995),(139,348491517940553787879622707528578479947872),(1919,129186471499606724472589289117679455087763654468513834717694484484),(993,9408573651202215583760),(940,258931415935624329538334367127698571060580213745491984)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157698458129338033 49893679816451702 14988548953015638 330108169409724826) (.w4 213158262689443550 14465731207954862 40325935705297405 223569864734347770)) (.seq (.w4 159676754640967898 34986160435859810 161927798346687678 162204583298142718) (.w4 14566577018438058 48204056493359110 65374614201379894 398920412928608034))) (.seq (.seq (.w4 223567816194469598 274937557806946522 37229843969811622 9781717279904262) (.w4 398962100189204942 77057930470827273 326163877445569402 151649275975903970)) (.seq (.w4 156717754046288306 159671587846692486 286302295577268578 40185494430224246) (.w4 162201040099421294 220324913867856302 220049769835206618 126318400872847482)))) (.seq (.seq (.seq (.w4 223425700021473778 159671587846692486 231350670548078946 60733176316498425) (.w4 157698458495294694 72562268098472898 206815201620854334 330108169364379386)) (.seq (.w4 304874103643116038 33847733492065922 338971156404179430 346746696559695614) (.w4 162204896980053101 346711748359426278 12315773686716846 206393044944093394))) (.seq (.seq (.w4 9793429668435666 213158262824042926 38215135396044422 139827648960467386) (.w4 362615057930359246 286332771698418314 424680183770853250 152212543756905582)) (.seq (.w4 214842499944485078 220471990894663646 161784050174463494 159676754640967886) (.seq (.w4 161894363447362594 155593658092294006 220325575292300802 220049769835206618) (.w4 206677934537382010 330108169364115958 371482894931399010 439876980545099690)))))) (.seq (.seq (.seq (.seq (.w4 160652648616461431 162204587750265338 161643823787345014 159676754640967410) (.w4 102211828242908194 77062766484853150 320534571378872790 161784303627079898)) (.seq (.w4 274936990812149966 378553532093899942 103517085132591345 160936846600898710) (.w4 118442147916618946 338971156331303398 228212565772145150 161643587621556726))) (.seq (.seq (.w4 156575328585455346 40748186691896354 362658747102463778 125337421554191845) (.w4 286332870409523526 229479490742071170 161929155748761254 214983069935540146)) (.seq (.w4 228212565639370854 162347511229124102 206677934541836642 439879970111823494) (.w4 35396425399305335 104500787151573458 152216331918184774 220329488007499638)))) (.seq (.seq (.seq (.w4 220049769835206618 206677934537382010 330108169364115958 40229161363640762) (.w4 77060988561854949 157696371133056402 240028592067784226 320531208280543702)) (.seq (.w4 13160181522829530 51863725449220394 206820463108228230 159671587747336694) (.w4 160092893917414434 330108169348518386 213158262872543498 161218407275997251))) (.seq (.seq (.w4 103665433369054042 77621627684196862 128003934813753574 60734881543819770) (.w4 436642870197424542 72562268098472898 362610140939617854 214983069935538442)) (.seq (.w4 206820467409360998 213158262888666874 161640860310116694 274937501913388786) (.seq (.w4 37229938460140710 162035100935721478 161927776951273298 241718489595838902) (.w4 436638381956608210 72562268098472898 14285097778349630 223567816194463486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 213158262888798422 37229938617818758 139834869103530502 274192248850547774) (.w4 437491332482796838 77617740694229042 218084349769875474 220329350541018610)) (.seq (.w4 162204909608966266 325152134862148066 214704876236900586 331234776958998494) (.w4 162345625788690578 397350466129826246 394147218537514482 338976078476030098))) (.seq (.seq (.w4 151790026349416958 223567816194462114 213158262888798422 206677934537382230) (.w4 330108169364115958 162341828985426394 348796032833884614 10627314756822434)) (.seq (.w4 162212353124012246 206962824169855654 330108169354553662 362615093026951610) (.w4 70874676443547426 14284857263851382 160371534194748490 154602624224238247)))) (.seq (.seq (.seq (.w4 274098471321415390 240032689393701378 67204313613144570 71612185511714) (.w4 398925296606183830 213158262829679650 206677934627820022 38215135396044422)) (.seq (.w4 398960467885888006 104223461076310721 160799141208461782 20478359356083567) (.w4 117458394246481598 414443223908290910 160519538942743005 104642022819572866))) (.seq (.seq (.w4 120976517996941638 128003827370494850 157709414753306766 162211923406826606) (.w4 161360171253567722 220331051486882890 330108169305397370 215687019315796310)) (.seq (.w4 38215135281091058 398969019165774342 20760632851507041 59322485903011198) (.seq (.w4 206825118722632814 224975702194722554 43701092851157039 354764657333962430) (.w4 133774803143303329 158550476735191426 64537130251129246 354740867508142090)))))) (.seq (.seq (.seq (.seq (.w4 206960783986202586 213158262889846998 155313892501949958 77057870242580722) (.w4 213435125009035138 116323878764060855 371199963834028510 64528724691068642)) (.seq (.w4 56365374823792646 223709116183545406 161641002052950234 299605002438252274) (.w4 57493224713422437 20760113183925986 162068360046128366 147150035647793210))) (.seq (.seq (.w4 213433214000236686 371483427557152886 160799398857217962 274936990812147338) (.w4 353812164093094 394559337502942946 73681025378233414 105204466219028946)) (.seq (.w4 223567811931214150 223425700027509054 105241381248897498 158549351385082225) (.seq (.w4 349099419438879198 293930787765027174 159957928975208902 94930324261634058) (.w4 133771616234440026 130256572376099790 134199850345500090 80716258960936498))))) (.seq (.seq (.seq (.w4 103374045353281898 156717921548700542 371483423262185206 126318478048827306) (.w4 223425700021473778 439879759658425990 159948389599709547 122656429951224938)) (.seq (.w4 94650043410876590 9082479443124722 156290022380208338 399768810788421634) (.w4 220477316815717714 274934538436155734 34177449228308970 34415266151338437))) (.seq (.seq (.w4 126318860293702614 223425700021473778 34458924502687366 260294399321514553) (.w4 389500695063105802 413981076642140574 274934538435499994 161356696632763558)) (.seq (.w4 206820561886456842 160372002225723606 77058089299415558 223425699975868290) (.seq (.w4 206677934618515574 308327157688370394 158553131034677753 240459407347980979) (.w4 56648610750858646 33284937835020306 397522985151431598 32080850))))))))
def a17 : List (Nat × Nat) := [(2290,4888590615688573288184935871651913),(859,585356790014880487435517557476722416648208),(2834,9482360627497053790224),(523,42207856958950508445240118312752635915),(2520,39879436336447669681832283478759415819),(747,4795008709034653944024515536346818693017362448),(602,8742352422810669150954382185193488),(242,260766344559930180597127063311619568330252665758672036318508125714140062272543321772674580484),(244,10495524521444294115064252649710734259239425537173478991617474046392815673111567952705064318081666173272690555156026953433099)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 77621176836096977 134197509574168662 128003329165954638 157709414753306766) (.w4 396668930923627466 117871230797812198 84797547367828334 220471999478698474)) (.seq (.w4 206820617721156046 225116439683077882 215687165392529726 161784050174463494) (.w4 160802654547810510 398924677944378430 155878378802884822 240880949542981898))) (.seq (.seq (.w4 219768148829476982 156574310733781102 426518158080979158 73959347816963206) (.w4 324475191047950850 120124194495336914 103656834654085306 139264235188195718)) (.seq (.w4 161920831966616102 346438386637800666 50315892059352002 65384656192341578) (.w4 774642486937378 82568599240722 33707639956898742 396668931228511398)))) (.seq (.seq (.seq (.w4 220471999478698326 223709060489090806 274937188576073946 223425700041532582) (.w4 160798887755978738 84795473124459582 439879914100036102 35396554258809131)) (.seq (.w4 157847167228909298 350378314818290615 213320354301766 40463271333265410) (.w4 278593472564364118 159387462837806094 38215135281354870 161217380663497058))) (.seq (.seq (.w4 206818633624256810 77621176644209842 215685013618495030 161784707346403826) (.w4 68895899165464782 439879287055789054 348543393092510735 137434866824716450)) (.seq (.w4 33435064272487870 160371701787595142 126318400872847094 139827649233231494) (.seq (.w4 84799115029851210 125329192297891222 213435125260683406 157703010873182366) (.w4 161643587458640894 223425700041529074 348643540092000378 12033474051510546)))))) (.seq (.seq (.seq (.seq (.w4 156575165241032778 13731231673909591 216814988185276770 159950734763432622) (.w4 13726623150575314 220043430412357262 213158262890109138 398930484845022726)) (.seq (.w4 8374333755163682 160382520597873006 90148672876253702 220337596940095206) (.w4 128003114416281522 48496157365704758 228212144678180850 223425699958691962))) (.seq (.seq (.w4 88783594735997402 251150242409946645 88736066743373450 41025564420805086) (.w4 56507817414426626 104924696027802562 206959259220512630 330108169273678038)) (.seq (.w4 84806510854476250 136168268079895014 427914684976009138 161779222849720706) (.w4 161643518899198158 15141066510931698 311102492343741454 427914684887667194)))) (.seq (.seq (.seq (.w4 213429881076126082 161643823787350134 156571622028678898 139827649004766242) (.w4 52319481421304270 223707179477575393 345276594620401230 433097685078847538)) (.seq (.w4 270008898196671310 77057256062660482 220331051445989426 115796018532128878) (.w4 359551355414063081 115795962701876441 35408679300571005 160936850695981110))) (.seq (.seq (.w4 404693849813361670 56789584515247042 206960788099368086 161643823787350230) (.w4 161224867012876018 10637771795960134 19773636486432206 160799085519901134)) (.seq (.w4 398924677944378430 133736402836064618 230042032911749418 139268482969833738) (.seq (.w4 219768148829475234 274934538440611950 77058089294177446 213435125009035138) (.w4 26390526796083414 160371448552952314 223425700027509054 38215135281091058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84806510949110278 35255107366781490 74521305760076230 38215135239414410) (.w4 10489862846481442 7529848624316838 206818006339365942 213158262829678894)) (.seq (.w4 396251211373807758 220331356431517026 12918971866617778 12882327184812861) (.w4 77058089556972034 48496157365710722 161640860314441650 274937501913388786))) (.seq (.seq (.w4 19774783347303590 40334302166167099 35400196423622526 308431155805095990) (.w4 141375108825421834 158827034016157414 404268897314316863 35404577473766598)) (.seq (.w4 147255697304782902 389499140265676894 52152338472308546 161075526764658698) (.w4 157699970268605390 103375634817948350 286337440470206606 220331051486089078)))) (.seq (.seq (.seq (.w4 220049769835206618 223567816194463866 161784050174463494 160802654547810510) (.w4 404664877297894434 394144748710724334 56789584511830002 19786323775259798)) (.seq (.w4 160372955708461542 162341859109836538 147671398819893126 254391151407206338) (.w4 160097102984318178 158547264183937962 232855124483576134 274096830938028730))) (.seq (.seq (.w4 220471827550645530 225257215826138870 330108169354553662 215687019315796310) (.w4 64951366828233202 223703971127167010 439879974134028026 254396442863503395)) (.seq (.w4 403569667838115842 9792128222433666 230039743656690094 286334721617760522) (.seq (.w4 139269582478445466 220325674107343354 219768148829345754 206818633458718830) (.w4 126318860286896446 223425700021473778 38215135396044422 160664017172632070)))))) (.seq (.seq (.seq (.seq (.w4 56799604638288234 73302471174068438 241020299757555417 101123057342025334) (.w4 77338997282777538 141515884737796490 158826505784598474 214983065635461238)) (.seq (.w4 228212565639370854 439878200533913094 264524680120935531 399767732660675470) (.w4 133775073673423882 84938388157174246 131951160061398762 77337618534830466))) (.seq (.seq (.w4 101122975761374074 130966010706201842 328000684793729538 394137571819850642) (.w4 214701551856846646 156716087604221918 223709060489090806 126318478034807102)) (.seq (.w4 223425700021473778 38215135396044422 160664017172632070 317681679200881002) (.seq (.w4 241157768877513094 214701594850698122 100987538231203806 220337596940095206) (.w4 128003114430175154 220472239998965814 229903424563818710 214983069935540618))))) (.seq (.seq (.seq (.w4 126318624070113382 158694477324988630 115902271761222998 154610767743361994) (.w4 247494232913546970 223849797984917462 206825892004171270 100985652968882478)) (.seq (.w4 220337596940095206 77620399269025714 228212419608645174 320112341478873210) (.w4 634798682870146 398922998610593590 206677934455329242 162350766871745014))) (.seq (.seq (.w4 120449529729716102 436648011276813885 494812637507366 260023867099295266) (.w4 19220620764326198 56365366233989618 424677224768941618 74533180975547538)) (.seq (.w4 104500761382949330 161356666530369862 396258551221265290 160653825085605218) (.seq (.w4 139827649297320298 161782675669979610 223709069096068262 225397394953148154) (.w4 38250306768672974 139869907163491497 0 0))))))))
def a18 : List (Nat × Nat) := [(85,131654728335590032031351196170695746552770892447586695987748618251),(97,239478555702081080679978662290615527554562544871137306),(2875,10790836169630586031658544555991056),(3084,6021549694788719305944468772059591466863255733),(2554,792320013149394926902784106528),(822,2854839791214801179592149783374503016572149818),(2274,42539717942980044830708367488564592684),(1634,68010305533537600157376675),(271,734173610344259600),(993,2170167845060064428920139625936629560082114287897740951563)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 406099888881995653 43283617597822722 134170405019254918 154612094828873870) (.w4 160102231171993234 48074163810806734 45248491928354830 207242679874691842)) (.seq (.w4 304767174955178206 45814946768165094 161638790147019254 14743418139252710) (.w4 160934342309774125 146862294388117778 231164904629013270 231201459089246654))) (.seq (.seq (.w4 413279266058346089 4721219326904786 161643338514244054 161503215148013542) (.w4 439879725140608062 40603789890062803 161219274853388238 88456189452687786)) (.seq (.w4 147286697274311510 90285802568224354 65374923558559206 134344285692035902) (.w4 144607784317812738 48204052319510258 53421918137943390 215405677346099594)))) (.seq (.seq (.seq (.w4 159669856816928990 275364498891936254 274943007983341026 402300410569754738) (.w4 43289373027927678 207237349808216290 161930873632129158 155588473950374810)) (.seq (.w4 161784076002599382 215264716655104498 439876186088610118 277890201900322275) (.w4 161219150408912914 156430837179683298 274935633806036450 75789458979361278))) (.seq (.seq (.w4 394137121072681402 207383013636255186 45810196381374690 104502526841917958) (.w4 304771779216871914 161641942634272998 38215156775458790 99961115427672526)) (.seq (.w4 131240424541202954 159950795029290114 160089127223886270 13311304500715434) (.seq (.w4 383021848526396926 134197410771569038 77057694126246306 14567337226338518) (.w4 351863413348406 56507834740834606 60875863945719302 406102976964661662)))))) (.seq (.seq (.seq (.seq (.w4 104219299290616314 214842499944485334 219768148829345706 215405677545855098) (.w4 223990041544825194 224274488450291938 161784312167470858 160371534214928710)) (.seq (.w4 161885610304016710 274941582317389078 220329488335439270 224274488448582862) (.w4 161643338517385718 20488167608784870 118998384835232702 150245796627159478))) (.seq (.seq (.w4 155445876810518386 77619248412429186 7535960558079542 10637820095956206) (.w4 213428489287041158 207524270894159622 77057990516611298 215410728419142534)) (.seq (.w4 220472222768896222 215262921402423626 231632145416655342 160100517636542949) (.w4 244532943139055206 161919878420038890 114350564357904822 138138159187689474)))) (.seq (.seq (.seq (.w4 10628031984643114 213440403742070838 215405677537728630 224131285839451906) (.w4 2890012630910158 227647824688521686 161502837190760202 393403533177324606)) (.seq (.w4 57492662258436034 381055277527405050 77337768945984182 154181550023712194) (.w4 322640732877427174 58056187549002042 351845870142098 48344798320984078))) (.seq (.seq (.w4 414554312946418254 213433269651968386 214983018390820982 207383013631531338) (.w4 160370511902611678 304767119224934722 207524373840206054 38215156763922930)) (.seq (.w4 381050364087015863 159951323131347162 154603010806448510 113372342819425462) (.seq (.w4 156293840723184498 161223105971032350 1337682650272258 348263777634954518) (.w4 1900662668984734 492592202720870 61574126521626318 414554312946418254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214983069935540146 43283613302724578 304767119224930438 231588491720595210) (.w4 160377212156184682 161784582800347634 290448157827340614 151786616027288065)) (.seq (.w4 103130319000637882 415669711645779489 162034516619237606 245097482176103282) (.w4 104924696298987142 336867571655709178 267617108059689450 133351293634028214))) (.seq (.seq (.w4 77617100675548714 77057681147367142 10637644205337642 162353378274251138) (.w4 155446868731042230 220471780441790386 224130779040782666 207524270894153862)) (.seq (.w4 227647824680129010 155590187527639534 155033674691490006 155590032892044138) (.w4 239042634731791211 394559436261885274 155064363428949510 410608917278818997)))) (.seq (.seq (.seq (.w4 380484347730893451 56787587289383610 239043266436204102 318986420160893394) (.w4 438474008159387650 223990041550597582 426228261639624930 10626807807414778)) (.seq (.w4 157708319405312994 155587606366458166 161784076002599382 160376937283918150) (.w4 220466441742653558 151088898849943379 61995342660574854 422287551845831110))) (.seq (.seq (.w4 138138159512359326 157708319405313766 36943842099663158 304771925354027126) (.w4 207524373840206054 38215156763922930 8270640430518598 160651853696674569)) (.seq (.w4 394147987063768646 213430275901690362 304767175123605254 215262921402685670) (.seq (.w4 38215156775457270 161357843389026766 159254116005413098 205692651788377818) (.w4 49903970556516146 161078940948170070 21053210320114150 44970401420739642)))))) (.seq (.seq (.seq (.seq (.w4 52999495237447530 8243698101191954 213433149247787482 223990037257197534) (.w4 224274488450286798 161784312167470858 160371534214928710 160655397336811627)) (.seq (.w4 416236007478984786 345863771397107490 10627993215111522 161643338514244054) (.w4 227647824529397734 392026625402409422 38215156768641410 346015816809027706))) (.seq (.seq (.w4 45669793907147138 10630492886074574 97184133058495982 229057256852494298) (.w4 346040612369142254 25556445027441289 21053210428245018 304767175123474354)) (.seq (.w4 215262921402685670 155449450215707126 392026625399006826 38215156768641410) (.w4 17955627646163066 36944370252720702 56798131433832466 424546662077498950)))) (.seq (.seq (.seq (.w4 392026625399006826 220329350541018606 224131285839452282 207524270894153862) (.w4 227647824680129010 424574712146760174 154600214719310485 274942394046550470)) (.seq (.w4 372895728725594630 137583434175416222 160656784571437466 214983237593018510) (.w4 207383675068946402 215410728284526818 12597704079513722 80716035550674954))) (.seq (.seq (.w4 97463070889675950 346006093753683694 24712080052133182 424546674609684494) (.w4 304767175107877086 215262921402685670 38215156775457270 44938482672144846)) (.seq (.w4 263356398443234786 45529950047110170 424546674609684494 4716026770953986) (.seq (.w4 161643338514244054 161503215148013542 161333303019242558 151227381443668674) (.w4 141375104501747910 363807404132494 414547226248024450 34450370))))))))
def a19 : List (Nat × Nat) := [(2885,4178490849277291930412787093987339),(53,5531254540101829409502428733672204297772048400),(2440,871548174630758699306901315615),(2266,5754180301056002468365566306786895514946338827),(1101,222853086197397186126526275595),(1698,1538901157230821070863929209096499201688305675),(538,797226754846621712),(96,280418924766228061446637954458273290903563),(2458,15643573148116043759632),(319,6774834872164882561850949052391438),(3016,6014350215942657925136),(262,6681702730005886976632585757115282893002874424665453756400182692883456016)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61856018099671545 220337493936899794 229057243916998778 224131019508881158) (.w4 38215156775457270 140812797781051498 229057243916339314 75795373150900146)) (.seq (.w4 161503215392723418 50467108104537150 385133086148628866 161918491424261678) (.w4 414554312948122970 207236430549298758 224274488450291934 160376937283917578))) (.seq (.seq (.w4 77058089319864602 160794893433642486 38215156775464738 161926995461183771) (.w4 393292790313849350 227790353174572550 215262921402423274 138137940222744798)) (.seq (.w4 158689753792188338 227655843333343338 15740838279582190 103655683758164833) (.w4 214983018390820786 226101971410782511 60877354083488250 157709006542931670)))) (.seq (.seq (.seq (.w4 82685643202437370 158689753792188338 161784312167471226 75788303713376582) (.w4 15740838639374810 162071903061745689 359096346696815110 158833841414416338)) (.seq (.w4 224131440478197878 269866485547601750 48202600567090694 45529950047116934) (.w4 157708396687982606 82685643202437370 220467588743893466 4715184941766878))) (.seq (.seq (.w4 207524270894154958 227649456717763062 439876186087559662 162208470253349415) (.w4 45810870872252974 274941238737834490 493970691392766 157709006895777118)) (.seq (.w4 134197101741809914 82685625975638734 223990037262179830 224274488450286798) (.seq (.w4 161784312167470858 160371534214928710 15705185870219370 272683785673486550) (.w4 378656512749667054 101122348675830274 359938503805185238 214842499841860318)))))) (.seq (.seq (.seq (.seq (.w4 207242679874164702 207524270894153862 424539540694569422 161919878718226878) (.w4 215262921421427190 158119734550270446 77056745166637943 139975825427989242)) (.seq (.w4 158128380116144646 304771925353633910 207524373840206054 38215156763922930) (.w4 321554918233276862 394559900245629445 216008982470390 421580527343173714))) (.seq (.seq (.w4 321523182415709438 213153439582848638 223990037257460042 224274488450286798) (.w4 161784312167470858 160371534214928710 75835745786333290 394562361162018261)) (.seq (.w4 45681669445191006 43283613302855426 224131294623367302 281831693138961331) (.w4 412853437269739550 4716026755493106 412895446406737446 162063682596054469)))) (.seq (.seq (.seq (.w4 73961641346407250 208369417243658302 77620794433547734 77057681272278962) (.w4 10627783122425910 227790353174565250 43283763634182502 224137135539683774)) (.seq (.w4 321525347064553094 161784076002599382 161502837190760774 75791383205708862) (.w4 160383323899505190 142365823584678102 137574440721256526 246084444195195514))) (.seq (.seq (.w4 74241282319916750 158829241586356666 161217471079190142 207389043759326758) (.w4 48343342284211406 220471849322354610 14574643103078730 412865463076061194)) (.seq (.w4 224137135584778462 321525347064545414 379641687807955462 304771925544079834) (.seq (.w4 207524373840206054 38215156763922930 134195654099536230 130582628878978994) (.w4 160652253411616801 162208921313808682 141381366351604554 228916506369920742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 415668650750711558 37229844077156578 224274488745338470 75791383205713674) (.w4 160383323899505190 227790353169984426 354070699639198 48061858723333466)) (.seq (.w4 161784578689412046 215262921402423622 8141013908394478 159249418132065429) (.w4 215123811580717898 161217470891098558 207389043759326758 48343342284211406))) (.seq (.seq (.w4 220471849322354610 14574643103078730 412865463076061194 224137135584778462) (.w4 321525347064545414 379641687807955462 304771925544079834 207524373840206054)) (.seq (.w4 38215156763922930 439875266886962346 162203501119834559 77057256027260982) (.w4 343615463494975718 404831829977538110 48202604794413110 412865463397451102)))) (.seq (.seq (.seq (.w4 415677984032359458 213430714060313094 227790353169717214 223990041544824810) (.w4 304767174955178210 215262921402685670 38215156775457270 379652330757099982)) (.seq (.w4 154608545943630038 37229131007600626 77621679196931990 77057681276866278) (.w4 14567857056449922 45816411523848246 53418267371569162 56518696713126190))) (.seq (.seq (.w4 75799165921341290 424539540638607910 224274488486199430 207523751112415458) (.w4 215405673187971574 38215156763924810 439881748126044622 90848688139702735)) (.seq (.w4 267620045944457742 155729657976529794 397803863277764610 394144636900412594) (.seq (.w4 3308407250421162 224131294622320798 161782645688832454 228921140808982294) (.w4 227509144493693254 214983026973938030 160377096251840482 84661989605708214)))))) (.seq (.seq (.seq (.seq (.w4 155448651254270370 424817346836803798 30896764221719530 237358492282327366) (.w4 140955421784347074 343756218334650406 161506925972492150 309138773145357846)) (.seq (.w4 220049567972003466 151790228211177594 156574770214936198 403256926888726850) (.w4 224129336098226270 158547667822778590 227507087252066774 227649873533541522))) (.seq (.seq (.w4 206677930325383526 160377096316850674 141374902560297178 292809246424412374) (.w4 140258150911519434 61999749218116054 161786287821101286 228775734644383486)) (.seq (.w4 213434734212616686 159530837370935414 141374902560297178 335452705387155930) (.w4 60035145505903070 634020981047570 160090617486442506 280567426642684866)))) (.seq (.seq (.seq (.w4 343758142504374722 126879774552559286 215684197659512642 160801125433939942) (.w4 220471982298570790 151790228210258382 147145139441311366 132514834940145878)) (.seq (.w4 156714068914937870 289578233676241102 160377074686824166 427917265310293638) (.w4 161503086340805110 220471999478705030 94228389392199555 326163877616458487))) (.seq (.seq (.w4 10909352547258782 82268666333441034 161357804821877210 72974756483242742) (.w4 74275047671594 56507817617195018 394142300546209778 371488770454393330)) (.seq (.w4 223427070131771606 214842499896123406 220049769835206570 159390074057201786) (.seq (.w4 161922575718620806 439888078774411302 267615961357655831 153483845340301230) (.w4 304768343516710910 61152807744777154 61192463006772742 0))))))))
def a20 : List (Nat × Nat) := [(2961,2596388618048149602230483246235659),(587,11115349784525988985620849539285038),(2284,38387342812888849872838667),(1139,89620802043920),(2057,49328501632254014094260915622608193781155987177488),(3040,2423056457232678928),(1725,9736183075422875063491637753929824),(1989,23112425693774521710164533978271073571871880888336),(434,15101877069836106617200711183939895853184546638025146442108099437374078980)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74526833056089801 321941937533423158 215264935695032062 77062611920559894) (.w4 280037285949812610 227647820570759669 398827027567155174 45674222264855185)) (.seq (.w4 227647824688521686 161502837190760202 115337843471656102 282965100731896238) (.w4 383449262196330950 56506112354354734 394144636997276134 224131294308544042))) (.seq (.seq (.w4 207518738734974362 279157741073403446 330104707612875078 209492645732489182) (.w4 280009924008939906 280044587439821186 207381617767027185 158690255350634234)) (.seq (.w4 326170264111094234 82268666333439646 254807496949043674 33004910318127262) (.w4 351845987586538 56507817617201910 161649033632878086 223709103455807806)))) (.seq (.seq (.seq (.w4 161923409096677106 274939520609884486 52571883810656758 214842500006479338) (.w4 220049769835206570 122940511977150586 157709414621974246 439879884276438846)) (.seq (.w4 54256472919416599 223712311805291458 156296674229328078 405394689691947418) (.w4 160089277637918798 279856506332582186 345864102115482702 225543853429169798))) (.seq (.seq (.w4 207524266524214738 215264935699616246 210197874917708270 154465906935011170) (.w4 100985541146513870 427914684963948786 210653790312010114 10356586030367049)) (.seq (.w4 154605016630624334 132652863368800182 209492645788198502 157709414621974246) (.seq (.w4 43000085334790662 207524270894165062 69735810080117234 224136478314397706) (.w4 254987460489187830 267731325118001377 158552495384765178 43001872043809574)))))) (.seq (.seq (.seq (.seq (.w4 1765551742591446 56506112368379126 99966312137173954 2890021325705030) (.w4 76073554045112582 100985708657447354 157709414621974450 50467826529669554)) (.seq (.w4 56506112323824710 304773346991614914 207524373840206054 160484093546664434) (.w4 63547883045587854 155589491858157230 160655423106648858 214699718047629394))) (.seq (.seq (.w4 427914684933019614 224274488817291650 56506112372184842 45675630929456066) (.w4 33577248134762998 160522399433300734 420457994697640846 154464296532647494)) (.seq (.w4 77056233837367758 60453140159344514 56224628761757050 398781213410660706) (.w4 304768755463160166 241580831725132006 394137069158989858 158547096532359394)))) (.seq (.seq (.seq (.w4 161923065459540003 209073001458632346 55390357261976026 440302118094314862) (.w4 141372321177217990 209351826837932174 156717620853412274 207524270894154950)) (.seq (.w4 50032561561732342 49330214098241470 224136478314659858 161779136728602362) (.w4 280005013463177542 55427556030222834 10912041145668069 224274488595251494))) (.seq (.seq (.w4 161643338517385718 160616696576153574 279443111585588606 427075379652797178) (.w4 388658267280576926 131666648650420634 224274488582934482 77621292622223114)) (.seq (.w4 128284606623452726 158119317680627454 49614828844035014 210621431703995790) (.seq (.w4 69741994783081670 224136478314397706 121955349621314038 296749742393725110) (.w4 427914684952808694 55385125934666114 398788218243448866 420458186861285838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160655023710867930 116750802642862162 141374537381382746 304771843942844558) (.w4 207524373840206054 161363310933119474 280002187328816678 112522251647429702)) (.seq (.w4 319834431434330562 156292530619882134 360081702599725130 121953919502450766) (.w4 55385061573595318 45670854718195074 12597532306117006 304768755463161078))) (.seq (.seq (.w4 43002142636846018 228914457730553610 229197569139743046 84659915200469094) (.w4 147145392852502946 398784486164203662 280003660652679602 25548751553802454)) (.seq (.w4 156293741894239362 142364540228411310 347554390886784610 159956717831391390) (.w4 41025272209936682 133781640762298858 242842546895133274 56792165845899318)))) (.seq (.seq (.seq (.w4 132508200220558918 161649033688062294 206679828807750134 162343340815620302) (.w4 220471840566091542 108300080904999374 157709414621974246 109959709098454086)) (.seq (.w4 161078966850751582 159956717567157910 133781640792838442 215123807358754402) (.w4 161362112560173406 223425699946633974 134199502456819338 160375296763305606))) (.seq (.seq (.w4 249184250941444059 36385547890133282 156434612458030110 160054884587475446) (.w4 162345282123405914 78182838128018502 161357499650869406 351863167454782)) (.seq (.w4 56791573221546742 132508200220558918 161649033688062294 206679828807750134) (.seq (.w4 160377096197576910 427914684963952378 439883565063410050 102250318713225491) (.w4 1339606885010474 154600640106664386 160096982885011938 440305403528417754)))))) (.seq (.seq (.seq (.seq (.w4 214983069929112578 209351908187641826 224274488591847774 77619544570533642) (.w4 128284606593437238 12597703869013758 45671047991199098 159390065685103494)) (.seq (.w4 254947499947657150 394137060568794510 1201081354623202 161638317637179234) (.w4 9647465212614630 337665388786166854 104221051636613202 161784587178681086))) (.seq (.seq (.w4 215262921402685766 161927433361728895 160802195121843302 224274488646113238) (.w4 159256500467472138 254947499947659698 210613687977837966 215262921249460662)) (.seq (.w4 56506112377039942 227647824688393154 31741227996872978 153479074024818623) (.w4 155454861758237542 50455358240786366 214983069878918222 161638317749375326)))) (.seq (.seq (.seq (.w4 128003114430175206 44696322489523966 224136478314397706 206954771043783158) (.w4 268881744154500175 160800747476292070 345863509391377418 254950914450075178)) (.seq (.w4 114353661155544142 128004660594149550 227647670120813046 280002006948059466) (.w4 398784485958422990 25123460982939415 161359157648888282 297879262993386718))) (.seq (.seq (.w4 154184208665218198 405677324310352326 53280519078486414 214983237385265202) (.w4 209492645737469922 162201508000241470 207524270894161686 145877896541704690)) (.seq (.w4 157704874888988830 56506112358689862 227647824688393154 20900510502065914) (.seq (.w4 161216891034206518 398784567515745594 224274488706667010 33009510322345738) (.w4 224136478314397706 289995910717575670 20900618710189547 638908039478))))))))
def a21 : List (Nat × Nat) := [(2833,734165911212867600),(2724,826996540530074416202868408336),(1470,89619862167568),(385,38085074478016640739516446),(3128,703179262159769373372141772811),(8,631425892009959849035298988048),(273,8722347302708172705766300241616912),(2399,3702270824371111136160848380379079671437410320),(1989,1139500325586944016),(2060,9371851302589415899152),(378,497709628014896613706674069520),(148,6369137167024671952956150396608523)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156188193032569425 154600627266199173 160096999757521574 427914684963952762) (.w4 280002183404130690 207524270894160202 352228320940530 161784582966937158)) (.seq (.w4 439883869827438918 25123460982939007 160656612521476670 265644670256750086) (.w4 160371993771446758 145877896601997826 157704874888988830 56506112342830150))) (.seq (.seq (.w4 160798896404114370 207524270894162682 227647824680129010 160656458126626867) (.w4 420464145088844282 345867301855768426 141375714346471474 156716006193039502)) (.seq (.w4 162212125166732486 207524270894161686 353207573484018 161784582966937158) (.w4 145918441025247558 315191911298440773 219768312160260586 43000085213678390)))) (.seq (.seq (.seq (.w4 162206524632532390 280001684823544278 56506112353701810 227647824688393154) (.w4 427914684967622394 156755227807256962 337739682049757669 159671621954116377)) (.seq (.w4 52433104858587202 68750595967750538 160656625651099006 289994046601232598) (.w4 354019163440526 394144636997273158 50883441984735390 161781649330472134))) (.seq (.seq (.w4 215264935809061362 138137940264817102 157709414621974450 279196537513389126) (.w4 102250533524284593 155451116651092670 286335262983097179 160520522281981782)) (.seq (.w4 338974231767756002 10910275752366562 73965154520473074 162345634213603686) (.seq (.w4 155447066551722062 219768148829476982 100985541103130734 162206344491894926) (.w4 126318400872849174 71284545329241734 354070699640618 72419651946054)))))) (.seq (.seq (.seq (.seq (.w4 206961303844095550 218076644551625602 215687019315796310 279157736820249074) (.w4 439881748292243842 364585323621424043 162071198802321926 209353574641119262)) (.seq (.w4 274934727423629054 72419637666982 56646854157338174 209489407196991646) (.w4 25978910849044774 10345289921008034 162344328822198726 161219687086365770))) (.seq (.seq (.w4 33010545408676182 223714265849331722 114357754277205754 228212492539201694) (.w4 161643587621556726 398786401467963122 213155445332191550 128567772672274646)) (.seq (.w4 30333810121838782 341933494166159810 160089977545360398 75369879370016126) (.w4 77057870363165410 126316790037557122 41026947405520518 218076644551625906)))) (.seq (.seq (.seq (.w4 215687019315796310 220470088211960306 249180630278672870 394137060568794026) (.w4 161507604646664406 280002183231250174 323592700956453958 140953493148078406)) (.seq (.w4 151092231713531634 77058089374125934 126316790037557122 70955314650758) (.w4 206961303844095550 218076644551626910 215687019315796310 160799308883628418))) (.seq (.seq (.w4 66503404736027562 279157736820249074 73965144724582614 35536802223958374) (.w4 161928313829524910 160797345862322018 209353407132015530 371485145502395462)) (.seq (.w4 161781597810137002 274936990812149966 33004656858834086 223714265849331722) (.seq (.w4 56266126979437038 374863652551992165 246644009572958282 154460568212407422) (.w4 207101603073823182 41026947164480678 56506112333513194 103659476131457986))))))) (.seq (.seq (.seq (.seq (.seq (.w4 228212492539201694 161643587621556726 220477445445326578 280002183065702754) (.w4 279157736973730366 56229529326524330 322786314030395606 151091553067930010)) (.seq (.w4 25122816496177006 427914684963950914 160374411891124542 23020653447941638) (.w4 228212492539201694 161643587621556726 220477445445326578 160660190377349474))) (.seq (.seq (.w4 56506112372180542 279157736836115394 439883564843079418 246653097864233615) (.w4 118857557349697590 279441904700166494 160795091109220214 35403825741103758)) (.seq (.w4 220329316223750614 209353407136731430 371486674620453378 41026947128825770) (.w4 394137060568793578 77619888264124630 161784707357019702 206677934620612814)))) (.seq (.seq (.seq (.w4 398784486025662958 161889686227982458 82271050000042842 280002183182096350) (.w4 394137060568794922 77619888264124630 161784707357019702 206677934620612814)) (.seq (.w4 398784486025662958 439881408768710778 156289060668351575 268325812076482826) (.w4 159675697933128094 328693179446658842 122235450378618518 427914684963949538))) (.seq (.seq (.w4 280002183404130690 126315939720403194 206677934627820022 56506112370607914) (.w4 94230064411651010 274935577812341226 327289936189269158 279157736973734358)) (.seq (.w4 16966264373090218 35818006468963946 281268687536198086 134197909023031870) (.seq (.w4 398784486164203662 213158262941094402 161781597721008470 498888519260366) (.w4 352369866114634 206961303844095558 160376756895025782 279157736935202438)))))) (.seq (.seq (.seq (.seq (.w4 281267098370605547 280037157151643606 214701650789868305 323349277127055326) (.w4 242987424876266202 133775937192399290 161928120732817922 327289936186515222)) (.seq (.w4 64534527325047414 132508200072314890 161649033688062294 225116487026938358) (.w4 161503086340806870 97324068575846142 427914684933015734 214701595125027202))) (.seq (.seq (.w4 206959370946680934 218075098410167367 400190739809635198 161923434746293950) (.w4 292674286595674626 220468357272640246 213158262881201222 161781597721008470)) (.seq (.w4 330108169243793614 439879914170290670 162208319929494639 161789912880457434) (.w4 330108169243793614 66088264992788942 37800696662400674 161219541374141014)))) (.seq (.seq (.seq (.w4 293233912268132826 162203514006215834 214983065690647834 155315988386748154) (.w4 56647593028299070 33004416341051182 48061858777597978 48202600549778938)) (.seq (.w4 157701069636971518 274935577768038070 215262917122532518 318176690174467695) (.w4 162062930945053137 420877741846627034 61019410126675686 273667656167920090))) (.seq (.seq (.w4 147285524883116550 134338045138372782 156582625735937390 213158262890109178) (.w4 94230566865145350 103376579619659398 48343342342671530 77066833869483006)) (.seq (.w4 215262917059095662 439172485762686575 34692102396783714 161219678508877726) (.seq (.w4 300971227133841922 281273502241465254 214701595008897442 398786122340964318) (.w4 126315939709135166 274124318632776182 0 0))))))))
def a22 : List (Nat × Nat) := [(1109,94905288935630121780764683),(2399,1094396425088015480460717539344),(1989,653413263074594197449668350732332594127007),(2244,15791408335325920338083),(2833,89619862208528),(2843,1337041740912323856064523370512),(859,79761144218585584738309096241562722320),(2260,1257824158270012723530871349421),(1947,321803299423852789963882924398595632040253479948197904)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160380442081959557 427917146224266106 161501007756855438 120968811623847910) (.w4 101122245592948862 48343342342671226 77066833869483006 161786133200710766)) (.seq (.w4 215262917122532518 277722462855041486 413984272098205626 275357815871972082) (.w4 124767681230348562 215405454199295146 87329383251248834 45670683253739974))) (.seq (.seq (.w4 304779200877757642 161503215148013798 161643312857683722 127767879124193634) (.w4 150523156967924573 116463117175693554 52857804220965107 45529417191589954)) (.seq (.w4 296749943142582062 147143777964989618 127721622290893314 116465165816105394) (.w4 45670683253739974 304779200877757642 161503215148013798 161643312857683722)))) (.seq (.seq (.seq (.w4 359206311813000302 296756996711061202 44826279532368390 345868702117206138) (.w4 223990286377095522 207524270894154954 161503215148009154 398784614669162226)) (.seq (.w4 296793602862289394 302238641832928637 224274488817287246 114355542429995510) (.w4 157703010873182366 206677930336917482 102782775797160058 421584053511457682))) (.seq (.seq (.w4 214983070011829962 156581010726258074 77619888283390454 215403538641784374) (.w4 161643312685979978 162307109804513402 117589781591040758 394562361162008018)) (.seq (.w4 296745009274619282 160375309397460606 223988491190736642 224274488817288394) (.seq (.w4 206677930336784886 296792391459346186 332775949499435017 55804593896894202) (.w4 73854249774024054 58066568612087393 372885588226408462 206961200549005014)))))) (.seq (.seq (.seq (.seq (.w4 161784578676299638 52887061349734726 122521610855058241 116461622674002182) (.w4 75254310832730 160802195124727142 52850536938285694 105769172503561650)) (.seq (.w4 45678615999357074 227647824688514250 207240880409355878 400191981101586162) (.w4 220471836271122354 156582625777881550 77900726691934422 314347245611589566))) (.seq (.seq (.w4 408917658028543214 160802194854058070 151234111552432378 213153439705271230) (.w4 206961204892997590 160373978273616262 398780989993455982 304771809506690322)) (.seq (.w4 161503215148013798 105812830984673010 77058454386319093 127730375361637142) (.w4 27515546973308718 157708396687982606 220470139629152506 400191865088841590)))) (.seq (.seq (.seq (.w4 223994564145385838 156581010719966410 161789912805082818 439881327164463430) (.w4 359232445511534683 130820415677607174 44413666399035526 4868369071931394)) (.seq (.w4 206959370947074166 227789949388658750 45681484801317086 227647824688521686) (.w4 439881352976339438 121811008757471295 77057505176264438 157004881146883970))) (.seq (.seq (.w4 122270471352297338 48213578435855605 157700348241711558 218359120280489362) (.w4 75229137584328886 400190275957098178 207240742788599074 45681484801317086)) (.seq (.w4 224274488591722086 206677930336784886 293372243451287306 105766007112667642) (.seq (.w4 214983065627857390 130265603345722438 100989221812510342 400193617585050094) (.w4 161927433363163227 214983065489835654 161643312685984838 118013289967093850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 50184955588321698 161920750243480926 304768824231534738 224266504144226006) (.w4 162347640078145758 105769151305164390 161643338497857282 155316031286610010)) (.seq (.w4 160376928743397494 114748451340758086 162344612282437026 69315315604591078) (.w4 57644042475868546 207242679874684242 223990286377092750 162212125138683082))) (.seq (.seq (.w4 224274488448592782 161503215148013322 206683556904636886 89548147607146850) (.w4 77056525876142274 87329086846209582 394562365496823030 244532736933702570)) (.seq (.w4 128422960313084018 160377096245937858 227785426834887022 398780989870905322) (.w4 2897090883683602 161784076002599382 400191950993955142 439879798198183526)))) (.seq (.seq (.seq (.w4 80581216565766259 132931511197469186 275357815972637706 114071541921030418) (.w4 57496124023441550 93242148711237234 160093709891339614 360078215090613198)) (.seq (.w4 128422960313080614 160377096252364722 207240742836049658 223990286377092750) (.w4 398780306805032138 304767119445660162 227647824672921830 345874590522348014))) (.seq (.seq (.w4 345910986071414514 61577558449132037 364303930289751774 206677930336784886) (.w4 144618916138298438 77337601697197954 137438612147212006 400193776403418762)) (.seq (.w4 223425699946630838 161506341989583478 160381485654284262 397091812568838358) (.seq (.w4 160517382821839342 155588533950284410 219482911554342274 161224845420594134) (.w4 23152070631949086 143064233287289230 351863345843614 77337635819945998)))))) (.seq (.seq (.seq (.seq (.w4 135039095443096930 301119948941758198 215684979199512962 160658348031541838) (.w4 212024881152994414 153477841120073626 61014642819928578 229766119606522330)) (.seq (.w4 158685561973317722 160380442082740854 215262917122527734 360605487797441010) (.w4 134195564093837470 218081424849702454 61014642588069762 151372061532557786))) (.seq (.seq (.w4 228212419776944250 223425699946630838 161506341989583478 160381485654284262) (.w4 161884154310103454 61715242071958690 398784567396209158 215262917122527734)) (.seq (.w4 404656321652658674 636920252010822 396258765867913690 77056942811451778) (.seq (.w4 133775090942937254 409199197484551818 213158262699659770 132516515449082326) (.w4 94230566865145350 215262917221883526 28082023381406194 118012634133598435))))) (.seq (.seq (.seq (.w4 347660383158339874 12315052458967522 407225694230216718 162200034819775050) (.w4 237358591039050182 43701092645806206 220337597234612366 211323654658791546)) (.seq (.w4 223567811907752290 160658348031541838 94230713114766446 118013291128095518) (.w4 274934727331483874 161503086298997926 160381485654284262 73545376298545366))) (.seq (.seq (.w4 155590192042938878 35828409135868274 377251675945112066 213433286889898058) (.w4 371477234214312058 398791886143952810 97746285281085686 160379557188798630)) (.seq (.w4 274937501913386502 23151860289447078 354019166846990 236795637037729114) (.seq (.w4 364303921578185198 66078575450501334 37800361655207934 377537402961603978) (.w4 72974730667033082 56685977005262346 0 0))))))))
def a23 : List (Nat × Nat) := [(528,393621853774569727919670618201302973431308981909979147),(524,3236820670694837522423705923643696047336121682172266012744),(2843,869289846778232848),(2096,735046470457188242856819984897833505472540),(2588,869284347944476688),(1968,631425893485875042260398243856),(199,869284347944755216),(1080,8855306439728529661968),(838,4888610422729275776364613838594207),(1682,8043649700485309390864),(402,1366938728251953613591928062675085371732080891994705321821084524667300978684458382969337143378375165803771568922162233355)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 492592053028425 134335408001321110 236795636949134334 158826909315961306) (.w4 154466117392470242 156582625781946106 371483423442145750 126316790037551018)) (.seq (.w4 330108169364115958 364303921578185198 155589005443957534 91696759641145974) (.w4 34553147392198242 58059134138388614 149958626453684882 502333046722530))) (.seq (.seq (.w4 48345687407398306 396250498136215294 154466117388149102 371477234222436706) (.w4 28080983872575402 162201752883499446 138987162694655682 274933559123709622)) (.seq (.w4 223425699978355878 364303921578185198 398791886143951074 292668175068469635) (.w4 77057681272277150 229767008791240602 228212419610873710 223425699946630838)))) (.seq (.seq (.seq (.w4 152071475554617974 215262917221883526 151411777357812210 273668996443345369) (.w4 77627404360683146 218075089820389094 160664012952776578 213158262881201262)) (.seq (.w4 223425699946633558 161506341989583478 160381485654284262 439879639242707170) (.w4 160795091131468407 161921355980287230 274934538376909006 161503086455755254))) (.seq (.seq (.w4 160662960630994918 297566448717868142 237186935179249954 322784695997239706) (.w4 93383161226135694 371481396096998362 130256318802499498 396247873786151570)) (.seq (.w4 400191972341780798 405258539219750766 161640860386398682 274935496162350834) (.seq (.w4 125791077477590182 162211777528664549 2613494300219274 20759533320738802) (.w4 25133811659778366 274934538512437722 161502575197758630 400191972467743046)))))) (.seq (.seq (.seq (.seq (.w4 36111821208593367 267898729120472562 134336292813874042 322786315289299378) (.w4 161923091117314314 155304451931188478 228218050257955910 132510927522441534)) (.seq (.w4 160374222991200730 161647079477939830 48343342304007922 227647816036592638) (.w4 377251336639775379 132508200094472794 212595797361930454 48343342305453006))) (.seq (.seq (.w4 125785601244201898 119136644116582537 149573634230657914 153337812290054625) (.w4 155585334330072270 10207305834497950 160093456557089742 161922683119021310)) (.seq (.w4 400191972523710386 21044298421705046 274934538512437722 160376675290916006) (.w4 1912126081149246 352850935742478 161501080767628634 153474937723230534)))) (.seq (.seq (.seq (.w4 161183447575632270 63695535526973594 125753792740263622 161367700332157326) (.w4 225257215830469742 297594326250887154 161647079477939718 64669629815396082)) (.seq (.w4 157708448227590158 114599338732360174 250445815950544634 161219236136815930) (.w4 123642777835739102 161647079477939830 145635063335687922 160089685680661453))) (.seq (.seq (.w4 91553977542316538 122797309114653658 250587060245170342 400191972689776934) (.w4 132510850360480114 274934538512437722 161640778654229670 48343342342674162)) (.seq (.w4 396247869491053482 125755893105496450 25974421507903530 204286694327259642) (.seq (.w4 203020026927322790 202175576226469506 200627420903708258 199079265580815930) (.w4 198375706986878482 201478017712461710 162212215614017358 154180583747948998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 197531101667724914 196827388455360682 220477312369235634 202879796248385150) (.w4 223567618638288758 206820321361860950 196264425642858018 195138491349013954)) (.seq (.w4 194012557081384354 398791009840600454 192886627108853726 192182909601256802) (.w4 191056979628856654 189931041066259758 189368073932182802 222019162662574298))) (.seq (.seq (.w4 130256318778775294 132509214006777450 33004416341051182 157708448227459082) (.w4 145594033384264150 297594326500184554 161647079477939718 160377315240908530)) (.seq (.w4 25974421408293326 160097154674135546 161367700270549522 215686705978485870) (.w4 160374222991200730 161647079477939830 48343342342674162 396247869491053482)))) (.seq (.seq (.seq (.w4 125755893105496450 273814624523620394 161925723839336902 126178814219194490) (.w4 129832684574936806 23154085174251102 157145618638515270 160796624356190526)) (.seq (.w4 330108169273680138 206677934534889934 33004416341051182 157708448227459082) (.w4 145596769468879342 25967928861819539 160091742967108090 159248881453306370))) (.seq (.seq (.w4 33006778708198034 130264637998170122 400191972689777026 160799162681862462) (.w4 330108169273680138 227647816082199026 25122879817093582 117031929763270994)) (.seq (.w4 347556139050143694 154605012486922022 51728270557521606 215123803072172210) (.seq (.w4 134196500202983094 71951477571842 234822013443845154 157138119623902734) (.w4 336574719162123670 427914684933021170 161356632078090550 126320977657015406)))))) (.seq (.seq (.seq (.seq (.w4 43703884557000326 393293026678876478 161643587626012278 206820561899034354) (.w4 439887189856424430 151094542294880647 51162962763518394 234822013443838466)) (.seq (.w4 33284435370247694 36099498874316126 400191972462233522 21045122977960306) (.w4 274934538512437722 393292244945675430 206677934620612950 371482912176543866))) (.seq (.seq (.w4 398786178194805230 427914684963949366 161885412735520374 160656793048133142) (.w4 398787990708099674 160796624356190526 330108169273680138 114362268208533222)) (.seq (.w4 130259200643893406 161502575197755378 119141012171594054 439879914034368998) (.w4 151094542294883763 213158263051719098 350476142405426822 398786397176922850)))) (.seq (.seq (.seq (.w4 225257215990632938 160627356473829694 155586060159749962 77058089541898730) (.w4 138983116762197890 228209812726687466 206820561899034610 274934538512437722)) (.seq (.w4 160376675290916006 140997203092247022 286190797257516217 284364474090590690) (.w4 220051951740194734 21047128976986602 141382977041279294 148834741204879502))) (.seq (.seq (.w4 223573502864985966 128003114473035510 228212419526858806 297594326268188794) (.w4 159532250360778246 132506460708080954 227647816197152390 140997203011506638)) (.seq (.w4 160656561122124869 216247353608051674 350510956160423946 400191972366028998) (.seq (.w4 297594326250885490 160380442082741766 126043479742025446 10350860565153950) (.w4 130264548008071622 151121811092347222 0 0))))))))
def a24 : List (Nat × Nat) := [(2843,106113812004880),(2114,77076695778325107613917343),(2879,348489357661119282340598688686397991944268),(1062,42540468468892801272347346415052415135),(925,9408825879720658862096),(492,9408771812334598840336),(1900,9408771812335471951888),(1073,23295381016911173256810884898474493797330367676427)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 223568228511191237 227647816235685622 64356828681279402 2604719818606566) (.w4 161923383082163802 151086644000923194 161218428849951174 128003114440132530)) (.seq (.w4 160793222664886326 211322233086091530 228218050257955910 213158262890109178) (.w4 206677934537381874 227647816197152390 377113754874917078 140249827254537442))) (.seq (.seq (.w4 160091262015049214 218077641162427958 396251082273138530 71367368715822) (.w4 254806015158191906 220471990895186426 224975839571808718 21044998418143218)) (.seq (.w4 37096498169981246 130257500090339818 161647079477939850 439881967114589938) (.w4 9361106745597003 160934385557374082 280565081758958446 375849652606800322)))) (.seq (.seq (.seq (.w4 134197685607147050 218075089820257702 219768140237975426 228218050257950842) (.w4 160374411810248690 160093525254409866 161647079477945238 439881967114589938)) (.seq (.w4 367679074320296379 159252149731135086 356283250394599910 60588495928886946) (.w4 492591969666674 123649976045602138 160377092102230402 371477242756273914))) (.seq (.seq (.w4 37096498028943274 130257500090339818 254809416850804362 162209737266630974) (.w4 206677934727175814 399741122297139694 161226885760876834 218077507875836290)) (.seq (.w4 77338335904340674 155586073062876434 155313600337226170 206961204892997590) (.seq (.w4 206820703799023478 215686705978480850 400191972352921094 274934680090513926) (.w4 161502575197758630 439879970041698630 343753666927436695 11618524482309726)))))) (.seq (.seq (.seq (.seq (.w4 23725139689542118 352597518385510 401736635876442126 206818551764167678) (.w4 155449450127104210 37096498028937814 274934680090513926 254811529977341094)) (.seq (.w4 2608352989614594 213153873374161214 160664055847388138 229617031666574230) (.w4 107034684836354646 427923811716237554 220471788970249658 160374411810249046))) (.seq (.seq (.w4 137435004371538242 254809854982033906 161506341989585410 320534532457830726) (.w4 123686492185235946 230186425141496361 270012553179630002 141796702538903426)) (.seq (.w4 122795810205273066 134195555303884974 134338040896884478 123642769132427866) (.w4 151795163128857290 130964009100840770 161640860253098498 330108169279444722)))) (.seq (.seq (.seq (.w4 155449450215707118 162352905707652126 53843987666407030 48202600549779482) (.w4 330106601685593086 161227310742800411 371483324587254594 128853255949195178)) (.seq (.w4 77057870212831218 73959777218146178 400191972352924746 130257500089026266) (.w4 131101684322341234 126316790037549510 330108169348518386 100102290805035502))) (.seq (.seq (.w4 25126544451374922 90147272863715654 93387409046835710 214983065584471694) (.w4 206677934537381874 371477242992595450 134197127283414954 72977200621619342)) (.seq (.w4 161356662360574006 162352862665190510 330108169279442550 206959272169509358) (.seq (.w4 67456540678230310 65234001315954698 225257220191224682 111256331426828722) (.w4 215123807368710518 72693125796827598 85226893943703414 162066959548355038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 220047145656717542 206820562040983046 21052742277338998 134197127387883838) (.w4 110835138312603790 157703010873444526 228212144678180850 72980485920725114)) (.seq (.w4 400191972352919606 130257500089026266 161506341989584566 154465709365729606) (.w4 218121346736263630 76641947947493 108158003423677650 162067599718810486))) (.seq (.seq (.w4 155451387234293718 223572879916728918 142500012133914358 35542720883654950) (.w4 320253036126864814 215688299209099882 77056358489854450 73959777218146178)) (.seq (.w4 400191972352924746 130257500089026266 161506341989584566 154465709365729606) (.w4 142545315402027470 161216036371770401 280846556530810518 160937666730466358)))) (.seq (.seq (.seq (.w4 35540530205232646 154321518875578666 77056358498246006 73959777218146178) (.w4 132516558176322590 206959272264932998 161641208150954278 254817710435538674)) (.seq (.w4 227647816235680342 130257499775113130 12565024944630854 7248266276569098) (.w4 259565720538523286 137716535084253258 154602993703003798 154325161055551782))) (.seq (.seq (.w4 72980485920719858 400191972352919606 130257500089026266 161506341989584566) (.w4 154465709365729606 22698630739988942 25132360141572114 404277850966169462)) (.seq (.w4 40745497957181654 115480029450797058 400191972511125982 213158262699923190) (.seq (.w4 158975007302200390 72552342125486382 40884242514904922 325036753619453062) (.w4 241158434481574354 216525392635955994 51162786651904014 77056856760714226)))))) (.seq (.seq (.seq (.seq (.w4 72977200263802754 372896463083737594 61714520605004210 154465954232468054) (.w4 161367700386027258 223567811853233262 206677934618257726 161506341989584566)) (.seq (.w4 130257499866995014 35572485035426391 65654985751594861 160521342524264958) (.w4 122938686840057378 247489224912341902 161219704556695426 156290013790808542))) (.seq (.seq (.w4 219768153124575154 225115924271536250 74525239698200834 137862443945889418) (.w4 290979698567614978 162341335065235918 398791886144605814 227647816082199026)) (.seq (.w4 372191615067861206 211116986401322 72333751812614 207096032609900730) (.w4 207137272790587654 396669721188052065 157707842961215974 207100112622001018)))) (.seq (.seq (.seq (.w4 213433312494954974 206961204893128670 371483423262054262 60732965839378346) (.w4 35541165881493574 160797474832191994 161359505542808150 330108169527438446)) (.seq (.w4 227647816082199026 399741161149503742 161226898310234402 214981326324182014) (.w4 206820188224296930 130962737988573394 290979698567614978 162341335065235918))) (.seq (.seq (.w4 398791886144605814 206677934727175814 130998287298925038 221862983179149) (.w4 21182102650425606 116041140938148638 77055108526047526 130969292128983930)) (.seq (.w4 220331051604842878 219768148829345754 206959190558447726 206820703573972854) (.seq (.w4 213158262888798418 330108169273677810 162204162394622242 160379247976580082) (.w4 130257499737231834 137899724378673642 0 0))))))))
def a25 : List (Nat × Nat) := [(925,1148531715372875792),(518,302192012049901452132176394806296882692126),(218,41208664327283545997202036171431387165),(2469,25257198082355830532933592371335217177),(149,932334742727417872),(252,38388006967748490349256733),(1599,62568294472672471488372752),(2679,62568294472672470884392976),(979,281787864848061502982318318323399687118864)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 161502575175602673 137900978346072390 19501228486099477 30470222427522194) (.seq (.w4 160511107676831758 104085326432906786 225121121117606214 161920333700596722) (.w4 160376924393119822 400191972689778550 161643879679727878 162347640077883122))) (.seq (.w4 225286176732155510 43699048347533349 223198713413786 433682882124383150) (.seq (.w4 118857729132932106 161922730500493662 20758859022146550 154465906997662166) (.w4 161367700386027258 223567811853233262 126318400872847578 274934727406326258)))) (.seq (.seq (.w4 162347640077886630 21045161585872502 82640747991502 118857681885139430) (.seq (.w4 298020524467097950 214983069935542218 154466121741178982 213158263053029866) (.w4 132510652596555270 160795090975658502 223847860841415254 161506341989585358))) (.seq (.w4 396217930757118278 404701473231406434 398784614639274054 371483466391818730) (.seq (.w4 162347197757854190 35400427395976822 139267941877624962 215692413794326442) (.w4 132510652596555270 93379965771122978 274935577825841606 82303193575793830))))) (.seq (.seq (.seq (.w4 290979707193337557 93381834081770978 160799411740544654 132508320429965910) (.seq (.w4 330104711963414022 228212784628176626 228253234630037966 48486227481537485) (.w4 58196710224625666 207236598288942022 279583337041465778 51592249206939403))) (.seq (.w4 118861341017702478 159387505810543078 400191972467742838 207526727371790558) (.seq (.w4 398781457870428390 161502837190755606 159427354374641870 272120681911882193) (.w4 229197551959344918 398781457870428526 77901182810260758 48343342342672114)))) (.seq (.seq (.w4 77065738652822478 223990440988970726 161502837190760194 134657556424104142) (.seq (.w4 117061977337434189 117031963999146461 91410096078917910 318282749943550434) (.w4 319548880683342566 162071602438933834 334744947280512502 66361834044459078))) (.seq (.seq (.w4 57352500092928846 492591946859790 394559023970321750 92828337348611706) (.w4 122795810221789350 135041715400280238 220332954133794550 206959370885601402)) (.seq (.w4 223995925607290742 43142364720863562 45822222303954626 223425691439534578) (.w4 162204780937810422 161043586001736114 33857079326213118 319556431092322318)))))) (.seq (.seq (.seq (.seq (.w4 134338027958503566 400191972467742838 212354121144650 58483261894765770) (.seq (.w4 224271520907340870 161507870942368242 220472239948765390 280846568588554454) (.w4 108302266883187598 77053811392579942 279728817320570038 242280529303117554))) (.seq (.w4 162345638532287818 220467550005560070 161361979485524430 207242525262818414) (.seq (.w4 2749262400521922 403424016872965722 58483261894758854 207526727703007738) (.w4 161502837190760678 439881984294721742 269876458565568091 77619076395110290)))) (.seq (.seq (.w4 97182214359812826 63832755433312722 403424016872965722 154602980756492742) (.seq (.w4 220329402221793574 160377096247121882 304774021306194142 60873707713926922) (.w4 161919878736053886 223425691439534578 269833814885994998 77619076453178390))) (.seq (.w4 160514071235070670 220333538377666886 229057256852494298 398781457870426434) (.seq (.w4 161502837190755606 76075576896198862 162352905707655674 394563821631611071) (.w4 212569066505458 223985673430040578 100848036562048770 220471789099490198))))) (.seq (.seq (.seq (.w4 215260451857174990 228210774641152494 213477009477407038 80717169631108658) (.seq (.w4 97182210046233402 272124933983900114 214838097464203982 229203212676437974) (.w4 207526727371790702 58478284129638630 161641946778643526 161784561275443174))) (.seq (.w4 97184133190490454 214837723995509062 60875953986410454 161919878736053886) (.seq (.w4 223425691439534578 57463070966616566 72127928145638 68893970733139746) (.w4 427924335699888270 157981878808678918 45814792212124082 220329479436830334)))) (.seq (.seq (.w4 400191972467742842 207242525262813406 207526727703004362 223425691439534578) (.seq (.w4 439881984294721766 395268119128479975 50881414743004910 207242787088313294) (.w4 48204653559842131 157697393304209366 127869760170693094 159675070829757874))) (.seq (.seq (.w4 286053895367756670 272823836818869094 269869088237882698 158683397366290330) (.w4 220471836271253622 400191972689777102 215405707609315550 161502837190760194)) (.seq (.w4 155451520328603854 439881863982289314 162344938723249051 274939215603768698) (.w4 118864429101161650 57497545402552806 6729345341558 0)))))))
def a26 : List (Nat × Nat) := [(1621,113810393399312),(2236,2609361433571365194676074908071112120323235851),(1986,4564039870148294861449450562494522),(831,10304097980428945274245367723303036),(457,61314819987070382355203600771338289163),(1516,1342004080941197880550684229648),(1593,8855225380434070339600),(340,10507560838711779623323983396823051),(742,6457139638153740410896),(1566,5767969016666582550557907888069214910218890604026236758617098393596279216340409122827)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 41 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac2bc05770ae415c42b8056f0adc15822a385438a6b14b627a44c0896e0ffa1fdc3e287b90e341c4c38586420a2613ac25e842f07980e241c40351065e011800c8018 else 0x287050dca1b1435286850c0a17942e285a50b0a15942a285250a0a13942528465084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f3) else (if page < 3 then 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145328a25140a27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439 else (if page < 4 then 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d else 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd))) else (if page < 7 then (if page < 6 then 0x2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd else 0x2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e) else (if page < 8 then 0x2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e else (if page < 9 then 0x2c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bae5758aea95d32ba45744ae815cf2b9c5734ae615ca2b925720ae395c62b8a5710ae195c22b825700adf95be else 0x2c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb011601)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb211641 else 0x2d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b419682) else (if page < 13 then 0x2e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c2 else (if page < 14 then 0x2e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b819702 else 0x2f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba19742))) else (if page < 17 then (if page < 16 then 0x2f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc19782 else 0x30026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c2) else (if page < 18 then 0x30846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330226040c07980e301a6030c05980a30126020c039806300a6010c019802 else (if page < 19 then 0x31066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c221843 else 0x31866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c429884))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x3208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c4 else 0x3288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc831905) else (if page < 23 then 0x3310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196c32d465a4cb3996532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca31945 else (if page < 24 then 0x3390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc51989 else 0x3410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c9))) else (if page < 27 then (if page < 26 then 0x3490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a09 else 0x35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a49) else (if page < 28 then 0x35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a else (if page < 29 then 0x36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca else 0x36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c else 0x379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc79b8e) else (if page < 33 then 0x381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf else (if page < 34 then 0x389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f else 0x391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f))) else (if page < 38 then (if page < 36 then 0x399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f else (if page < 37 then 0x3a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0 else 0x3a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d10)) else (if page < 39 then 0x3b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d50 else (if page < 40 then 0x3ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b327660ecb9d963b2a7650ec91d91 else 0x3c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd3)))))) else (if page < 62 then (if page < 51 then (if page < 46 then (if page < 43 then (if page < 42 then 0x3ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e14 else 0x3d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f0f3d9e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e54) else (if page < 44 then 0x3dae7b58f6a9ed43da67b48f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e97 else (if page < 45 then 0x3e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed8 else 0x3eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f18))) else (if page < 48 then (if page < 47 then 0x3f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f58 else 0x3fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f98) else (if page < 49 then 0x4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00340028000fff9ffe3ffa7ff0ffd9ff93fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd8 else (if page < 50 then 0x40c4818502fa05e40b8816d02ca05840ae815902aa05440a68149028a050409e8139026a04c40968121023a046408a810d0212041408080fd01f203d407880ed01d2038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c else 0x416682c905820af415c82b1054a0a8414e8299052a0a441468289050a0a0413c827504d20994130825904a209341248245048208f411c8231045a08a41128221043a086410a8211041a0824102820103fa07e40f881ed03d207740ec81d5039a07240e281c1037a06e40da81b1035a06a40d2819d0322063)))) else (if page < 56 then (if page < 53 then (if page < 52 then 0x41ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb41948325063a0c6418a8309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4 else 0x427884e509c2137426a84cd0992131426084bd097212d425884ad09521294250849d092a12442468489090a120423e847908ea11c4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f7) else (if page < 54 then 0x430486010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140 else (if page < 55 then 0x438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183 else 0x44068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e621cb439487250e421c7438c87150e221c3))) else (if page < 59 then (if page < 57 then 0x44868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a204 else (if page < 58 then 0x450c8a15142228345048a05140227f44fc89f513e227b44f489e513c227744ec89d513a227344e289c1137a26e44da89b1135a26a44d289a1133a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a244 else 0x459c8b3516622ca45928b21163a2c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45708add15b22b545688acd15922b145608abd15722ad45588aad15522a9454a8a8d15122a145408a7d14ea29c45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287)) else (if page < 60 then 0x461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916c22d745ac8b5516a22d345a48b4516822cf else (if page < 61 then 0x46a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d1892310 else 0x47268e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a352))))) else (if page < 72 then (if page < 67 then (if page < 64 then (if page < 63 then 0x47aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39947308e5d1cb2394 else 0x482a9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d6) else (if page < 65 then 0x48aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a4424882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba416 else (if page < 66 then 0x492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122ba456 else 0x49aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496))) else (if page < 69 then (if page < 68 then 0x4a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d6 else 0x4aac95552aa25534aa495452a8254f4a9c95352a6254b4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba516) else (if page < 70 then 0x4b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac2557 else (if page < 71 then 0x4bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc2597 else 0x4c30985d30b26154c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d8)))) else (if page < 77 then (if page < 74 then (if page < 73 then 0x4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c94992532426474c8c991532226424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6698c9318262f4c5c98b5316262b4c5498a531426274c4c989531226224c42988130fa61e4c3a987130da61a else 0x4d3e9a7934ea69c4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c26774cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc999533226634cc49985330265f) else (if page < 75 then 0x4dca9b91371a6e24dc29b8136fa6dc4db69b6936ca6d74dac9b5536a26d34da49b4536826cf4d9c9b3536626cb4d949b2536426c74d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6a94d509a9d352a6a44d469a89350a6a0 else (if page < 76 then 0x4e4e9c9539227234e449c85390271f4e3c9c7538e271a4e329c6138ba7164e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e6 else 0x4ed29da13b3a7664eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba7564eaa9d513a9a7524ea29d413a7a74e4e989d2d3a527494e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927314e609cb9396a72c4e569ca9394a728))) else (if page < 80 then (if page < 78 then 0x4f529ea13d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e713cda79a4f329e613cba7964f2a9e513c9a7924f229e413c7a78e4f1a9e313c5a78a4f129e213c3a7864f0a9e113c1a7824f029e013bfa77e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e4eda9db13b5a76a else (if page < 79 then 0x4fd69fa93f427e74fca9f913f1a7e24fc29f813efa7de4fba9f713eda7da4fb29f613eba7d64faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f929f213e3a7c64f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa else 0x5a8ab4dd882b0f959d4c109999aefd67acbe0977bb0fd6540a3497e4333b608ca2c97832fba5856aded479b04d65a0cae15b22f4d6636d115998b0de5200d1ed9cda90653dcd0358d231126178c4b5a11aa7a6166ca0d82db2a35a54cb9157fb435669ec8f586cb49b4ffe9fed3fd27f64fea9fbd3f727ec)) else (if page < 81 then 0x51e8cb9945e328d6276cbf5784aaee63c8a635509335b63beac3d8fab2505c30a6b5884abec5c2caa7d887b0b05854ba1d4d333dc57dece214d830f86814cf0943e2b5b5f70b05d4e72ef2692abfa199b348d68c4a9e154aae135f8ebe458df348b5de0a1fd830ae375e6ac755737331c5a7cb65d9efac71 else (if page < 82 then 0x62a4aac59fba9a5518cbc21659b14063dccead4baaec86290ae719303472518ea2ed91f2a7162b0a3c58bbb26856e8b9959ffaaaf6018c53d5c7b44e5fccc6d18d8abba67d8c5c5930b488577cc42146a2aaa5a42caf5688b05e5a52a64171e2e2b515abaf16ae2ee85d04ccf19b629df64dab8659ae33ae else 0xba115a629ba5d3eb949517aba56050c48975da9626416a5015362c8c674ac2a19c0abac612ca9c953b313a66eec4a9815b1c55976d2794f3ae246614bc8da232cd9)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10342 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10342)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 35, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5283) : wantedMask i=outRhs i := by
  by_cases he0_41 : i<2624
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
  · by_cases he41_62 : i<3968
    · by_cases he41_51 : i<3264
      · by_cases he41_46 : i<2944
        · by_cases he41_43 : i<2752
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
      · by_cases he51_56 : i<3584
        · by_cases he51_53 : i<3392
          · by_cases he51_52 : i<3328
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := outPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
          · by_cases he53_54 : i<3456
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
    · by_cases he62_72 : i<4608
      · by_cases he62_67 : i<4288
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
      · by_cases he72_77 : i<4928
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1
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
